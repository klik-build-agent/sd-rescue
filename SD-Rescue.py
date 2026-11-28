"""חילוץ כרטיס זיכרון — כלי של "חיים קלים" להחזרת כרטיס SD ש-Windows לא פותח.

In exFAT (almost every card of 64GB and up) the filesystem starts with a 12-sector
boot region, and the format keeps a full backup copy of it in the next 12 sectors.
When the main copy is damaged (a glitchy card reader, unplugging mid-write) Windows
offers to format the card while the photos themselves are intact. This tool checks
the backup copy and restores it into place.

Safety rules:
- Only removable disks (USB / SD / MMC bus) can be selected. Fixed disks never can.
- Diagnosis is read-only. Nothing is written before explicit confirmation.
- Before writing, the disk list and the card's size are re-checked, and the bytes
  on the card must still match what the diagnosis saw.
- The current state is saved to a file before the single 6,144-byte write,
  which is verified immediately afterwards.
- No formatting, no deleting, no network.

Double-click to run - it asks for Administrator rights.
"""
import base64
import ctypes
import datetime
import json
import os
import queue
import shutil
import struct
import subprocess
import sys
import threading
import traceback
import tkinter as tk
from ctypes import wintypes
from tkinter import filedialog, ttk

SECTOR = 512
BOOT_SECTORS = 12
REGION = BOOT_SECTORS * SECTOR
REMOVABLE_BUS = {"USB", "SD", "MMC"}
SKIP_DIRS = {"system volume information", "$recycle.bin"}
NO_WINDOW = 0x08000000
RLE, PDF = "‫", "‬"
PHOTO_EXT = {".jpg", ".jpeg", ".png", ".heic", ".cr2", ".cr3", ".dng", ".nef", ".arw"}
VIDEO_EXT = {".mp4", ".mov", ".m4v", ".avi", ".mts", ".3gp"}


def he(text):
    # Wrap each line in an RTL embedding so Windows lays Hebrew+numbers out correctly.
    return "\n".join(RLE + line + PDF for line in str(text).split("\n"))


def app_dir():
    if getattr(sys, "frozen", False):
        return os.path.dirname(os.path.abspath(sys.executable))
    return os.path.dirname(os.path.abspath(__file__))


# ------------------------------------------------------------------ system

def is_admin():
    try:
        return bool(ctypes.windll.shell32.IsUserAnAdmin())
    except Exception:
        return False


def relaunch_elevated():
    if getattr(sys, "frozen", False):
        exe, params = sys.executable, subprocess.list2cmdline(sys.argv[1:])
    else:
        exe = sys.executable
        pythonw = os.path.join(os.path.dirname(exe), "pythonw.exe")
        if os.path.exists(pythonw):
            exe = pythonw
        params = subprocess.list2cmdline([os.path.abspath(__file__)] + sys.argv[1:])
    return ctypes.windll.shell32.ShellExecuteW(None, "runas", exe, params, None, 1) > 32


def run_ps(script, timeout=90):
    full = "[Console]::OutputEncoding=[Text.Encoding]::UTF8\n" + script
    encoded = base64.b64encode(full.encode("utf-16-le")).decode("ascii")
    out = subprocess.run(
        ["powershell", "-NoProfile", "-NonInteractive", "-EncodedCommand", encoded],
        capture_output=True, encoding="utf-8", errors="replace",
        timeout=timeout, creationflags=NO_WINDOW)
    return out.stdout.lstrip("﻿").strip(), out.stderr.strip()


PS_DISKS = r"""
$out = foreach ($d in Get-Disk) {
  $letters = @(Get-Partition -DiskNumber $d.Number -ErrorAction SilentlyContinue |
               Where-Object { [int][char]$_.DriveLetter -ne 0 } |
               ForEach-Object { [string]$_.DriveLetter }) -join ','
  [pscustomobject]@{ Number = [int]$d.Number; Name = [string]$d.FriendlyName;
                     Size = [int64]$d.Size; Bus = [string]$d.BusType;
                     IsSystem = [bool]$d.IsSystem; IsBoot = [bool]$d.IsBoot; Letters = $letters }
}
ConvertTo-Json -Compress -InputObject @($out)
"""


def list_disks():
    text, err = run_ps(PS_DISKS)
    if not text:
        raise RuntimeError(err or "Get-Disk returned nothing")
    data = json.loads(text)
    return data if isinstance(data, list) else [data]


def is_fixed(disk):
    """A disk we must never touch: system/boot disk or a non-removable bus."""
    return bool(disk.get("IsSystem") or disk.get("IsBoot")) or disk.get("Bus") not in REMOVABLE_BUS


def device_path(number):
    return rf"\\.\PhysicalDrive{number}"


def device_length(path):
    """Exact device length in bytes (Get-Disk can be off by a couple of sectors)."""
    try:
        k = ctypes.WinDLL("kernel32", use_last_error=True)
        k.CreateFileW.restype = wintypes.HANDLE
        k.CreateFileW.argtypes = [wintypes.LPCWSTR, wintypes.DWORD, wintypes.DWORD, wintypes.LPVOID,
                                  wintypes.DWORD, wintypes.DWORD, wintypes.HANDLE]
        k.DeviceIoControl.restype = wintypes.BOOL
        k.DeviceIoControl.argtypes = [wintypes.HANDLE, wintypes.DWORD, wintypes.LPVOID, wintypes.DWORD,
                                      wintypes.LPVOID, wintypes.DWORD, ctypes.POINTER(wintypes.DWORD),
                                      wintypes.LPVOID]
        k.CloseHandle.argtypes = [wintypes.HANDLE]
        handle = k.CreateFileW(path, 0x80000000, 3, None, 3, 0, None)
        if not handle or handle == ctypes.c_void_p(-1).value:
            return None
        length, got = ctypes.c_ulonglong(0), wintypes.DWORD(0)
        ok = k.DeviceIoControl(handle, 0x0007405C, None, 0, ctypes.byref(length),
                               ctypes.sizeof(length), ctypes.byref(got), None)
        k.CloseHandle(handle)
        return length.value if ok and length.value else None
    except Exception:
        return None


def desktop_dir():
    try:
        buf = ctypes.create_unicode_buffer(260)
        if ctypes.windll.shell32.SHGetFolderPathW(None, 0x10, None, 0, buf) == 0 and buf.value:
            return buf.value
    except Exception:
        pass
    return os.path.expanduser("~")


# ------------------------------------------------------------------ exFAT engine

class Verdict(Exception):
    """An outcome that ends the flow. level: info / ok / warn / stop."""

    def __init__(self, level, title, detail=""):
        super().__init__(title)
        self.level, self.title, self.detail = level, title, detail


class Plan:
    """A verified, safe repair: copy the card's backup boot region over the main one."""

    def __init__(self, layout, lba, main, backup):
        self.layout, self.lba, self.main, self.backup = layout, lba, main, backup
        self.diff_sectors = sum(1 for s in range(BOOT_SECTORS)
                                if main[s * SECTOR:(s + 1) * SECTOR] != backup[s * SECTOR:(s + 1) * SECTOR])
        self.diff_bytes = sum(a != b for a, b in zip(main, backup))
        if main[0:4] == b"USBC":
            self.cause = "usbc"
        elif main[:SECTOR].count(0xFF) > SECTOR // 2:
            self.cause = "erased"
        else:
            self.cause = "other"

    def summary(self):
        cause = {
            "usbc": "תחילת מערכת הקבצים נדרסה בפקודת USB — סימן מובהק לקורא כרטיסים תקול.",
            "erased": "תחילת מערכת הקבצים נמחקה — ניתוק באמצע כתיבה או תקלה בכרטיס.",
            "other": "תחילת מערכת הקבצים פגומה.",
        }[self.cause]
        where = ("הכרטיס מפורמט בלי טבלת מחיצות, ומערכת הקבצים מתחילה בסקטור 0."
                 if self.layout == "superfloppy" else f"מערכת הקבצים מתחילה בסקטור {self.lba:,}.")
        return "\n".join([
            cause,
            where,
            f"עותק הגיבוי שבכרטיס תקין לגמרי. {self.diff_sectors} מתוך {BOOT_SECTORS} הסקטורים שונים ממנו.",
            "התיקון מחזיר את העותק למקום — התמונות והסרטונים לא מושפעים. לחץ 'תקן כרטיס'.",
        ])


def boot_checksum(region):
    """exFAT boot checksum: over the first 11 sectors, skipping bytes 106, 107, 112."""
    cs = 0
    for i in range(SECTOR * 11):
        if i in (106, 107, 112):
            continue
        cs = (((cs & 1) << 31) + (cs >> 1) + region[i]) & 0xFFFFFFFF
    return cs


def region_checks(region):
    """All exFAT boot-region structure checks. Returns list of (name, ok, detail)."""
    missing_sig = [s for s in range(9) if region[s * SECTOR + 510:s * SECTOR + 512] != b"\x55\xaa"]
    stored = struct.unpack_from("<I", region, 11 * SECTOR)[0]
    calc = boot_checksum(region)
    checksum_sector = region[11 * SECTOR:12 * SECTOR]
    uniform = checksum_sector == checksum_sector[:4] * (SECTOR // 4)
    return [
        ("קוד פתיחה EB 76 90", region[0:3] == b"\xeb\x76\x90", region[0:3].hex(" ").upper()),
        ("שם מערכת הקבצים EXFAT", region[3:11] == b"EXFAT   ", repr(region[3:11])),
        ("איזור האפסים נקי", not any(region[11:64]), ""),
        ("חתימת 55 AA ב-9 הסקטורים", not missing_sig, f"חסרה ב-{missing_sig}" if missing_sig else ""),
        ("סכום ביקורת", stored == calc and uniform, f"רשום {stored:08X} מחושב {calc:08X}"),
    ]


def region_ok(region, label, log):
    log(f"{label}: starts {region[:11].hex(' ').upper()}")
    checks = region_checks(region)
    for name, ok, detail in checks:
        log(f"  [{'OK ' if ok else 'BAD'}] {name} {detail}".rstrip())
    return all(ok for _, ok, _ in checks)


def mbr_partition(sec0, disk_sectors, slack):
    """First valid partition entry: returns (lba, length) or None."""
    if sec0[510:512] != b"\x55\xaa":
        return None
    for i in range(4):
        off = 446 + i * 16
        ptype = sec0[off + 4]
        lba, length = struct.unpack_from("<II", sec0, off + 8)
        if ptype and length and lba and lba + length <= disk_sectors + slack:
            return lba, length
    return None


def diagnose_card(path, reported_size, log):
    """Read-only. Returns a Plan when the card is safely repairable, else raises Verdict."""
    exact = device_length(path)
    disk_sectors = (exact or reported_size) // SECTOR
    slack = 0 if exact else 64
    log(f"device {path}: {disk_sectors:,} sectors ({'exact' if exact else 'as reported'})")

    with open(path, "rb", buffering=0) as fh:
        head = fh.read(24 * SECTOR)
        if len(head) < 24 * SECTOR:
            raise Verdict("stop", "לא הצלחתי לקרוא מהכרטיס",
                          "נתק את הכרטיס, חבר אותו שוב ונסה שוב.\nאם זה חוזר — נסה קורא כרטיסים אחר.")
        sec0 = head[:SECTOR]
        log(f"sector 0: {sec0[:16].hex(' ').upper()} ...")
        entry = mbr_partition(sec0, disk_sectors, slack)
        if sec0[3:11] == b"EXFAT   ":
            layout, lba, part_len = "superfloppy", 0, None
        elif entry:
            layout, (lba, part_len) = "mbr", entry
        elif head[12 * SECTOR + 3:12 * SECTOR + 11] == b"EXFAT   ":
            # Sector 0 was clobbered, but the backup boot region at sector 12
            # reveals a superfloppy exFAT card.
            log("sector 0 holds no exFAT and no partition table; backup region at sector 12 shows exFAT")
            layout, lba, part_len = "superfloppy", 0, None
        else:
            fh.seek(32768 * SECTOR)
            probe = fh.read(24 * SECTOR)
            log("no partition table and no exFAT at sector 0/12; probed sector 32768")
            if b"EXFAT   " in (probe[3:11], probe[12 * SECTOR + 3:12 * SECTOR + 11]):
                raise Verdict("stop", "טבלת המחיצות פגומה",
                              "מערכת הקבצים נראית שלמה, אבל המפה שמצביעה עליה נמחקה.\n"
                              "זה תיקון אחר, שהכלי לא עושה אוטומטית. לא נכתב כלום.")
            raise Verdict("stop", "לא נמצאה מערכת קבצים exFAT",
                          "בתחילת הכרטיס אין טבלת מחיצות ואין סימן ל-exFAT.\n"
                          "זו לא התקלה שהכלי מתקן. לא נכתב כלום.")
        if layout == "mbr":
            fh.seek(lba * SECTOR)
            data = fh.read(24 * SECTOR)
        else:
            data = head

    if len(data) < 24 * SECTOR:
        raise Verdict("stop", "לא הצלחתי לקרוא מהכרטיס", "הקריאה מתחילת מערכת הקבצים נכשלה.")
    main, backup = data[:REGION], data[REGION:2 * REGION]
    log(f"layout: {layout}, filesystem at sector {lba:,}" + (f", partition {part_len:,} sectors" if part_len else ""))
    main_ok = region_ok(main, "main boot region", log)
    backup_ok = region_ok(backup, "backup boot region", log)

    if main_ok:
        raise Verdict("ok", "הכרטיס תקין",
                      "תחילת מערכת הקבצים שלמה ואין מה לתקן.\n"
                      "אם Windows עדיין לא פותח את הכרטיס — הבעיה כנראה בקורא הכרטיסים או בחיבור.")
    if main[0] in (0xEB, 0xE9) and main[510:512] == b"\x55\xaa" and main[3:11] != b"EXFAT   ":
        name = main[3:11].decode("ascii", "replace").strip() or "?"
        raise Verdict("stop", "יש כאן מערכת קבצים אחרת",
                      f"בתחילת ההתקן יש מערכת קבצים מסוג '{name}', לא exFAT פגום.\n"
                      "אם הכרטיס פורמט מחדש — תיקון היה מוחק את מערכת הקבצים החדשה. לא נכתב כלום.")
    if not backup_ok:
        raise Verdict("stop", "אי אפשר לתקן בבטחה",
                      "גם עותק הגיבוי שבכרטיס פגום, ולכן אין ממנו מה להחזיר.\n"
                      "לא נכתב כלום. אל תכתוב לכרטיס — העתק אותו קודם לקובץ תמונה ושחזר ממנו.")

    vol_len = struct.unpack_from("<Q", backup, 72)[0]
    if layout == "mbr":
        size_ok = vol_len == part_len
    else:
        size_ok = disk_sectors * 0.99 <= vol_len <= disk_sectors + slack
    log(f"  [{'OK ' if size_ok else 'BAD'}] backup volume length {vol_len:,} sectors")
    if not size_ok:
        raise Verdict("stop", "הגודל בעותק הגיבוי לא מתאים",
                      "הגודל שרשום בעותק הגיבוי לא תואם את הכרטיס.\n"
                      "ייתכן שהעותק שייך לפורמט ישן. לא נכתב כלום.")

    plan = Plan(layout, lba, main, backup)
    log(f"repairable: {plan.diff_sectors} of {BOOT_SECTORS} sectors differ ({plan.diff_bytes:,} bytes), cause {plan.cause}")
    return plan


def repair_card(path, plan, disk_number, expected_size, label, log):
    """Writes the backup region over the main one, with every re-check. Returns saved path."""
    # Re-check the disk itself: still present, still removable, same size.
    disks = list_disks()
    now = next((d for d in disks if d["Number"] == disk_number), None)
    if now is None:
        raise Verdict("stop", "הכרטיס נותק", "חבר אותו מחדש ואבחן שוב. לא נכתב כלום.")
    if is_fixed(now):
        raise Verdict("stop", "הדיסק כבר לא מסומן כנשלף", "לא נכתב כלום. אבחן שוב.")
    if now["Size"] != expected_size:
        raise Verdict("stop", "גודל הדיסק השתנה מאז האבחון", "לא נכתב כלום. אבחן את הכרטיס שוב.")
    log(f"pre-write disk re-check OK: disk {disk_number}, {now['Size']:,} bytes, bus {now['Bus']}")

    # Save the current state before touching the card.
    stamp = datetime.datetime.now().strftime("%Y%m%d_%H%M%S")
    name = f"sd_before_repair_{label}_{stamp}.bin"
    saved = None
    for folder in (app_dir(), desktop_dir(), os.path.expanduser("~")):
        try:
            candidate = os.path.join(folder, name)
            with open(candidate, "wb") as f:
                f.write(plan.main)
            saved = candidate
            break
        except OSError:
            continue
    if not saved:
        raise Verdict("stop", "לא נכתב כלום", "לא הצלחתי לשמור את עותק המצב הקודם, ולכן לא כתבתי לכרטיס.")
    log(f"saved pre-write state to {saved}")

    # Write only if the card still holds exactly what the diagnosis saw.
    base = plan.lba * SECTOR
    with open(path, "r+b", buffering=0) as fh:
        fh.seek(base)
        if fh.read(REGION) != plan.main:
            raise Verdict("stop", "הכרטיס השתנה מאז האבחון", "לא נכתב כלום. אבחן את הכרטיס שוב.")
        fh.seek(base)
        fh.write(plan.backup)
        try:
            os.fsync(fh.fileno())
        except OSError:
            pass
        fh.seek(base)
        after = fh.read(REGION)
    log(f"wrote {REGION:,} bytes at byte offset {base:,}")

    if not (after == plan.backup and region_ok(after, "after write", log)):
        raise Verdict("stop", "האימות אחרי הכתיבה נכשל", f"המצב הקודם שמור בקובץ:\n{saved}")
    return saved


# ------------------------------------------------------------------ media check & copy

def iter_files(root_dir):
    for dirpath, dirnames, filenames in os.walk(root_dir):
        dirnames[:] = [d for d in dirnames if d.lower() not in SKIP_DIRS]
        for n in filenames:
            yield os.path.join(dirpath, n)


def file_problem(path):
    ext = os.path.splitext(path)[1].lower()
    size = os.path.getsize(path)
    if size == 0:
        return "קובץ ריק"
    with open(path, "rb") as f:
        head = f.read(16)
        f.seek(max(0, size - 64))
        tail = f.read(64)
    if ext in (".jpg", ".jpeg"):
        if head[:2] != b"\xff\xd8":
            return "חסר סימן פתיחה של JPEG"
        if b"\xff\xd9" not in tail:
            return "חסר סימן סיום של JPEG (הקובץ קטוע?)"
    elif ext in (".mp4", ".mov", ".m4v", ".cr3"):
        if head[4:8] != b"ftyp":
            return "חסרה כותרת וידאו"
    elif ext == ".cr2" and head[:4] != b"II*\x00":
        return "חסרה כותרת RAW"
    return None


def scan_media(root_dir, progress, log):
    files = list(iter_files(root_dir))
    result = {"files": 0, "photos": 0, "videos": 0, "other": 0, "bytes": 0, "bad": []}
    for i, path in enumerate(files, 1):
        ext = os.path.splitext(path)[1].lower()
        try:
            problem = file_problem(path)
            st = os.stat(path)
        except OSError as e:
            problem, st = f"לא קריא: {e}", None
        result["files"] += 1
        kind = "photos" if ext in PHOTO_EXT else "videos" if ext in VIDEO_EXT else "other"
        result[kind] += 1
        if st:
            result["bytes"] += st.st_size
        if problem:
            result["bad"].append((path, problem))
            log(f"SUSPECT {path}: {problem}")
        if i % 25 == 0 or i == len(files):
            progress(i / max(len(files), 1), f"נבדקו {i:,} מתוך {len(files):,} קבצים")
    log(f"scan {root_dir}: {result['files']} files, {result['bytes']:,} bytes, {len(result['bad'])} suspect")
    return result


def copy_media(src_root, dest, progress, log):
    files = list(iter_files(src_root))
    total = sum(os.path.getsize(p) for p in files)
    free = shutil.disk_usage(os.path.dirname(dest) or dest).free
    if free < total + 200 * 1024 * 1024:
        raise Verdict("stop", "אין מספיק מקום בתיקייה שבחרת",
                      f"צריך {total / 1e9:.1f} GB ויש {free / 1e9:.1f} GB פנויים. בחר מקום אחר.")
    done_bytes, copied, failed = 0, 0, []
    for i, src in enumerate(files, 1):
        rel = os.path.relpath(src, src_root)
        dst = os.path.join(dest, rel)
        size = os.path.getsize(src)
        try:
            os.makedirs(os.path.dirname(dst), exist_ok=True)
            with open(src, "rb") as fi, open(dst, "wb") as fo:
                while True:
                    chunk = fi.read(4 << 20)
                    if not chunk:
                        break
                    fo.write(chunk)
                    done_bytes += len(chunk)
                    progress(done_bytes / max(total, 1), f"מעתיק {i:,} מתוך {len(files):,} — {done_bytes / 1e9:.2f} GB")
            if os.path.getsize(dst) != size:
                raise OSError(f"size mismatch {os.path.getsize(dst)} != {size}")
            copied += 1
        except OSError as e:
            failed.append((rel, str(e)))
            log(f"COPY FAILED {rel}: {e}")
            try:
                os.remove(dst)
            except OSError:
                pass
    log(f"copy {src_root} -> {dest}: {copied} copied, {len(failed)} failed")
    return {"copied": copied, "failed": failed, "bytes": total, "dest": dest}


# ------------------------------------------------------------------ window

NAVY = "#12324a"
GOLD = "#d9b64a"
BG = "#f4f6f9"
TEXT = "#1b2733"
MUTED = "#6b7785"
LEVELS = {
    "info": ("#eaf1fb", "#bcd0ea", NAVY, "ℹ"),
    "ok": ("#e6f4ea", "#9fd3ae", "#1b7a3a", "✔"),
    "warn": ("#fff5d9", "#efd186", "#8a5a00", "⚠"),
    "stop": ("#fdeced", "#efaab1", "#b3261e", "✖"),
}
BUTTONS = {
    "primary": ("#1f6feb", "white", "#1a5fd0"),
    "danger": ("#c62828", "white", "#a92222"),
    "normal": ("#e3e9f0", TEXT, "#d3dce6"),
    "light": ("#ffffff", NAVY, "#e6eef8"),
    "link": (BG, "#1f5fbf", "#e8eef6"),
}


class App:
    def __init__(self, root):
        self.root = root
        self.q = queue.Queue()
        self.disks, self.disk, self.plan = [], None, None
        self.busy = False
        try:
            ctypes.windll.kernel32.SetErrorMode(0x0001 | 0x8000)  # no "insert a disk" popups
        except Exception:
            pass
        self.k = max(root.winfo_fpixels("1i") / 96.0, 1.0)
        self.f_title = ("Segoe UI", 19, "bold")
        self.f_big = ("Segoe UI", 14, "bold")
        self.f_body = ("Segoe UI", 11)
        self.f_bold = ("Segoe UI", 11, "bold")
        self.f_small = ("Segoe UI", 9)

        root.title("חילוץ כרטיס זיכרון — חיים קלים")
        root.configure(bg=BG)
        width = min(self.px(920), root.winfo_screenwidth() - self.px(40))
        height = min(self.px(680), root.winfo_screenheight() - self.px(90))
        root.geometry(f"{width}x{height}+{max((root.winfo_screenwidth() - width) // 2, 0)}+{self.px(20)}")
        root.minsize(min(self.px(840), width), min(self.px(600), height))
        root.report_callback_exception = self._callback_error
        style = ttk.Style()
        style.configure("Treeview", font=self.f_body, rowheight=self.px(30))
        style.configure("Treeview.Heading", font=self.f_bold)

        self._build()
        self.root.after(80, self._pump)
        self.refresh()

    def px(self, n):
        return int(n * self.k)

    # -------------------------------------------------------------- layout

    def _build(self):
        head = tk.Frame(self.root, bg=NAVY)
        head.pack(fill="x")
        tk.Label(head, text=he("חילוץ כרטיס זיכרון"), font=self.f_title, bg=NAVY, fg="white").pack(side="right", padx=20, pady=(12, 0))
        tk.Label(head, text=he("מחזיר לעבודה כרטיס SD ש-Windows מציע לפרמט — בלי לגעת בתמונות"),
                 font=self.f_body, bg=NAVY, fg="#cddcf0", anchor="e").pack(fill="x", padx=20, pady=(2, 12))

        pick = tk.Frame(self.root, bg=BG)
        pick.pack(fill="x", padx=20, pady=(14, 0))
        tk.Label(pick, text=he("בחר את הכרטיס מהרשימה — זהה לפי הגודל"), font=self.f_bold, bg=BG, fg=TEXT).pack(side="right")
        self.btn_refresh = self.button(pick, "רענן רשימה", self.refresh)
        self.btn_refresh.pack(side="left")

        cols = ("note", "letter", "bus", "size", "name", "num")
        heads = {"note": "הערה", "letter": "כונן", "bus": "חיבור", "size": "גודל", "name": "שם ההתקן", "num": "#"}
        widths = {"note": 300, "letter": 70, "bus": 80, "size": 110, "name": 260, "num": 50}
        frame = tk.Frame(self.root, bg=BG)
        frame.pack(fill="x", padx=20, pady=6)
        self.tree = ttk.Treeview(frame, columns=cols, show="headings", height=5, selectmode="browse")
        for c in cols:
            self.tree.heading(c, text=he(heads[c]), anchor="e")
            self.tree.column(c, width=self.px(widths[c]), anchor="e", stretch=c in ("note", "name"))
        self.tree.tag_configure("dim", foreground="#9aa3ad")
        self.tree.pack(fill="x")
        self.tree.bind("<<TreeviewSelect>>", self.on_select)

        actions = tk.Frame(self.root, bg=BG)
        actions.pack(fill="x", padx=20, pady=(6, 0))
        self.btn_diag = self.button(actions, "אבחן כרטיס", self.diagnose, "primary")
        self.btn_diag.pack(side="right")
        self.btn_fix = self.button(actions, "תקן כרטיס", self.repair, "danger")
        self.btn_fix.pack(side="right", padx=(10, 0))
        tk.Label(actions, text=he("האבחון רק קורא מהכרטיס. כתיבה — רק אחרי אישור שלך."),
                 font=self.f_small, bg=BG, fg=MUTED).pack(side="right", padx=14)

        self.banner = tk.Frame(self.root, highlightthickness=1)
        self.banner.pack(fill="x", padx=20, pady=12)
        row = tk.Frame(self.banner)
        row.pack(fill="x", padx=16, pady=(12, 2))
        self.v_icon = tk.Label(row, font=("Segoe UI Symbol", 16))
        self.v_icon.pack(side="right")
        self.v_title = tk.Label(row, font=self.f_big, anchor="e")
        self.v_title.pack(side="right", padx=(0, 8))
        self.v_detail = tk.Label(self.banner, font=self.f_body, anchor="e", justify="right")
        self.v_detail.pack(fill="x", padx=16, pady=(0, 12))
        self.progress = ttk.Progressbar(self.banner, mode="determinate", maximum=1.0)
        self.banner_parts = [self.banner, row, self.v_icon, self.v_title, self.v_detail]

        tools = tk.Frame(self.root, bg=BG)
        tools.pack(fill="x", padx=20, pady=(0, 4))
        tk.Label(tools, text=he("כשהכרטיס נפתח:"), font=self.f_bold, bg=BG, fg=TEXT).pack(side="right")
        self.btn_open = self.button(tools, "פתח בסייר הקבצים", self.open_explorer)
        self.btn_scan = self.button(tools, "בדוק שהתמונות שלמות", self.scan_photos)
        self.btn_copy = self.button(tools, "העתק הכל למחשב", self.copy_photos, "primary")
        for b in (self.btn_open, self.btn_scan, self.btn_copy):
            b.pack(side="right", padx=(10, 0))

        bottom = tk.Frame(self.root, bg=BG)
        bottom.pack(fill="x", padx=20, pady=(10, 4))
        self.btn_details = self.button(bottom, "הצג פרטים טכניים", self.toggle_details, "link")
        self.btn_details.pack(side="right")
        self.button(bottom, "שמור דוח", self.save_report, "link").pack(side="right", padx=6)
        tk.Label(bottom, text=he("לפני כל כתיבה נשמר עותק של המצב הקודם"), font=self.f_small, bg=BG, fg=MUTED).pack(side="left")

        self.details = tk.Frame(self.root, bg=BG)
        self.log_text = tk.Text(self.details, height=10, font=("Consolas", 9), wrap="none",
                                bg="#0f1720", fg="#d7e1ea", insertbackground="white", relief="flat")
        scroll = ttk.Scrollbar(self.details, command=self.log_text.yview)
        self.log_text.configure(yscrollcommand=scroll.set)
        scroll.pack(side="right", fill="y")
        self.log_text.pack(side="left", fill="both", expand=True)

    def button(self, parent, text, command, style="normal"):
        bg, fg, active = BUTTONS[style]
        bold = style in ("primary", "danger")
        b = tk.Button(parent, text=he(text), command=command, font=self.f_bold if bold else self.f_body,
                      bg=bg, fg=fg, activebackground=active, activeforeground=fg, relief="flat", bd=0,
                      padx=14, pady=6, cursor="hand2", disabledforeground="#9aa3ad")
        b.colors = (bg, fg)
        return b

    @staticmethod
    def enable(button, on):
        bg, fg = button.colors
        if on:
            button.config(state="normal", bg=bg, cursor="hand2")
        else:
            button.config(state="disabled", bg="#e1e5ea" if bg != BG else BG, cursor="")

    # -------------------------------------------------------------- state

    def sync(self):
        d = self.disk
        letter = self.letter()
        self.enable(self.btn_refresh, not self.busy)
        self.enable(self.btn_diag, not self.busy and d is not None)
        self.enable(self.btn_fix, not self.busy and self.plan is not None)
        for b in (self.btn_open, self.btn_scan, self.btn_copy):
            self.enable(b, not self.busy and bool(letter))

    def letter(self):
        if not self.disk or not self.disk.get("Letters"):
            return None
        return self.disk["Letters"].split(",")[0]

    @staticmethod
    def require_mounted(letter):
        if not os.path.isdir(f"{letter}:\\"):
            raise Verdict("warn", f"הכונן {letter}: עדיין לא נפתח",
                          "אם הכרטיס פגום — אבחן ותקן אותו קודם.\n"
                          "אם כבר תיקנת — נתק את הכרטיס, חבר אותו שוב ולחץ 'רענן רשימה'.")

    def verdict(self, level, title, detail=""):
        bg, border, fg, icon = LEVELS[level]
        for w in self.banner_parts:
            w.config(bg=bg)
        self.banner.config(highlightbackground=border, highlightcolor=border)
        self.v_icon.config(text=icon, fg=fg)
        self.v_title.config(text=he(title), fg=fg)
        self.v_detail.config(text=he(detail) if detail else "", fg=TEXT)

    def log(self, line):
        self.q.put(("log", line))

    def _pump(self):
        try:
            while True:
                kind, payload = self.q.get_nowait()
                if kind == "log":
                    self.log_text.insert("end", payload + "\n")
                    self.log_text.see("end")
                elif kind == "progress":
                    frac, text = payload
                    self.progress["value"] = frac
                    self.v_detail.config(text=he(text))
                elif kind == "call":
                    payload()
        except queue.Empty:
            pass
        self.root.after(80, self._pump)

    def run_bg(self, work, done, with_progress=False):
        self.busy = True
        self.sync()
        self.root.config(cursor="watch")
        if with_progress:
            self.progress["value"] = 0
            self.progress.pack(fill="x", padx=16, pady=(0, 12))

        def runner():
            try:
                result, error = work(), None
            except Exception as e:
                result, error = None, e
                if not isinstance(e, Verdict):
                    self.log(traceback.format_exc().rstrip())

            def finish():
                self.busy = False
                self.root.config(cursor="")
                self.progress.pack_forget()
                done(result, error)
                self.sync()
            self.q.put(("call", finish))

        threading.Thread(target=runner, daemon=True).start()

    def _callback_error(self, exc, value, tb):
        self.log("".join(traceback.format_exception(exc, value, tb)).rstrip())
        self.verdict("stop", "שגיאה לא צפויה", "הפרטים נשמרו בפרטים הטכניים. לחץ 'שמור דוח' ושלח אותו.")

    def section(self, title):
        stamp = datetime.datetime.now().strftime("%H:%M:%S")
        self.log(f"\n==== {stamp}  {title}")

    # -------------------------------------------------------------- actions

    def refresh(self, keep_size=None):
        self.verdict("info", "טוען את רשימת הדיסקים...")
        self.section("list disks")

        def done(disks, err):
            if err:
                self.verdict("stop", "לא הצלחתי לקרוא את רשימת הדיסקים", str(err))
                return
            self.disks, self.disk, self.plan = disks, None, None
            self.tree.delete(*self.tree.get_children())
            for d in disks:
                self.log(f"disk {d['Number']}: {d['Name']} {d['Size']:,} bytes {d['Bus']} "
                         f"fixed={is_fixed(d)} letters={d.get('Letters') or '-'}")
                if is_fixed(d):
                    note, tags = "דיסק קבוע — לא ניתן לבחירה", ("dim",)
                elif not d["Size"]:
                    note, tags = "אין כרטיס בקורא", ("dim",)
                else:
                    note, tags = "כרטיס או כונן נשלף", ()
                size = f"{d['Size'] / 1e9:.1f} GB" if d["Size"] else "—"
                self.tree.insert("", "end", iid=str(d["Number"]), tags=tags,
                                 values=(he(note), d.get("Letters") or "", d["Bus"], size, d["Name"], d["Number"]))
            candidates = [d for d in disks if not is_fixed(d) and d["Size"]]
            target = None
            if keep_size:
                target = next((d for d in candidates if d["Size"] == keep_size), None)
            elif len(candidates) == 1:
                target = candidates[0]
            if target:
                self.tree.selection_set(str(target["Number"]))
            else:
                if candidates:
                    self.verdict("info", "בחר את הכרטיס מהרשימה", "זהה אותו לפי הגודל. דיסקים קבועים לא ניתנים לבחירה.")
                else:
                    self.verdict("warn", "לא נמצא כרטיס",
                                 "חבר את קורא הכרטיסים עם הכרטיס, חכה כמה שניות ולחץ 'רענן רשימה'.")

        self.run_bg(list_disks, done)

    def on_select(self, _event=None):
        sel = self.tree.selection()
        if not sel:
            return
        d = next((x for x in self.disks if str(x["Number"]) == sel[0]), None)
        if d is None:
            return
        if is_fixed(d):
            self.tree.selection_remove(sel[0])
            self.disk, self.plan = None, None
            self.verdict("stop", "זה לא כרטיס נשלף", "דיסקים קבועים לא ניתנים לבחירה כאן. בחר את הכרטיס לפי הגודל.")
        elif not d["Size"]:
            self.disk, self.plan = d, None
            self.verdict("warn", "אין כרטיס בקורא הזה", "הכנס את הכרטיס, חכה כמה שניות ולחץ 'רענן רשימה'.")
        elif self.disk is None or self.disk["Number"] != d["Number"]:
            self.disk, self.plan = d, None
            self.verdict("info", f"נבחר: דיסק {d['Number']} — {d['Name']}, {d['Size'] / 1e9:.1f} GB",
                         "ודא שהגודל מתאים לכרטיס שלך ולחץ 'אבחן כרטיס'.")
        self.sync()

    def diagnose(self):
        d = self.disk
        if not d:
            return
        self.plan = None
        self.section(f"diagnose disk {d['Number']} ({d['Name']}, {d['Size']:,} bytes)")
        self.verdict("info", "מאבחן — קריאה בלבד...", "זה לוקח כמה שניות.")
        path = device_path(d["Number"])

        def done(plan, err):
            if isinstance(err, Verdict):
                self.verdict(err.level, err.title, err.detail)
            elif isinstance(err, PermissionError):
                self.verdict("stop", "אין גישה לכרטיס",
                             "סגור את הכלי ופתח אותו שוב, ואשר את חלון הרשאות המנהל.")
            elif isinstance(err, OSError):
                self.verdict("stop", "הקריאה מהכרטיס נכשלה",
                             f"ייתכן שהכרטיס נותק. חבר אותו מחדש ולחץ 'רענן רשימה'.\n({err.strerror or err})")
            elif err:
                self.verdict("stop", "שגיאה לא צפויה", str(err))
            else:
                self.plan = plan
                self.verdict("warn", "נמצאה תקלה שאפשר לתקן", plan.summary())

        self.run_bg(lambda: diagnose_card(path, d["Size"], self.log), done)

    def repair(self):
        if not (self.disk and self.plan):
            return
        d, plan = self.disk, self.plan

        def go():
            self.section(f"repair disk {d['Number']}")
            self.verdict("info", "מתקן...", "אל תנתק את הכרטיס.")
            path = device_path(d["Number"])

            def done(saved, err):
                self.plan = None
                if isinstance(err, Verdict):
                    self.verdict(err.level, err.title, err.detail)
                elif err:
                    self.verdict("stop", "הכתיבה נכשלה",
                                 f"{err}\nנתק וחבר את הכרטיס, ואבחן שוב לפני כל פעולה נוספת.")
                else:
                    self.verdict("ok", "הכרטיס תוקן",
                                 "האימות אחרי הכתיבה עבר.\n"
                                 "עכשיו: נתק את הכרטיס, חבר אותו שוב ולחץ 'רענן רשימה'.\n"
                                 "אחר כך 'בדוק שהתמונות שלמות' ו'העתק הכל למחשב'.\n"
                                 f"המצב הקודם נשמר בקובץ {os.path.basename(saved)}")
                    self.root.after(2500, lambda: self.refresh(keep_size=d["Size"]))

            self.run_bg(lambda: repair_card(path, plan, d["Number"], d["Size"], f"disk{d['Number']}", self.log), done)

        ConfirmDialog(self, d, plan, go)

    def open_explorer(self):
        letter = self.letter()
        if not letter:
            return
        try:
            self.require_mounted(letter)
            os.startfile(f"{letter}:\\")
        except Verdict as v:
            self.verdict(v.level, v.title, v.detail)

    def scan_photos(self):
        letter = self.letter()
        if not letter:
            return
        root_dir = f"{letter}:\\"
        self.section(f"scan {root_dir}")
        self.verdict("info", "בודק את התמונות...", "")

        def progress(frac, text):
            self.q.put(("progress", (frac, text)))

        def work():
            self.require_mounted(letter)
            return scan_media(root_dir, progress, self.log)

        def done(res, err):
            if isinstance(err, Verdict):
                self.verdict(err.level, err.title, err.detail)
                return
            if err:
                self.verdict("stop", "הבדיקה נכשלה", f"ייתכן שהכרטיס נותק.\n({err})")
                return
            counts = (f"{res['photos']:,} תמונות, {res['videos']:,} סרטונים, {res['other']:,} קבצים אחרים — "
                      f"{res['bytes'] / 1e9:.2f} GB")
            if not res["files"]:
                self.verdict("warn", "לא נמצאו קבצים בכרטיס", f"הכונן {letter}: ריק.")
            elif res["bad"]:
                self.verdict("warn", f"{len(res['bad']):,} מתוך {res['files']:,} קבצים חשודים",
                             counts + "\nהרשימה המלאה בפרטים הטכניים. העתק את הכרטיס למחשב לפני כל פעולה אחרת.")
            else:
                self.verdict("ok", f"כל {res['files']:,} הקבצים שלמים", counts)

        self.run_bg(work, done, with_progress=True)

    def copy_photos(self):
        letter = self.letter()
        if not letter:
            return
        try:
            self.require_mounted(letter)
        except Verdict as v:
            self.verdict(v.level, v.title, v.detail)
            return
        base = filedialog.askdirectory(parent=self.root, title="בחר תיקייה לשמירת הקבצים",
                                       initialdir=desktop_dir())
        if not base:
            return
        dest = os.path.join(os.path.normpath(base), f"כרטיס זיכרון {datetime.datetime.now():%Y-%m-%d %H-%M}")
        src = f"{letter}:\\"
        self.section(f"copy {src} -> {dest}")
        self.verdict("info", "מעתיק את הקבצים...", "")

        def progress(frac, text):
            self.q.put(("progress", (frac, text)))

        def done(res, err):
            if isinstance(err, Verdict):
                self.verdict(err.level, err.title, err.detail)
            elif err:
                self.verdict("stop", "ההעתקה נעצרה", f"ייתכן שהכרטיס או הכונן נותקו.\n({err})")
            elif res["failed"]:
                self.verdict("warn", f"הועתקו {res['copied']:,} קבצים, {len(res['failed']):,} נכשלו",
                             "הרשימה בפרטים הטכניים. נסה להעתיק שוב.")
                os.startfile(res["dest"])
            else:
                self.verdict("ok", f"כל {res['copied']:,} הקבצים הועתקו",
                             f"{res['bytes'] / 1e9:.2f} GB נשמרו בתיקייה:\n{res['dest']}\n"
                             "רק עכשיו, כשיש עותק, אפשר לפרמט את הכרטיס — במצלמה עצמה.")
                os.startfile(res["dest"])

        self.run_bg(lambda: copy_media(src, dest, progress, self.log), done, with_progress=True)

    def toggle_details(self):
        if self.details.winfo_ismapped():
            self.details.pack_forget()
            self.btn_details.config(text=he("הצג פרטים טכניים"))
        else:
            self.details.pack(fill="both", expand=True, padx=20, pady=(0, 16))
            self.btn_details.config(text=he("הסתר פרטים טכניים"))

    def save_report(self):
        name = f"דוח חילוץ כרטיס {datetime.datetime.now():%Y-%m-%d %H-%M-%S}.txt"
        path = os.path.join(desktop_dir(), name)
        with open(path, "w", encoding="utf-8") as f:
            f.write(self.log_text.get("1.0", "end"))
        self.verdict("info", "הדוח נשמר על שולחן העבודה", name)


class ConfirmDialog(tk.Toplevel):
    def __init__(self, app, disk, plan, on_confirm):
        super().__init__(app.root)
        self.app, self.on_confirm = app, on_confirm
        self.title("אישור תיקון")
        self.configure(bg=BG)
        self.transient(app.root)
        self.resizable(False, False)

        body = tk.Frame(self, bg=BG)
        body.pack(fill="both", padx=26, pady=22)
        tk.Label(body, text=he("לתקן את הכרטיס?"), font=app.f_big, bg=BG, fg=NAVY).pack(anchor="e")
        lines = [
            f"דיסק {disk['Number']}: {disk['Name']}, {disk['Size'] / 1e9:.1f} GB",
            "",
            f"•  {REGION:,} בתים בתחילת מערכת הקבצים יוחלפו בעותק הגיבוי שבכרטיס עצמו.",
            f"•  בפועל משתנים {plan.diff_sectors} מתוך {BOOT_SECTORS} הסקטורים.",
            "•  תמונות וסרטונים לא מושפעים.",
            "•  לפני הכתיבה יישמר קובץ עם המצב הנוכחי, כך שאפשר לחזור אחורה.",
        ]
        tk.Label(body, text=he("\n".join(lines)), font=app.f_body, bg=BG, fg=TEXT, justify="right").pack(anchor="e", pady=(10, 14))

        row = tk.Frame(body, bg=BG)
        row.pack(anchor="e")
        self.var = tk.BooleanVar(value=False)
        tk.Checkbutton(row, variable=self.var, command=self.sync, bg=BG, activebackground=BG).pack(side="right")
        label = tk.Label(row, text=he("בדקתי שזה הכרטיס הנכון — הגודל מתאים לכרטיס שלי"),
                         font=app.f_bold, bg=BG, fg=TEXT, cursor="hand2")
        label.pack(side="right")
        label.bind("<Button-1>", lambda _e: (self.var.set(not self.var.get()), self.sync()))

        buttons = tk.Frame(body, bg=BG)
        buttons.pack(fill="x", pady=(20, 0))
        self.ok_button = app.button(buttons, "תקן עכשיו", self.confirm, "danger")
        self.ok_button.pack(side="right")
        app.button(buttons, "ביטול", self.destroy).pack(side="right", padx=10)
        self.sync()

        self.update_idletasks()
        x = app.root.winfo_rootx() + (app.root.winfo_width() - self.winfo_width()) // 2
        y = app.root.winfo_rooty() + (app.root.winfo_height() - self.winfo_height()) // 3
        self.geometry(f"+{max(x, 0)}+{max(y, 0)}")
        self.grab_set()

    def sync(self):
        App.enable(self.ok_button, self.var.get())

    def confirm(self):
        if not self.var.get():
            return
        self.destroy()
        self.on_confirm()


def main():
    try:
        ctypes.windll.shcore.SetProcessDpiAwareness(1)
    except Exception:
        pass
    if not is_admin():
        if relaunch_elevated():
            return
        root = tk.Tk()
        root.title("חילוץ כרטיס זיכרון — חיים קלים")
        root.configure(bg=BG)
        tk.Label(root, text=he("הכלי צריך הרשאות מנהל כדי לקרוא את הכרטיס.\nפתח אותו שוב ואשר את חלון ההרשאות."),
                 font=("Segoe UI", 12), bg=BG, justify="right").pack(padx=30, pady=24)
        tk.Button(root, text=he("סגור"), command=root.destroy, font=("Segoe UI", 11)).pack(pady=(0, 20))
        root.mainloop()
        return
    root = tk.Tk()
    App(root)
    root.mainloop()


if __name__ == "__main__":
    try:
        main()
    except Exception:
        try:
            with open(os.path.join(app_dir(), "sd_rescue_error.log"), "a", encoding="utf-8") as f:
                f.write(f"{datetime.datetime.now()}\n{traceback.format_exc()}\n")
        except OSError:
            pass
        raise
