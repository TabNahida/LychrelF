#!/usr/bin/env python3
"""Restore the complete audited release using only this checkout and Python 3.11+."""
import argparse
from hashlib import file_digest, sha256
import json
import lzma
from pathlib import Path, PurePosixPath
from shutil import copyfileobj
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def check(condition, reason):
    if not condition:
        raise ValueError(reason)


def digest(path):
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def local(folder, key):
    parts = PurePosixPath(key)
    check(parts.parts and not parts.is_absolute() and ".." not in parts.parts and
          parts.as_posix() == key and not any(c in key for c in "\\:\r\n\0"), "bad path")
    path = folder.joinpath(*parts.parts)
    check(path.resolve() == path, "unexpected symlink at "+key)
    return path


def inventory(plain):
    items = {}
    for line in plain.decode("utf-8").splitlines():
        sha, key = line.split("  ", 1)
        check(len(sha) == 64 and key not in items and int(sha, 16) >= 0, "invalid inventory")
        items[key] = sha
    return items


def restore_file(src, dst):
    if src.suffix == ".xz":
        with lzma.open(src, "rb") as inp, dst.open("xb") as out:
            copyfileobj(inp, out, length=1 << 20)
    else:
        with src.open("rb") as inp, dst.open("xb") as out:
            copyfileobj(inp, out, length=1 << 20)


def inner(path, support, packed):
    """Avoid duplicating the historical source tree or Git objects in the archive."""
    base = path.stem+"/"
    listing = support.read(base+"SHA256SUMS")
    entries = inventory(listing)

    def emit(out, key, raw):
        info = ZipInfo(base+key, date_time=(2026, 12, 19, 0, 0, 0))
        info.create_system = 3
        info.external_attr = 0o100644 << 16
        out.writestr(info, raw, compress_type=ZIP_DEFLATED, compresslevel=6)

    with ZipFile(path, "x") as out:
        for key, sha in sorted(entries.items()):
            if base+key in packed:
                raw = support.read(base+key)
            elif key.startswith(("catalogue/", "export/")):
                p = local(HERE, key)
                if key.endswith(".ndjson"):
                    with lzma.open(local(HERE, key+".xz"), "rb") as stream:
                        raw = stream.read()
                else:
                    raw = p.read_bytes()
            else:
                raw = local(ROOT, key).read_bytes()
            check(sha256(raw).hexdigest() == sha, "changed dependency "+key)
            emit(out, key, raw)
            del raw
        emit(out, "SHA256SUMS", listing)


def restore(folder, record):
    with ZipFile(HERE/"support.zip") as support:
        packed = set(support.namelist())
        check(len(packed) == len(support.namelist()), "repeated support file")
        for key, sha in sorted(record["files"].items()):
            out = local(folder, key)
            out.parent.mkdir(exist_ok=True, parents=True)
            if key in record["archives"]:
                print("Rebuilding", key, flush=True)
                inner(out, support, packed)
            elif "outer/"+key in packed:
                out.write_bytes(support.read("outer/"+key))
            else:
                src = key+".xz" if key in record["compressed"] else key
                restore_file(local(HERE, src), out)
            check(digest(out) == sha, "different bytes for "+key+
                  (" (check the zlib version)" if key in record["archives"] else ""))
        check(inventory((folder/"SHA256SUMS").read_bytes()) ==
              {k: v for k, v in record["files"].items() if k != "SHA256SUMS"}, "outer manifest")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=ROOT/"build"/"verified",
                        help="new directory for the restored files")
    parser.add_argument("--zip", action="store_true", help="also reconstruct the outer ZIP")
    args = parser.parse_args()
    out = args.output.resolve()
    if out.exists():
        parser.error("choose a new output directory, existing files are never replaced")
    record = json.loads((HERE/"distribution.json").read_bytes())
    check(digest(HERE/"support.zip") == record["support_sha256"], "support.zip")
    out.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=out.parent) as tmp:
        folder = Path(tmp)/"release"
        folder.mkdir()
        restore(folder, record)
        command = [sys.executable, "-I", "-B", "verify_bundle.py"]
        if args.zip:
            command += ["--repack-to", "repacked"]
        subprocess.run(command, cwd=folder, check=True)
        if args.zip:
            archive = folder/"repacked"/record["archive"]
            check(digest(archive) == record["archive_sha256"], "outer ZIP digest")
        check(not out.exists(), "destination exists")
        folder.rename(out)
    print("Restored", len(record["files"]), "files to", out)


if __name__ == "__main__":
    main()
