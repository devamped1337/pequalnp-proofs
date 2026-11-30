"""Verify and reconstruct the research archives, then safely extract regular files."""
import argparse
import hashlib
import json
import lzma
from pathlib import Path
import shutil
import tarfile
import tempfile

ROOT = Path(__file__).resolve().parent

def hashfile(path):
    h = hashlib.sha256()
    with path.open("rb") as src:
        for b in iter(lambda: src.read(1024 * 1024), b""):
            h.update(b)
    return h.hexdigest()

def contained(root, name):
    p = (root / name).resolve()
    p.relative_to(root)
    return p

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--category", action="append", help="Archive name without .tar.xz; repeat to choose multiple categories.")
    parser.add_argument("--output", type=Path, default=ROOT / "research")
    args = parser.parse_args()
    report = json.loads((ROOT / "ARCHIVES.json").read_text(encoding="utf-8"))
    manifest_path = contained(ROOT, report["manifest"]["path"])
    assert hashfile(manifest_path) == report["manifest"]["sha256"], "manifest checksum mismatch"
    with lzma.open(manifest_path, "rt", encoding="utf-8") as f:
        manifest = {item["path"]: item for item in map(json.loads, f)}
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    for a in report["archives"]:
        category = a["archive"].removesuffix(".tar.xz")
        if args.category and category not in args.category:
            continue
        print(f"Verifying {category} ({a['files']} records)")
        with tempfile.TemporaryDirectory() as tmp:
            archive = Path(tmp) / a["archive"]
            with archive.open("wb") as dst:
                for part in a["parts"]:
                    p = contained(ROOT, part["path"])
                    assert p.stat().st_size == part["bytes"] and hashfile(p) == part["sha256"], f"part mismatch: {p.name}"
                    with p.open("rb") as src:
                        shutil.copyfileobj(src,dst)
            assert archive.stat().st_size == a["bytes"] and hashfile(archive) == a["sha256"], "archive checksum mismatch"
            count = 0
            with tarfile.open(archive, "r:xz") as t:
                for m in t:
                    if not m.isfile():
                        raise ValueError(f"unexpected non-regular member: {m.name}")
                    expected = manifest[m.name]
                    assert expected["category"] == category and expected["bytes"] == m.size
                    p = contained(out, m.name)
                    p.parent.mkdir(parents=True, exist_ok=True)
                    with t.extractfile(m) as src, p.open("wb") as dst:
                        shutil.copyfileobj(src,dst)
                    assert hashfile(p) == expected["sha256"], f"file checksum mismatch: {m.name}"
                    count += 1
            assert count == a["files"], f"unexpected archive member count in {category}"
        print(f"Extracted and verified {count} records.")

if __name__ == "__main__":
    main()
