"""Assemble the pinned Lean supplement without caches or unrelated working files."""

from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
REV = "9e969aee7217c99bfa7f1e91e88b7c9c2969326e"
EXPECTED = "2b61c22355d5f4ef77a86e07abe602fc3c93df72f0f61cd8dec162e727d5dbd2"
NAME = "forced-lattice-stages-verification"
PREFIX = NAME + "/"
REFERENCE = f"https://github.com/kummahiih/forced-lattice-stages-lean/blob/{REV}/paper/Forced-stages.pdf"


def checksums(files):
    return "".join(f"{sha256(data).hexdigest()}  {name}\n"
                   for name, data in sorted(files.items())).encode()


def package():
    paths = ["LICENSE", "CLAIMS.md", "replay.sh", "lean-toolchain", "lakefile.toml",
             "lake-manifest.json", "ForcedLatticeStages.lean", "checks/RESULTS.md",
             "checks/Audit.lean"]
    paths += [p.relative_to(ROOT).as_posix()
              for p in (ROOT / "ForcedLatticeStages").rglob("*.lean")]
    files = {path: (ROOT / path).read_bytes() for path in paths}
    digest = sha256(checksums(files)).hexdigest()
    if digest != EXPECTED:
        raise SystemExit(f"Proof inputs differ from {REV}. Input digest {digest}")
    files["CLAIMS.md"] = files["CLAIMS.md"].replace(
        b"](paper/Forced-stages.pdf)", f"]({REFERENCE})".encode())
    files["README.md"] = (HERE / "verification.md").read_bytes()
    files["SHA256SUMS"] = checksums(files)
    output = HERE / (NAME + ".zip")
    with ZipFile(output, "w") as archive:
        for path, data in sorted(files.items()):
            info = ZipInfo(PREFIX + path, date_time=(2026, 12, 31, 0, 0, 0))
            info.create_system = 3
            info.external_attr = (0o100755 if path == "replay.sh" else 0o100644) << 16
            archive.writestr(info, data, compress_type=ZIP_DEFLATED, compresslevel=9)
    with ZipFile(output) as archive:
        if archive.testzip() is not None or any(
                archive.read(PREFIX + path) != data for path, data in files.items()):
            raise RuntimeError("Archive verification failed")
    print(f"Verified {len(files)} entries in {output.name}")


if __name__ == "__main__":
    package()
