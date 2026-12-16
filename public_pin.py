"""Verify the bundled, read-only public import closure, without fetching."""

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
PIN = "fa31d79aa983c1c64f841b34ccf3b853990c7a03"
LOCK = "2df269b367c91e029e80295b8f9d56f986b520db9c89a43fd53673cd960ba82a"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def verify(repo=None):
    manifest = (ROOT / "public.lock.json").read_bytes()
    if digest(manifest) != LOCK:
        raise ValueError("public lock mismatch")
    lock = json.loads(manifest)
    files = lock["files"]
    if lock["commit"] != PIN or len(files) != 32:
        raise ValueError("wrong public release")
    base = ROOT / "public"
    expected = set(files)
    bundled = {p.relative_to(base).as_posix() for p in (base / "PrecedentLean").rglob("*.lean")}
    if bundled | {"lean-toolchain", "LICENSE", "lakefile.toml"} != expected:
        raise ValueError("wrong module set")
    imports = {}
    for name, hashes in files.items():
        path = base / name
        if path.resolve() != path:
            raise ValueError(f"linked public file {name}")
        data = path.read_bytes()
        blob = hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()
        if blob != hashes["blob"] or digest(data) != hashes["sha256"]:
            raise ValueError(f"public pin mismatch in {name}")
        if name.endswith(".lean"):
            imports[name] = [m.replace(".", "/") + ".lean" for m in re.findall(
                r"(?m)^import (PrecedentLean[.][A-Za-z._0-9]+)", data.decode())]
        if repo is not None:
            # Only an explicit local Git path and the named public commit.
            env = {**os.environ, "GIT_NO_LAZY_FETCH": "1", "GIT_OPTIONAL_LOCKS": "0",
                   "GIT_NO_REPLACE_OBJECTS": "1", "GIT_TERMINAL_PROMPT": "0"}
            ref = subprocess.check_output(
                ["git", "--no-optional-locks", "-C", os.fspath(repo),
                 "cat-file", "blob", PIN + ":" + name], env=env, timeout=30)
            if data != ref:
                raise ValueError(f"object differs for {name}")
    todo, seen = [lock["root"].replace(".", "/") + ".lean"], set()
    while todo:
        name = todo.pop()
        if name not in seen:
            seen.add(name)
            todo.extend(imports[name])
    if seen != bundled or (ROOT / "lean-toolchain").read_bytes() != (base / "lean-toolchain").read_bytes():
        raise ValueError("wrong import closure or toolchain")
    return f"{PIN} | {len(seen)} modules | {len(files)} blobs | lock {LOCK}"


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify-from", type=Path, metavar="LOCAL_GIT_DIRECTORY")
    args = parser.parse_args()
    if not sys.flags.isolated or not sys.dont_write_bytecode or sys.version_info < (3, 12):
        parser.error("use Python 3.12 or newer with -I -B")
    print(verify(args.verify_from))
