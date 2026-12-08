#!/usr/bin/env python3
"""Prepare the exact Git checkouts and compatibility patches required by OpenAI Math."""

import argparse
import json
import os
import subprocess
import tempfile
from pathlib import Path

LIBRARY = Path(__file__).resolve().parents[1]
PIN = "3344da59991ed94f9ba711217b29c1d760badfa6"
UPSTREAM = "https://github.com/openai/math.git"


def git(directory, *args, capture=False, check=True):
    return subprocess.run(
        ["git", "-C", directory, *args], text=True, check=check,
        stdout=subprocess.PIPE if capture else None,
        stderr=subprocess.PIPE if capture else None,
    )


def checkout(directory, url, revision, sparse=False):
    if not directory.exists():
        directory.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(prefix=".staging-", dir=directory.parent) as temp:
            staging = Path(temp) / "repo"
            staging.mkdir()
            git(staging, "init", "-q")
            git(staging, "remote", "add", "origin", url)
            if sparse:
                git(staging, "sparse-checkout", "set", "lean")
            git(staging, "fetch", "-q", "--depth=1", "--filter=blob:none", "origin", revision)
            git(staging, "checkout", "-q", "--detach", "FETCH_HEAD")
            staging.rename(directory)
    for args, expected in [(("rev-parse", "HEAD"), revision), (("remote", "get-url", "origin"), url)]:
        actual = git(directory, *args, capture=True).stdout.strip()
        if actual != expected:
            raise SystemExit(f"{directory}: expected {expected}, found {actual}")


def share_checkout(alias, directory):
    if alias.resolve() == directory.resolve():
        return
    if alias.exists() or alias.is_symlink():
        raise SystemExit(f"{alias} already exists separately from {directory}")
    alias.parent.mkdir(parents=True, exist_ok=True)
    alias.symlink_to(os.path.relpath(directory, alias.parent), target_is_directory=True)


def patch_checkout(directory, patch):
    if git(directory, "apply", "--reverse", "--check", patch, capture=True, check=False).returncode == 0:
        return
    git(directory, "apply", "--check", patch)
    git(directory, "apply", patch)
    git(directory, "apply", "--reverse", "--check", patch)


def packages(manifest):
    entries = json.loads(manifest.read_text())["packages"]
    return {p["name"].strip("«»"): p for p in entries}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workspace", type=Path, default=LIBRARY,
                        help="root Lake project (defaults to this library)")
    workspace = parser.parse_args().workspace.resolve()
    target = workspace / ".lake" / "packages"
    upstream = target / "OAI"
    local = LIBRARY / ".lake" / "packages" / "OAI"
    if local.exists() and not upstream.exists():
        share_checkout(upstream, local)
    checkout(upstream, UPSTREAM, PIN, sparse=True)
    share_checkout(local, upstream)
    lean = upstream.resolve() / "lean"
    git(upstream, "diff", "--exit-code", "HEAD", "--", "lean/lake-manifest.json", "lean/patches",
        "lean/lakefile.lean")
    upstream_deps = packages(lean / "lake-manifest.json")
    library_deps = packages(LIBRARY / "lake-manifest.json")
    for name, lock in library_deps.items():
        if name == "OAI":
            continue
        source = upstream_deps[name]
        if lock["type"] == "path":
            directory = lean / ".lake" / "packages" / name
        else:
            if (lock["url"], lock["rev"]) != (source["url"], source["rev"]):
                raise SystemExit(f"Inconsistent dependency locks for {name}")
            directory = target / name
        checkout(directory, source["url"], source["rev"])
        patch = lean / "patches" / f"{name}-lean4341.patch"
        if patch.exists():
            patch_checkout(directory, patch)
    print(f"Prepared OpenAI Math at {PIN} in {upstream}")


if __name__ == "__main__":
    main()
