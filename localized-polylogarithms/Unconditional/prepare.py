#!/usr/bin/env python3
"""Prepare only the Lake targets needed by the three independent proof builds."""
import argparse
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
import verify

ROOT = verify.ROOT


def run(cwd, *cmd):
    subprocess.run(cmd, check=True, cwd=cwd)


def pinned(folder, repo, rev, sparse=None):
    if not folder.exists():
        folder.mkdir(parents=True)
        run(folder, "git", "init", "-q")
        run(folder, "git", "remote", "add", "origin", "https://github.com/" + repo + ".git")
    if not (folder / ".git").exists():
        raise RuntimeError(f"Expected a dedicated git checkout in {folder}")
    if not (folder / "README.md").exists():
        if verify.read(folder, "git", "remote", "get-url", "origin") != "https://github.com/" + repo + ".git":
            raise RuntimeError(f"Unexpected origin for {folder}")
        opts = []
        if sparse:
            run(folder, "git", "config", "remote.origin.promisor", "true")
            run(folder, "git", "config", "remote.origin.partialclonefilter", "blob:none")
            run(folder, "git", "sparse-checkout", "init", "--cone")
            run(folder, "git", "sparse-checkout", "set", sparse)
            opts.append("--filter=blob:none")
        run(folder, "git", "fetch", "--depth=1", "--no-tags", *opts, "origin", rev)
        run(folder, "git", "checkout", "--detach", rev)
    if verify.read(folder, "git", "rev-parse", "HEAD") != rev:
        raise RuntimeError(f"Unexpected source revision in {folder}")


def stage(deps):
    tau = deps / "TauCeti"
    oai = deps / "math"
    rank = deps / "Rank"
    pinned(tau, "TauCetiProject/TauCeti", verify.PINS["Tau"][0])
    pinned(oai, "openai/math", verify.PINS["OpenAI"][0], "lean/OAI/NumberTheory/Transcendence")
    rank.mkdir(parents=True, exist_ok=True)
    for name in ("lakefile.toml", "lean-toolchain", "lake-manifest.json"):
        src, dst = ROOT / "OpenAI" / name, rank / name
        if not dst.exists():
            shutil.copyfile(src, dst)
        elif src.read_bytes() != dst.read_bytes():
            raise RuntimeError(f"Refusing to overwrite different configuration in {dst}")
    link = rank / "OAI"
    if not link.exists():
        link.symlink_to(oai / "lean/OAI", target_is_directory=True)
    if link.resolve() != (oai / "lean/OAI").resolve():
        raise RuntimeError(f"Unexpected OAI source path at {link}")
    return tau, rank


def targets(name, path, project, tau):
    if name == "Project":
        return ["SourceZagier", "ZagierFinal"], ["Mathlib"]
    prefix = "OAI." if name == "OpenAI" else "TauCeti."
    with tempfile.TemporaryDirectory() as tmp:
        files = verify.source_files(name, project, Path(tmp), tau)
    roots = {m for text in files.values() for m in verify.imports(text)}
    upstream = sorted(m for m in roots if m.startswith(prefix))
    seen = set()
    todo = list(upstream)
    while todo:
        mod = todo.pop()
        if mod in seen:
            continue
        seen.add(mod)
        source = path / (mod.replace(".", "/") + ".lean")
        for sub in verify.imports(source.read_text()):
            if sub.startswith(prefix):
                todo.append(sub)
            elif sub.startswith("Mathlib"):
                roots.add(sub)
    return upstream, sorted(m for m in roots if m.startswith("Mathlib"))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--project", type=Path, default=ROOT.parent / "Lean")
    p.add_argument("--deps", type=Path, default=ROOT / ".deps")
    p.add_argument("--existing", nargs=2, type=Path, metavar=("TAU", "RANK"),
                   help="use existing Lake projects without cloning or staging")
    p.add_argument("--no-cache", action="store_true", help="skip mathlib cache retrieval")
    p.add_argument("--plan", action="store_true", help="show build targets for existing sources")
    a = p.parse_args()
    project = a.project.resolve()
    if a.existing:
        tau, rank = [d.resolve() for d in a.existing]
    elif a.plan:
        tau, rank = a.deps.resolve() / "TauCeti", a.deps.resolve() / "Rank"
    else:
        tau, rank = stage(a.deps.resolve())
    for name, path in (("Project", project), ("OpenAI", rank), ("Tau", tau)):
        modules, math = targets(name, path, project, tau)
        print(f"{name} uses {len(math)} mathlib targets and {len(modules)} direct imports.", flush=True)
        if a.plan:
            print("\n".join(modules))
            continue
        if not a.no_cache:
            run(path, "lake", "exe", "cache", "get", *math)
        run(path, "lake", "build", *["+" + m for m in modules])


if __name__ == "__main__":
    main()
