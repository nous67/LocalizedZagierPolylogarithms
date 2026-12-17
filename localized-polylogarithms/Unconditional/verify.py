#!/usr/bin/env python3
"""Rebuild all of the new Lean modules in fresh directories and audit their endpoints."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
import definitions
import window

ROOT = Path(__file__).resolve().parent
PINS = {
    "Project": ("94925049187a7c7239cc0af433aed4c841639914", "f897ebcf72cd16f89ab4577d0c826cd14afaafc7"),
    "OpenAI": ("d8a83e95f2784780115951f4e26343f0de305676", "d13f23b723b8a846827a245b89c10fc7d3f11612"),
    "Tau": ("3950d3e65adecfd7c8ff05aa7e8f406370c30566", "b19a33db3379b26e9dd8e640ee93c4f0548fca0a"),
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def read(cwd, *args):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def source_files(name, project, dest, tau):
    for source in sorted((ROOT / name).glob("*.lean")):
        shutil.copyfile(source, dest / source.name)
    if name != "Project":
        definitions.generate(project, dest / "ProjectDefs.lean")
        for source in (ROOT / "Shared").glob("*.lean"):
            shutil.copyfile(source, dest / source.name)
        if name == "OpenAI":
            definitions.prebloch(tau, dest / "TCPreBloch.lean")
        else:
            (dest / "TCPreBloch.lean").write_text("import TauCeti.RingTheory.BlochGroup.PreBloch\n")
    if name == "Tau":
        window.generate(project, dest / "WindowCore.lean")
        window.positive(project, dest / "PositiveCore.lean")
    return {p.stem: p.read_text() for p in sorted(dest.glob("*.lean"))}


def imports(text):
    return re.findall(r"^(?:(?:public|private|meta|all) )*import (?:all |meta )?([\w.]+)", text, re.M)


def ordered(files):
    done = set()
    while len(done) < len(files):
        new = [m for m in files if m not in done and
               not (set(imports(files[m])) & files.keys()) - done]
        if not new:
            raise ValueError("Cyclic local imports")
        for module in new:
            yield module
            done.add(module)


def audit(source, log):
    expected = re.findall(r"^#print axioms ([\w.']+)", source, re.M)
    found = {}
    for name, values in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log):
        values = {v.strip() for v in values.split(",") if v.strip()}
        if not values <= ALLOWED:
            raise RuntimeError(f"{name} has unexpected dependencies {values - ALLOWED}")
        found[name] = sorted(values)
    for name in re.findall(r"'([^']+)' does not depend on any axioms", log):
        found[name] = []
    if set(expected) != found.keys():
        raise RuntimeError(f"Incomplete audit for {set(expected) ^ found.keys()}\n{log}")
    if re.search(r"(?m)^\s*(?:axiom|sorry\b|admit\b|unsafe\b)|\bnative_decide\b", source):
        raise RuntimeError("Unexpected axiom, proof escape or native decision")
    return found


def check(name, roots):
    dep = roots[name]
    upstream = (dep / {"Tau": "TauCeti", "OpenAI": "OAI", "Project": "."}[name]).resolve()
    revision = read(upstream, "git", "rev-parse", "HEAD")
    mathlib = read(dep / ".lake/packages/mathlib", "git", "rev-parse", "HEAD")
    if mathlib != PINS[name][1] or (name != "Project" and revision != PINS[name][0]):
        raise ValueError(f"Wrong dependency revision for {name}: {revision}, {mathlib}")
    if name == "Project" and revision != PINS[name][0]:
        print(f"Using project revision {revision} (original reference {PINS[name][0]})", flush=True)
    # A committed copy of this directory may advance the main project revision.
    # The compiler, the full contents of the generated modules and their hashes
    # are audited regardless of the project's current branch name.
    pin = (ROOT / name / "lean-toolchain").read_text().strip()
    if (dep / "lean-toolchain").read_text().strip() != pin:
        raise ValueError(f"Unexpected toolchain at {dep}")
    sysroot, path = read(dep, "lake", "env", sys.executable, "-c",
        "import os; print(os.environ['LEAN_SYSROOT']); print(os.environ['LEAN_PATH'])").splitlines()[-2:]
    lean = Path(sysroot) / "bin/lean"
    compiler = read(dep, lean, "--version")
    if "version " + pin.split(":v")[1] not in compiler:
        raise ValueError(f"Unexpected Lean binary: {compiler}")
    result = dict(compiler=compiler, upstream=revision, mathlib=mathlib, modules={})
    with tempfile.TemporaryDirectory(prefix=f"zagier-{name}-") as build:
        dest = Path(build)
        if name == "OpenAI" and read((roots["Tau"] / "TauCeti").resolve(), "git", "rev-parse", "HEAD") != PINS["Tau"][0]:
            raise ValueError("Tau Ceti pre-Bloch presentation must be read at the pinned revision")
        files = source_files(name, roots["Project"], dest, roots["Tau"])
        env = dict(os.environ, LEAN_PATH=build + os.pathsep + path,
                   LEAN_NUM_THREADS=os.environ.get("ZAGIER_LEAN_THREADS", "2"))
        for module in ordered(files):
            print(f"{name}/{module}", flush=True)
            proc = subprocess.run([lean, "-DwarningAsError=true", "-o", module + ".olean",
                                  module + ".lean"], cwd=dest, env=env, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, text=True)
            if proc.returncode:
                raise RuntimeError(f"{name}/{module} failed\n{proc.stdout}")
            axioms = audit(files[module], proc.stdout)
            result["modules"][module] = {
                "sha256": hashlib.sha256(files[module].encode()).hexdigest(), "audit": axioms}
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--project", type=Path, default=ROOT.parent / "Lean")
    p.add_argument("--openai", type=Path, default=ROOT / ".deps" / "Rank")
    p.add_argument("--tau", type=Path, default=ROOT / ".deps" / "TauCeti")
    p.add_argument("--only", choices=PINS, nargs="+", default=list(PINS))
    p.add_argument("--jobs", type=int, default=1, help="Independent toolchains in parallel (1 to 3)")
    p.add_argument("--report", type=Path)
    args = p.parse_args()
    roots = {name: getattr(args, name.lower()).resolve() for name in PINS}
    with ThreadPoolExecutor(min(3, args.jobs)) as pool:
        results = dict(zip(args.only, pool.map(lambda name: check(name, roots), args.only)))
    if args.report:
        args.report.write_text(json.dumps(results, indent=2, ensure_ascii=False) + "\n")
    modules = [m for r in results.values() for m in r["modules"].values()]
    print(f"Passed {len(modules)} module checks and {sum(len(m['audit']) for m in modules)} axiom checks.")


if __name__ == "__main__":
    main()
