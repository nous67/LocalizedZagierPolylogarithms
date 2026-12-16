"""Build the applications with the existing Zagier toolchain. Python 3.11+."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
PROJECT = ROOT.parent / "localized-polylogarithms" / "Lean"
BUILD = PROJECT / ".lake" / "build" / "lib" / "lean"
RECORD = ROOT / "SHA256SUMS"


def records(update):
    paths = sorted(p for p in ROOT.rglob("*") if p.is_file() and p != RECORD
                   and "__pycache__" not in p.parts and p.name != ".DS_Store")
    lines = [f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.relative_to(ROOT).as_posix()}\n"
             for p in paths]
    if update:
        RECORD.write_text("".join(lines), encoding="utf-8")
    elif RECORD.read_text(encoding="utf-8") != "".join(lines):
        raise SystemExit("Application files differ from SHA256SUMS. Review the changes.")
    print(f"{len(lines)} application files " + ("recorded" if update else "matched"), flush=True)


def examples():
    for script in sorted(ROOT.glob("*/checks/check_*.py")):
        print(f"Running {script.relative_to(ROOT)}", flush=True)
        subprocess.run([sys.executable, "-I", script], cwd=script.parent, check=True)


def sources():
    # Shared flat module namespace, one import per line.
    files = sorted(ROOT.glob("*/Lean/*.lean"))
    if not files or len(files) != len(set(p.stem for p in files)):
        raise SystemExit("Missing or duplicate application module")
    pending = {p.stem: p for p in files}
    while pending:
        for name, path in list(pending.items()):
            imports = re.findall(r"^import\s+(\S+)", path.read_text(encoding="utf-8"), re.M)
            if not set(imports).intersection(pending):
                if (BUILD / (name + ".olean")).exists():
                    raise SystemExit(f"Overlapping project module {name}")
                yield pending.pop(name)
                break
        else:
            raise SystemExit(f"Cyclic application imports {sorted(pending)}")


def replay_all(env, tmp, modules):
    # The unmodified checker reads *.lean and .lake/build/lib/lean/*.olean
    # in its working directory. Present both sets through temporary links.
    work = tmp / "replay"
    dest = work / ".lake/build/lib/lean"
    dest.mkdir(parents=True)
    for src in [*sorted(PROJECT.glob("*.lean")), *modules]:
        obj = (BUILD if src.parent == PROJECT else tmp) / (src.stem + ".olean")
        if not obj.is_file():
            raise SystemExit(f"Missing {obj.name}. Run the main build first.")
        (work / src.name).symlink_to(src)
        (dest / obj.name).symlink_to(obj)
    print("Replaying the project and applications over Mathlib", flush=True)
    subprocess.run(["lean", "-s65536", "--run", PROJECT / "stages" / "KernelCheck.lean"],
                   check=True, cwd=work, env=env)


def lean(tmp, replay):
    if not (BUILD / "SourceZagier.olean").is_file():
        raise SystemExit("Run (cd localized-polylogarithms && bash verify.sh --full) first.")
    def lake(key):
        return subprocess.check_output(["lake", "env", "printenv", key],
                                       cwd=PROJECT, text=True).strip()
    paths = [(PROJECT / s).resolve() for s in lake("LEAN_PATH").split(os.pathsep) if s]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [tmp, *paths])), PATH=lake("PATH"))
    modules = list(sources())
    reports = 0
    for src in modules:
        print(f"Checking {src.relative_to(ROOT)}", flush=True)
        obj = tmp / (src.stem + ".olean")
        cmd = ["lean", "-s65536", "--root=" + str(src.parent), "-o", obj, src]
        proc = subprocess.run(cmd, cwd=PROJECT, env=env, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(proc.stdout, end="", flush=True)
        proc.check_returncode()
        if "warning:" in proc.stdout:
            raise SystemExit(f"Lean warnings in {src.name}")
        names = re.findall(r"^#print axioms (\S+)", src.read_text(encoding="utf-8"), re.M)
        if not names:
            raise SystemExit(f"No axiom report in {src.name}")
        for name in names:
            match = re.search(r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^]]*)\]",
                              proc.stdout)
            if match:
                used = set(match[1].replace(",", " ").split())
                if used <= {"propext", "Classical.choice", "Quot.sound"}:
                    continue
            if f"'{name}' does not depend on any axioms" not in proc.stdout:
                raise SystemExit(f"Check the axiom report for {name}")
        reports += len(names)
    print(f"{len(modules)} application modules, {reports} axiom reports passed.", flush=True)
    if replay:
        replay_all(env, tmp, modules)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for flag, help_text in [
        ("records", "check the application file inventory and digests"),
        ("examples", "run all finite checks, including the numerical experiments"),
        ("lean", "compile all applications from source and check selected axiom lists"),
        ("replay", "also replay all safe project and application declarations"),
        ("full", "run records, examples, Lean checks and joint replay"),
        ("update", "replace SHA256SUMS with the current file inventory and digests"),
    ]:
        parser.add_argument("--" + flag, action="store_true", help=help_text)
    args = parser.parse_args()
    if not any(vars(args).values()):
        parser.print_help()
    if args.update and (args.full or args.records):
        parser.error("Run --update separately from verification.")
    if args.update or args.full or args.records:
        records(args.update)
    if args.examples or args.full:
        examples()
    if args.lean or args.replay or args.full:
        with tempfile.TemporaryDirectory(prefix="zagier-") as out:
            lean(Path(out), args.replay or args.full)
