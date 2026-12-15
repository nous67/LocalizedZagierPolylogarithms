#!/usr/bin/env bash
# Run from an extracted project. Reference files are left intact.
set -euo pipefail
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
if [[ -f SHA256SUMS ]]; then
  if command -v shasum >/dev/null 2>&1; then
    shasum -a 256 -c SHA256SUMS > /dev/null
  else
    sha256sum -c SHA256SUMS > /dev/null
  fi
  echo "Archive manifest verified."
fi
python3 audit_sources.py
python3 check_log.py
python3 check_scope.py
python3 measure_results.py | diff -u result-counts.txt -
python3 verify_binary.py
python3 check_cuts.py
python3 check_depth_words.py
if [[ "${1:-}" == --records ]]; then
  echo "Bundled records checked. No Lean process invoked."
  exit 0
fi
out="$(mktemp -d ./reproduction.XXXXXXXX)"
echo "New logs will be kept in $out"
lean --version
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
  lake exe cache get
fi
lake build > "$out/build.log" 2>&1 || { tail -60 "$out/build.log"; exit 1; }
python3 check_log.py "$out/build.log"
lake env lean -s65536 stages/Statements.lean > "$out/statements.txt"
diff -u statements.txt "$out/statements.txt"
lake env lean -s65536 stages/TraceResults.lean > "$out/result-dependencies.tsv"
python3 check_scope.py "$out/result-dependencies.tsv"
python3 measure_results.py "$out/result-dependencies.tsv" > "$out/result-counts.txt"
diff -u result-counts.txt "$out/result-counts.txt"
lake env lean -s65536 --run stages/KernelCheck.lean > "$out/kernel-check.txt"
grep -F 'distinct safe declarations' "$out/kernel-check.txt"
tail -2 "$out/kernel-check.txt"
grep -qF 'Lean kernel replay passed against Mathlib.' "$out/kernel-check.txt"
echo "Build, dependency and kernel checks passed."

