#!/usr/bin/env bash
# Run from anywhere. Only --full executes Lean.
set -euo pipefail
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
case "${1:---records}" in
  --records) bash Lean/reproduce.sh --records ;;
  --full)    bash Lean/reproduce.sh ;;
  *) echo 'Usage: bash verify.sh [--records|--full]' >&2; exit 2 ;;
esac
export PYTHONDONTWRITEBYTECODE=1
python3 scripts/supplements.py
if [[ "${1:---records}" == --full ]]; then
  out=$(mktemp -d "${TMPDIR:-/tmp}/scalar-checks.XXXXXXXX")
  trap 'rm -f "$out"/{CycleComparison,DepthFromTwoTests,HodgeDescent}.txt; rmdir "$out"' EXIT
  cd Lean
  for name in CycleComparison DepthFromTwoTests HodgeDescent; do
    echo "Checking $name.lean"
    lake env lean -s65536 "../$name.lean" | tee "$out/$name.txt"
    diff -u "../Checks/$name.txt" "$out/$name.txt"
  done
  echo 'All three additional files checked. The 23 printed axiom reports match.'
fi
