#!/usr/bin/env bash
# Build the exact Lean statements. Optional checks replay the proofs.
set -euo pipefail
cd "$(dirname "$0")"

usage() {
  echo "Usage: $0 [--skip-cache] [--nanoda] [--replay | --fresh]"
}
cache=yes
nanoda=no
replay=none
for option in "$@"; do
  case "$option" in
    --skip-cache) cache=no ;;
    --nanoda) nanoda=yes ;;
    --replay|--fresh)
      if [[ "$replay" != none ]]; then usage >&2; exit 2; fi
      replay="$option" ;;
    -h|--help) usage; exit 0 ;;
    *) usage >&2; exit 2 ;;
  esac
done

# Importing Mathlib for concurrent Lean processes can consume substantial memory.
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lean --version
if [[ "$cache" == yes ]]; then
  # Fetch just the transitive dependencies used by the proof.
  modules=()
  while IFS= read -r module; do
    modules+=("$module")
  done < <(awk '(($1 == "public" && $2 == "import") || ($1 == "import" && $2 == "all")) && $3 ~ /^Mathlib\./ {print $3}' \
    ./*.lean Gain55/*.lean DoubleGap/*.lean LonelyRunner/*.lean | LC_ALL=C sort -u)
  if (( ${#modules[@]} == 0 )); then
    echo "No Mathlib imports found." >&2
    exit 1
  fi
  lake exe cache get "${modules[@]}"
fi

lake build
lake env lean --run CheckSignatures.lean
lake env lean CheckAxioms.lean
lake env lean Verify.lean
echo "The 5.5% proof passed the axiom checks."
if [[ "$nanoda" == yes ]]; then
  lake env leanexport Solution -- LonelyRunner.gain55 > .lake/gain55.jsonl
  lake env nanoda_bin nanoda.json
fi
case "$replay" in
  --replay) lake env leanchecker -v LonelyRunner DoubleGap Gain55 ;;
  --fresh) lake env leanchecker -v --fresh Gain55 ;;
esac
