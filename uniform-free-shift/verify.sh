#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$(lean --print-prefix)/bin:$PATH"
python3 hygiene.py
lake build
lake env lean --run CheckSignatures.lean
lake env lean CheckAxioms.lean
lake env lean CheckStatements.lean
mapfile -t names < <(python3 -c 'import json; print(*json.load(open("comparator.json"))["theorem_names"], sep="\n")')
# Include the kernel primitives checked by Lake 4.37 Comparator.
names+=(Quot Quot.mk Quot.lift Quot.ind propext Classical.choice Quot.sound
  Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land
  Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce
  Nat String String.mk Char optParam autoParam semiOutParam outParam)
lake env leanexport Solution -- "${names[@]}" > .lake/exports.jsonl
lake env leanexport Challenge -- "${names[@]}" > .lake/challenge.jsonl
cat > .lake/nanoda.json <<'JSON'
{
  "export_file_path": ".lake/exports.jsonl",
  "num_threads": 8,
  "stack_size_bytes": 268435456,
  "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "pp_to_stdout": true,
  "print_success_message": true
}
JSON
lake env nanoda_bin .lake/nanoda.json
lake comparator --challenge-from-export .lake/challenge.jsonl --solution-from-export .lake/exports.jsonl "$@"
