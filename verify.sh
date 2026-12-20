#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

lake build
out="$(mktemp)"
trap 'rm -f "$out"' EXIT
lake env lean Audit.lean | tee "$out"
# Every audited result in this pinned Lean release uses exactly these axioms.
count=$(grep -c '^#print axioms ' Audit.lean)
got=$(grep -Fc "depends on axioms: [propext, Classical.choice, Quot.sound]" "$out" || true)
if [ "$got" -ne "$count" ] || [ "$got" -eq 0 ]; then
  echo "Review the axiom report. Expected $count standard entries, found $got." >&2
  exit 1
fi
make -C paper verify
