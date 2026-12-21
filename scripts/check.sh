#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

if grep -nE '\b(sorry|admit|axiom|native_decide|implemented_by)\b' \
    Myers.lean Myers/*.lean Palomar/Solution.lean; then
  echo 'Review the proof library for placeholders or unsupported declarations.' >&2
  exit 1
fi
make -C scripts/finite verify
