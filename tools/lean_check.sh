#!/usr/bin/env bash
# Compile a catalogue proof, reduction or statement with the project checker.
# Usage: bash tools/lean_check.sh proofs/<id>.lean
set -euo pipefail

file="${1:?Usage: lean_check.sh <file.lean>}"
if [[ ! -f "$file" ]]; then
  echo "File not found: $file" >&2
  exit 1
fi
root="$(cd "$(dirname "$0")/.." && pwd -P)"
file="$(cd "$(dirname "$file")" && pwd -P)/$(basename "$file")"
cd "$root"
exec tools/check.sh "${file#"$root"/}"
