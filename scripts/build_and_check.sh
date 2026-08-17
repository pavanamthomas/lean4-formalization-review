#!/usr/bin/env bash
# Full local validation: no-sorry/admit/axiom scan, then a genuine lake build.
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$root"

if [[ ! -f lean-toolchain ]]; then
  echo "error: lean-toolchain is missing" >&2
  exit 1
fi

if [[ ! -f lakefile.toml ]]; then
  echo "error: lakefile.toml is missing" >&2
  exit 1
fi

echo "==> Toolchain pin"
cat lean-toolchain

echo "==> Rejecting sorry, admit, and custom axioms"
bash scripts/check_no_sorry.sh

echo "==> lake build"
lake build

echo "==> build_and_check: SUCCESS"
