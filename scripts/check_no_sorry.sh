#!/usr/bin/env bash
# Reject sorry, admit, and custom axiom declarations in project sources.
# Incorrect candidate formalizations must live only in comments or docs.
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$root"

mapfile -t lean_files < <(find . -name '*.lean' -not -path './.lake/*' | sort)
if [[ ${#lean_files[@]} -eq 0 ]]; then
  echo "error: no project .lean files found" >&2
  exit 1
fi

fail=0

sorry_hits="$(rg -n --pcre2 '(?<![\w.])sorry(?![\w.])' "${lean_files[@]}" || true)"
if [[ -n "$sorry_hits" ]]; then
  echo "error: found sorry in project Lean sources:" >&2
  echo "$sorry_hits" >&2
  fail=1
fi

admit_hits="$(rg -n --pcre2 '(?<![\w.])admit(?![\w.])' "${lean_files[@]}" || true)"
if [[ -n "$admit_hits" ]]; then
  echo "error: found admit in project Lean sources:" >&2
  echo "$admit_hits" >&2
  fail=1
fi

axiom_hits="$(rg -n --pcre2 '^\s*axiom\s+' "${lean_files[@]}" || true)"
if [[ -n "$axiom_hits" ]]; then
  echo "error: found custom axiom declarations in project Lean sources:" >&2
  echo "$axiom_hits" >&2
  fail=1
fi

if [[ "$fail" -ne 0 ]]; then
  exit 1
fi

echo "check_no_sorry: no sorry, admit, or custom axiom declarations in project sources"
echo "scanned ${#lean_files[@]} Lean files"
