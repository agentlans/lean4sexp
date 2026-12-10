#!/usr/bin/env bash
# Parse every .lean file below DIR and report how many parse without errors.
#   tests/corpus.sh [DIR] [JOBS] [-- lean4sexp options]
# DIR defaults to the Lean toolchain's own sources, options to --imports=file.
# LEAN4SEXP_BIN selects the binary (default: this repository's build), e.g.
#   LEAN4SEXP_BIN=$(scripts/lean4sexp-build "$(cat ~/mathlib4/lean-toolchain)") \
#     tests/corpus.sh ~/mathlib4/Mathlib 12 -- --lake=$HOME/mathlib4
# Exit status of each file: 0 ok, 1 parse errors, 2 environment/IO error.
# Do not rebuild the binary while this runs (files would fail with 127).
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
BIN="${LEAN4SEXP_BIN:-$ROOT/.lake/build/bin/lean4sexp}"
DIR="${1:-$(lean --print-prefix)/src/lean}"
JOBS="${2:-8}"
shift 2 2>/dev/null
[ "${1:-}" = "--" ] && shift
[ $# -gt 0 ] || set -- --imports=file
# CORPUS_LOG=FILE keeps the first stderr lines of every file that did not exit 0
OUT="$(mktemp -d)"
LOG="${CORPUS_LOG:-$OUT/log}"; : > "$LOG"
find "$DIR" -name '*.lean' -print0 |
  xargs -0 -P "$JOBS" -I{} sh -c 'log="$1"; f="$2"; shift 2
    e="$("$@" "$f" 2>&1 >/dev/null)"; s=$?
    [ $s != 0 ] && printf "=== %s %s\n%s\n" "$s" "$f" "$(printf "%s\n" "$e" | head -3)" >> "$log"
    echo "$s $f"' _ "$LOG" {} "$BIN" "$@" > "$OUT/status"
total=$(wc -l < "$OUT/status"); ok=$(grep -c '^0 ' "$OUT/status")
echo "binary: $BIN ($("$BIN" --print-env 2>/dev/null | head -1 | sed 's/.*: //'))"
echo "options: $*"
echo "files: $total, parsed without errors: $ok, with parse errors (exit 1): $(grep -c '^1 ' "$OUT/status"), environment/IO errors (exit 2): $(grep -c '^2 ' "$OUT/status")"
grep -v '^0 ' "$OUT/status" | sort | sed 's/^/  /'
rm -rf "$OUT"
