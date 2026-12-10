#!/usr/bin/env bash
# Regression tests for lean4sexp.
#   tests/run_tests.sh           compare against golden files
#   tests/run_tests.sh --update  rewrite golden files (review the diff!)
set -u
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
BIN="$ROOT/.lake/build/bin/lean4sexp"
[ -x "$BIN" ] || { echo "build first: lake build"; exit 2; }
pass=0; fail=0

# 1. golden S-expression output for small snippets (AST mode, compact)
cd "$ROOT/tests/cases"
for f in *.lean; do
  exp="${f%.lean}.expected"
  out="$("$BIN" --compact "$f" 2>/dev/null)"
  if [ "${1:-}" = "--update" ]; then printf '%s\n' "$out" > "$exp"; continue; fi
  if [ "$out" = "$(cat "$exp")" ]; then pass=$((pass+1)); else
    fail=$((fail+1)); echo "FAIL: $f"; diff <(printf '%s\n' "$out") "$exp" | head -20; fi
done

# 2. exit status: larger files must parse without errors, the broken one must not
check_status() { # file expected-status [options...]
  local f="$1" want="$2"; shift 2
  "$BIN" "$@" "$f" >/dev/null 2>&1; local got=$?
  if [ "$got" = "$want" ]; then pass=$((pass+1)); else
    fail=$((fail+1)); echo "FAIL: $f $*: exit $got, expected $want"; fi
}
cd "$ROOT/tests"
check_status basic.lean 0
check_status features.lean 0
check_status features.lean 0 --cst --pos
check_status cases/16_error.lean 1
check_status basic.lean 1 --imports=none   # no Init notation -> `+` is unknown

# 3. structural assertions
check_contains() { # file needle [options...]
  local f="$1" needle="$2"; shift 2
  if "$BIN" --compact "$@" "$f" 2>/dev/null | grep -qF -- "$needle"; then pass=$((pass+1)); else
    fail=$((fail+1)); echo "FAIL: $f $*: missing $needle"; fi
}
check_contains basic.lean '(Command.notation ["‖" (Command.identPrec x) "‖"] (Term.app Int.natAbs [x]))'
check_contains basic.lean '(Demo.term‖_‖'                  # in-file notation is used by later commands
check_contains features.lean '(Scoped.term_:::_ 1'          # scoped notation inside its namespace
check_contains features.lean '(termPaint!_ (colorBlue))'     # declare_syntax_cat + syntax
check_contains cases/02_def.lean '(Command.declValSimple ":=" (term_+_ a "+" b)' --cst
check_contains cases/02_def.lean '(Command.declId @1:4-1:7 add)' --pos
check_contains cases/02_def.lean '(Term.explicitBinder (list a b) (list Nat))' --strict

echo "passed: $pass, failed: $fail"
[ "$fail" = 0 ]
