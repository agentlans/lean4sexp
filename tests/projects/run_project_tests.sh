#!/usr/bin/env bash
# Cross-project tests: runs lean4sexp against Lake projects with different
# dependency graphs, toolchains and configurations.
#
#   tests/projects/run_project_tests.sh
#
# Always run (needs network once, to clone batteries from GitHub):
#   LibA  <- LibB (+ batteries, git) <- AppC     path + git deps, transitive
#   AppD  (same deps, deliberately unbuilt)      missing-artifact diagnostics
# Optional, enabled by environment variables:
#   MATHLIB_SEED=DIR   an existing project whose lake-manifest pins the same
#                      Mathlib as MathlibUser (v4.36.0). Its .lake/packages is
#                      hard-linked into MathlibUser (no download). Without it,
#                      MathlibUser is tested only if already set up; set it up
#                      with `cd tests/projects/MathlibUser && lake exe cache get
#                      && lake build`.
#   MATHLIB_REPO=DIR   a built mathlib4 checkout (any toolchain): files of
#                      Mathlib itself, toolchain selection/mismatch checks.
set -u
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/../.." && pwd)"
WRAP="$ROOT/scripts/lean4sexp-project"
BIN="$ROOT/.lake/build/bin/lean4sexp"
[ -x "$BIN" ] || { echo "build first: lake build"; exit 2; }
OUT="$(mktemp -d)"; trap 'rm -rf "$OUT"' EXIT
pass=0; fail=0; skip=0

ok()   { pass=$((pass+1)); echo "  ok   $*"; }
bad()  { fail=$((fail+1)); echo "  FAIL $*"; }
# expect STATUS NAME -- command...   (stdout -> $OUT/out, stderr -> $OUT/err)
expect() {
  local want="$1" name="$2"; shift 3
  "$@" > "$OUT/out" 2> "$OUT/err"; local got=$?
  if [ "$got" = "$want" ]; then ok "$name (exit $got)"; else
    bad "$name: exit $got, expected $want"; sed 's/^/       /' "$OUT/err" | head -8; fi
}
has()    { if grep -qF -- "$2" "$OUT/$1"; then ok "  $1 contains: $2"; else bad "  $1 lacks: $2"; fi; }
hasnot() { if grep -qF -- "$2" "$OUT/$1"; then bad "  $1 contains: $2"; else ok "  $1 lacks: $2"; fi; }

echo "== building test projects"
(cd "$HERE/AppC" && lake build >/dev/null 2>&1) && ok "AppC builds (LibA, LibB, batteries)" ||
  { bad "AppC does not build (cd tests/projects/AppC && lake build)"; }

echo "== C: project with non-Mathlib direct and transitive dependencies (AppC)"
cd "$HERE/AppC"
expect 0 "wrapper, AppC/Main.lean + AppC/Extra.lean" -- "$WRAP" --compact --no-comments AppC/Main.lean AppC/Extra.lean
has out "(LibA.term⟪_⟫ x)"                      # scoped notation of LibA (transitive)
has out "(term_⊞_"                              # infix of LibA (transitive)
has out "(term‖_‖₂ x)"                          # notation of LibB (direct)
has out "(termPaint!_ (colorRed))"              # syntax category of LibA
has out "(LibA.tripleBang 2)"                   # @[term_parser] def of LibA (interpreter)
has out "(Batteries.Tactic.command#printOpaques_ AppC.f)"  # batteries command (git, transitive)
has out "(term_⊠_ 2 3)"                         # notation of the same package (AppC.Main)
"$BIN" --lake --compact --no-comments AppC/Main.lean AppC/Extra.lean > "$OUT/built" 2>/dev/null
expect 0 "--from-source (imports read from source, not from .olean files)" -- "$BIN" --lake --from-source --compact --no-comments AppC/Main.lean AppC/Extra.lean
if cmp -s "$OUT/out" "$OUT/built"; then ok "  same output as with the built imports"; else bad "  output differs from the built imports"; fi
expect 0 "--print-env shows the project" -- "$BIN" --print-env --lake AppC/Main.lean
has out "Lake workspace $HERE/AppC"
has out "matches this binary"
expect 0 "--env mode (lake env + LEAN_PATH)" -- "$WRAP" --env --compact AppC/Main.lean
has out "(LibA.tripleBang 2)"
expect 1 "same file with --imports=init has parse errors" -- "$BIN" --compact AppC/Main.lean
has err "are not loaded (--imports=init)"

echo "== LibB: package options (doc.verso) reach the parser only via --lake"
cd "$HERE"
expect 0 "LibB/Basic.lean in AppC's workspace, --lake" -- "$BIN" --lake=AppC --cst --compact LibB/LibB/Basic.lean
has out "Command.versoCommentBody"
(cd AppC && lake env "$BIN" --imports=file --cst --compact ../LibB/LibB/Basic.lean) > "$OUT/out" 2>&1
hasnot out "Command.versoCommentBody"

echo "== wrong / missing environments are reported, never silently replaced"
expect 2 "wrapper rejects a file of another workspace" -- "$WRAP" --project AppC LibA/LibA/Notation.lean
has err "belongs to the Lake workspace"
expect 2 "--imports=file without the project's LEAN_PATH" -- "$BIN" --imports=file AppC/AppC/Main.lean
has err "unknown module prefix 'LibB'"
has err "hint:"
expect 1 "--import-fallback restores the old behaviour" -- "$BIN" --imports=file --import-fallback AppC/AppC/Main.lean
has err "--import-fallback: continuing"
# isolation: --lake ignores LEAN_PATH of an unrelated environment
FOREIGN_PATH="$(cd "$HERE/AppC" && lake env printenv LEAN_PATH)"
cat > "$OUT/needsLibB.lean" <<'EOF'
import LibB
def x := ‖1‖₂
EOF
expect 2 "file outside AppC parsed with --lake=LibA, AppC's LEAN_PATH set" -- \
  env LEAN_PATH="$FOREIGN_PATH" "$BIN" --lake="$HERE/LibA" "$OUT/needsLibB.lean"
expect 0 "same file with --lake=AppC (external file, imports resolved by AppC)" -- \
  "$BIN" --lake="$HERE/AppC" --compact "$OUT/needsLibB.lean"
has out "(term‖_‖₂ 1)"

echo "== missing build artifacts (AppD, never built)"
cd "$HERE/AppD"
rm -rf .lake/packages/batteries/.lake         # undo a previous --build-deps run
expect 0 "--lake (no build): imports read from source" -- "$BIN" --lake --compact AppD.lean
has out "(term‖_‖₂ 1)"
has err "reading them from source"
if [ -d .lake/packages/batteries/.lake/build ]; then bad "  batteries was built"; else ok "  nothing was built"; fi
expect 2 "--lake --no-source: diagnostic" -- "$BIN" --lake --no-source AppD.lean
has err "lake setup-file\` failed"
has err "--build-deps"
expect 0 "--lake --build-deps builds the missing imports" -- "$BIN" --lake --build-deps --compact AppD.lean
has out "(term‖_‖₂ 1)"

echo "== B: independent project depending on Mathlib (MathlibUser)"
cd "$HERE/MathlibUser"
if [ ! -d .lake/packages/mathlib ] && [ -n "${MATHLIB_SEED:-}" ]; then
  mkdir -p .lake && cp -al "$MATHLIB_SEED/.lake/packages" .lake/ && echo "  seeded packages from $MATHLIB_SEED"
fi
if [ -d .lake/packages/mathlib/.lake/build ] && lake build >/dev/null 2>&1; then
  expect 0 "wrapper, MathlibUser/*.lean" -- "$WRAP" --compact --no-comments MathlibUser/Basic.lean MathlibUser/Modular.lean MathlibUser/Uses.lean
  has out "(BigOperators.bigsum"                  # ∑ x ∈ s, f
  has out "(term‖_‖ x)"                           # norm
  has out "(|Topology.term𝓝[_]_| s x)"           # scoped[Topology] notation, `open Topology`
  has out "(Mathlib.Notation3.notation3"          # notation3 command ...
  has out "(|term∑'_≤ₘ_,_|"                       # ... and its use, same file and other module
  has out "(Module.moduleTk)"                     # module-system file
  expect 0 "--print-env: Mathlib resolved by Lake" -- "$BIN" --print-env --lake MathlibUser/Modular.lean
  has out "module system: true"
else
  skip=$((skip+1)); echo "  SKIP MathlibUser is not set up (see header of this script)"
fi

echo "== A: Mathlib itself (MATHLIB_REPO)"
if [ -n "${MATHLIB_REPO:-}" ]; then
  cd "$MATHLIB_REPO"
  tc="$(cat lean-toolchain)"
  expect 0 "wrapper selects $tc, Mathlib/Order/Filter/Defs.lean" -- "$WRAP" --compact Mathlib/Order/Filter/Defs.lean
  has out "(Mathlib.Notation3.notation3"
  has out "Filter.term∀ᶠ_In_,_"
  if [ "$tc" != "$(cat "$ROOT/lean-toolchain")" ]; then
    expect 2 "repo binary ($(cat "$ROOT/lean-toolchain")) refuses $tc" -- "$BIN" --lake Mathlib/Order/Filter/Defs.lean
    has err "toolchain mismatch"
    expect 2 "repo binary under lake env refuses $tc" -- lake env "$BIN" --imports=file Mathlib/Order/Filter/Defs.lean
    has err "is not the one this binary was built with"
    expect 2 "--lake inside another toolchain's lake env is refused" -- \
      sh -c 'cd "$1" && lake env "$2" --lake="$3" "$3/Mathlib/Order/Filter/Defs.lean"' _ "$HERE/AppC" "$BIN" "$MATHLIB_REPO"
    has err "inside the environment of another Lean"
  fi
else
  skip=$((skip+1)); echo "  SKIP set MATHLIB_REPO=/path/to/mathlib4"
fi

echo "passed: $pass, failed: $fail, skipped groups: $skip"
[ "$fail" = 0 ]
