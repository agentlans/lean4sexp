# lean4sexp — Lean 4 source to S-expression syntax trees

`lean4sexp` parses Lean 4 `.lean` files with **Lean's own parser** and prints the syntax tree as
S-expressions. By default it prints a compact, AST-like view. With `--cst` it prints the full
concrete syntax tree.

To parse files of other Lean projects (Mathlib, projects that depend on Mathlib, or projects
with their own dependencies), see
[`LEAN_PROJECT_EXECUTION_GUIDE.md`](LEAN_PROJECT_EXECUTION_GUIDE.md).

## Contents

1. [Approach](#1-approach)
2. [Installation and build](#2-installation-and-build)
3. [Usage](#3-usage)
4. [Output format](#4-output-format)
5. [Output example](#5-output-example)
6. [Parsing files of other projects](#6-parsing-files-of-other-projects)
7. [Limitations](#7-limitations)
8. [Performance](#8-performance)
9. [Tests](#9-tests)
10. [Repository files](#10-repository-files)

## 1. Approach

* **The real grammar.** Code being parsed can extend Lean 4's grammar (`notation`, `infix`,
  `syntax`, `macro`, `declare_syntax_cat`, scoped notation, …). A separate grammar
  (tree-sitter, ANTLR, hand-written) can therefore only approximate it. `lean4sexp` is a small
  Lean program (`Main.lean`, about 880 lines) linked against the Lean compiler as a library. It
  calls the same functions as the Lean frontend: `Lean.Parser.parseHeader`, then
  `Lean.Parser.parseCommand` for each command.
* **No semantic elaboration.** Definitions, theorems, proofs, instances and so on are only
  parsed. They are never type checked or compiled.
* **A minimal parser environment.** Lean's parser tables (tokens, notation, syntax categories)
  live in an `Environment`. The `--imports` option and `--lake` choose what it contains:

  | Mode | Environment | Use it for |
  |---|---|---|
  | `--imports=init` (default) | `Init` only (about 60 ms, memory-mapped `.olean` files): all core notation such as `+`, `∧`, `[a, b]`, `s!"…"`, `∃`, and all built-in term, tactic and command syntax | files that use only core Lean |
  | `--imports=none` | only the parsers compiled into the binary | fastest; no `Init` notation |
  | `--imports=file` | the file's real imports, found on `LEAN_PATH` | files that import `Lean`, `Std`, Mathlib, …, run through `lake env` |
  | `--lake` | the file's environment exactly as its Lake project defines it | files of any Lake project (see section 6) |

* **In-file syntax extensions.** Commands that change how later commands are parsed are run
  through Lean's command elaborator:
  * `notation`, `infix`/`infixl`/`infixr`/`prefix`/`postfix`, `syntax`, `syntax … := …`,
    `declare_syntax_cat`, `macro`, `elab`, `binder_predicate`, `declare_simp_like_tactic`;
  * `namespace`, `section`, `end`, `open`, `set_option`;
  * `cmd in …` forms that wrap one of these;
  * Mathlib's `notation3` and `scoped[NS] …`, when Mathlib is imported;
  * other libraries' syntax commands given with `--ext-cmd=KIND`.

  As a result, user-defined notation parses as it does in Lean. `--no-ext` turns this off.
* **CST to AST.** `Lean.Syntax` is a concrete syntax tree: nodes with a kind, tokens ("atoms")
  and identifiers. The default view removes tokens that the node kind already implies (`def`,
  `:=`, brackets, …) and empty optional slots. It keeps everything that carries information:
  identifiers, literals, nesting, node kinds, optional keywords such as `only` and `←`, and
  source order.

## 2. Installation and build

**Requirements**

* A Lean 4 toolchain, installed through [elan](https://github.com/leanprover/elan). The
  repository pins `leanprover/lean4:v4.36.0` in `lean-toolchain`.
* Nothing else: no Lake packages, no Mathlib, no Python or C libraries.

**Build**

```bash
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh   # only if elan is not installed
git clone https://github.com/agentlans/lean4sexp.git
cd lean4sexp
lake build                                               # produces .lake/build/bin/lean4sexp
tests/run_tests.sh                                       # expected: passed: 28, failed: 0
```

The build takes a few seconds. The binary is about 240 MB because it is statically linked with
Lean.

**Other Lean versions.** Lean's parser API is internal and changes between releases, and a binary
can only read `.olean` files of the exact Lean version it was built with.
`scripts/lean4sexp-build TOOLCHAIN` builds the same source for another toolchain. This was
tested with v4.28.0, v4.30.0, v4.31.0-rc1, v4.36.0 and v4.37.0-rc2. Versions outside this range
may need source changes.

**Finding `Init` at run time.** The binary finds `Init`'s `.olean` files through the `lean`
executable on `PATH` (or through `LEAN_SYSROOT`). If that `lean` is a different version, for
example inside a project with another `lean-toolchain`, the default `init` mode asks elan for
the binary's own toolchain and prints a `note:`.

## 3. Usage

```
lean4sexp [options] FILE.lean...      ('-' reads stdin)
```

| Option | Effect |
|---|---|
| `--cst` | print the full concrete syntax tree (all tokens, empty slots) |
| `--pos` | add `@line:col-line:col` source ranges to every node |
| `--no-comments` | do not print `(comment …)` items |
| `--imports=MODE` | parser environment: `init` (default), `none` or `file` (see section 1) |
| `--lake[=DIR]` | use the file's Lake project environment, from `lake setup-file`. `DIR` is the workspace root; by default it is found from each file's location |
| `--build-deps` | with `--lake`: let Lake build missing or outdated imports (default: report an error instead) |
| `--setup=FILE` | use a module setup JSON file, as printed by `lake setup-file` |
| `--import-fallback` | if the imports cannot be loaded, warn and continue with the built-in parsers only (default: error, exit status 2) |
| `--print-env` | print the binary's Lean version, the Lean installation and search path it would use (with `--lake`: the project of each file), then exit |
| `--no-ext` | do not run in-file `notation`/`syntax`/`macro`/`namespace`/`open`/… commands |
| `--ext-cmd=KIND` | also run in-file commands of syntax kind `KIND` (full name; repeatable) |
| `--full-names` | print full node kinds (`Lean.Parser.Term.app` instead of `Term.app`) |
| `--strict` | print sequences as `(list …)` instead of `[…]` |
| `--compact` | print one line per top-level item |
| `--width=N` | pretty-printer line width (default 100) |
| `--time` | print timings to stderr |
| `--verbose` | print messages from in-file syntax commands, Lake's output, and the environment used |
| `-h`, `--help` | show the help text |

**Environment variables:** `LEAN_SYSROOT` and `LEAN_PATH` (`init`, `file` and `--setup`
modes); `LEAN4SEXP_LAKE`, the `lake` executable used by `--lake` (default `lake`).

**Exit status:** `0` = parsed without errors; `1` = parse errors (output is still printed);
`2` = usage, I/O or environment error, for example imports that cannot be loaded.

**Examples**

```bash
# a file that only uses core Lean
.lake/build/bin/lean4sexp MyFile.lean

# full concrete syntax tree with source ranges
.lake/build/bin/lean4sexp --cst --pos MyFile.lean > MyFile.sexp

# a file of a Lake project with the same toolchain (v4.36.0), via LEAN_PATH
cd ~/my-project && lake env ~/lean4sexp/.lake/build/bin/lean4sexp --imports=file Foo.lean

# a file of any Lake project, any supported toolchain (see section 6)
~/lean4sexp/scripts/lean4sexp-project ~/mathlib4/Mathlib/Order/Basic.lean
```

## 4. Output format

| Lean syntax | S-expression |
|---|---|
| syntax node | `(Kind child…)`. `Kind` is the node kind without the `Lean.Parser.` prefix: `Command.declaration`, `Term.app`, `Tactic.simp`, or `term_+_` for notation |
| null node (optional, many or sepBy group) | `[a b …]` (`(list a b …)` with `--strict`) |
| identifier | bare symbol such as `Nat.add`; quoted as `\|…\|` when needed |
| number or string literal | `42`, `"text"` (decoded) |
| character, scientific or name literal | `(char "'a'")`, `(scientific "1.5e3")`, ``(name "`Foo")`` |
| kept keyword token (AST mode) | `:only`, `:←`, `:mut` |
| token (CST mode) | `":="`, `"def"` |
| missing part (after a parse error) | `(missing)` |
| ambiguous parse | `(choice alt1 alt2)` |
| comment | `(comment @line:col "-- text")`, at top level, in source order |
| parse error | `(error @line:col "message")`, also printed to stderr |

Lines are 1-based. Columns are 0-based and count Unicode code points (Lean's `Position`).

## 5. Output example

Input (`ex.lean`):

```lean
import Init

/-- Doubles a number. -/
def double (n : Nat) : Nat := n + n  -- simple

theorem double_eq (n : Nat) : double n = 2 * n := by
  unfold double
  omega

def classify : Nat → String
  | 0 => "zero"
  | n + 1 => s!"succ of {n}"
```

Output of `lean4sexp ex.lean`:

```lisp
(module "ex.lean"
  (Module.header [(Module.import Init)])
  (Command.declaration
    (Command.declModifiers [(Command.docComment "Doubles a number.")])
    (Command.definition
      (Command.declId double)
      (Command.optDeclSig [(Term.explicitBinder [n] [Nat])] [(Term.typeSpec Nat)])
      (Command.declValSimple (term_+_ n n))))
  (comment @4:37 "-- simple")
  (Command.declaration
    (Command.theorem
      (Command.declId double_eq)
      (Command.declSig
        [(Term.explicitBinder [n] [Nat])]
        (Term.typeSpec (term_=_ (Term.app double [n]) (term_*_ 2 n))))
      (Command.declValSimple
        (Term.byTactic
          (Tactic.tacticSeq (Tactic.tacticSeq1Indented [(Tactic.unfold [double]) (Tactic.omega)]))))))
  (Command.declaration
    (Command.definition
      (Command.declId classify)
      (Command.optDeclSig [(Term.typeSpec (Term.arrow Nat String))])
      (Command.declValEqns
        (Term.matchAltsWhereDecls
          (Term.matchAlts
            [(Term.matchAlt [[0]] "zero")
             (Term.matchAlt [[(term_+_ n 1)]] (termS!_ (interpolatedStrKind "succ of " n "")))]))))))
```

Excerpt of `lean4sexp --cst --pos ex.lean` (every token, every empty slot, source ranges):

```lisp
  (Command.declaration @3:0-4:35
    (Command.declModifiers @3:0-3:24
      [(Command.docComment @3:0-3:24 "/--" (Command.commentBody @3:4-3:24 "Doubles a number." "-/"))]
      [] [] [] [] [] [])
    (Command.definition @4:0-4:35 "def"
      (Command.declId @4:4-4:10 double [])
      (Command.optDeclSig @4:11-4:26
        [(Term.explicitBinder @4:11-4:20 "(" [n] [":" Nat] [] ")")]
        [(Term.typeSpec @4:21-4:26 ":" Nat)])
      (Command.declValSimple @4:27-4:35 ":=" (term_+_ @4:30-4:35 n "+" n) (Termination.suffix [] []) [])
      []))
```

The real CST output puts each empty `[]` on its own line; they are joined here to save space.

## 6. Parsing files of other projects

To parse a file of another Lake project (Mathlib, a project that depends on Mathlib, or any
project with its own dependencies), use the wrapper script:

```bash
scripts/lean4sexp-project FILE.lean...
```

The wrapper finds the file's project, builds or reuses a binary for the project's toolchain, and
runs it with `--lake`. That mode takes the file's complete environment from `lake setup-file`.

Two conditions must hold, and lean4sexp checks both. If either fails, it stops with a diagnostic
instead of silently parsing in the wrong environment:

* the binary's Lean version must match the project's exactly (`.olean` files are
  version-specific);
* the project must be built (`lake build`; for Mathlib-based projects, `lake exe cache get`
  first).

[`LEAN_PROJECT_EXECUTION_GUIDE.md`](LEAN_PROJECT_EXECUTION_GUIDE.md) explains the setup,
toolchain selection, dependency handling and troubleshooting in detail.

## 7. Limitations

* **CST/AST compromise.** The output is Lean's `Syntax` tree, simplified. It is not a typed AST.
  Node kinds are Lean's parser kinds. Notation appears as its generated kind (`term_+_`,
  `Demo.term‖_‖`) and is **not** macro-expanded: `a + b` stays `term_+_`, not `HAdd.hAdd a b`.
  In AST mode:
  * fixed tokens are dropped. If a parser offers several tokens with different meanings at the
    same position, that choice is lost (`--cst` keeps it);
  * empty optional slots are dropped, so children are not at fixed positions. Use `--cst` if you
    need Lean's positional layout (`stx[i]`).
* **Imports.** In the default `init` mode, notation and syntax from imported modules other than
  `Init` (`Lean`, `Std`, Mathlib, …) are unknown. Such code either fails to parse or, worse,
  parses differently: `m!"…"` becomes an identifier followed by a string. The tool warns when a
  file imports anything besides `Init`. Use `--lake` or `--imports=file` (with built `.olean`
  files) for full fidelity. For `prelude` files, `init` mode imports nothing, as Lean does. If
  imports cannot be loaded, the tool reports an error (exit status 2) instead of continuing
  without them, unless `--import-fallback` is given.
* **Library syntax commands.** In-file syntax commands defined by libraries are run only for
  known kinds (`notation3` and `scoped[NS]` from Mathlib) and for kinds given with `--ext-cmd`.
* **Syntax built from the file's own declarations.** Declarations are not elaborated, so the
  following are not reproduced within the same file, and later code that uses them gets parse
  errors:
  * parsers or syntax defined through `def` (e.g. `meta def importsM := imports`,
    `@[term_parser] def …`), often used in antiquotations like `` `(importsM| …) ``;
  * notation whose right-hand side names a constant defined earlier in the same file, and
    `open` of a namespace that only the file's own declarations create.

  The same parsers and notation work when they come from an imported module (`--lake` or
  `--imports=file`).
* **Bootstrapping files.** Files in Lean's own core that redefine core notation before its
  supporting code exists (`Init/Notation.lean`, `Init/Tactics.lean`) cannot be reproduced
  outside Lean's staged build.
* **Not run:** `macro_rules` and `elab_rules` (they do not affect parsing), `#eval`,
  `initialize`, and other commands that could register parsers at run time.
* **Comments** are reported as top-level `(comment …)` items with positions, in source order. A
  comment inside a declaration appears after that declaration, not inside the tree. Doc
  comments (`/-- -/`, `/-! -/`) are proper syntax nodes in the tree.
* **Error recovery** is Lean's: the broken part becomes `(missing)` and parsing resumes at the
  next command keyword.
* **Lean version.** A binary works only with the Lean version it was built with (v4.36.0 for the
  default build). Tree shapes can differ slightly between Lean versions, so compare outputs only
  from the same toolchain.

## 8. Performance

Measured with `--time` and `/usr/bin/time` on Linux (24 cores, Lean 4.36.0), one process per
file:

| Input | Mode | Wall time | Max RSS |
|---|---|---|---|
| `tests/basic.lean` (57 lines) | default (`init`) | 0.24 s (import 63 ms, parse and in-file extensions 46 ms) | 465 MB |
| `tests/basic.lean` | `--no-ext` | 0.16 s | 457 MB |
| `tests/basic.lean` | `--imports=none` | 0.03 s | 92 MB |
| `Std/Data/DTreeMap/Internal/Lemmas.lean` (10,909 lines, 2,037 commands) | `--imports=file` | 0.43 s (parse 259 ms) | 216 MB |
| `Std/Data/Internal/List/Associative.lean` (10,382 lines, 1,331 commands) | `--imports=file` | 0.38 s (parse 237 ms) | 183 MB |
| `tests/uses_lean.lean` (`import Lean`) | `--imports=file` | 0.56 s (import 290 ms) | 1.57 GB |

* Most of the RSS is memory-mapped `.olean` files, shared with the page cache, not allocated
  heap.
* Parsing runs at about 40,000 lines per second on large files. Startup is dominated by
  importing `Init` (about 60 ms) and locating the Lean installation.
* Whole toolchain corpus (`tests/corpus.sh`, 2,591 files, 16 parallel processes,
  `--imports=file`): about 50 s wall time.
* Running in-file syntax extensions costs a few milliseconds per `notation` or `macro`.
* For `--lake` timings (Mathlib), see section 14 of the
  [execution guide](LEAN_PROJECT_EXECUTION_GUIDE.md#14-troubleshooting-and-performance).

## 9. Tests

**`tests/run_tests.sh`** runs 28 checks; all pass.

* **Golden outputs** (`tests/cases/NN_*.lean` compared with `.expected`, in `--compact` mode).
  Each expected output was reviewed by hand:

  | Case | Expected behaviour |
  |---|---|
  | 01 imports and namespaces | `(Module.header [(Module.import Init)])`, `(Command.namespace A.B)`, `(Command.end [A.B])` |
  | 02 definition | binders `(Term.explicitBinder [a b] [Nat])`, body `(term_+_ a b)` |
  | 03 theorem and `by` | `Term.byTactic` → `Tactic.tacticSeq1Indented`, combinator `Tactic.tactic_<;>_` |
  | 04 inductive | one `Command.ctor` per constructor, constructor binders kept |
  | 05 application and lambda | `(Term.app List.map [(Term.paren (Term.fun …)) (term[_] [1 2 3])])` |
  | 06 equation compiler | `Command.declValEqns` with `Term.matchAlt` patterns |
  | 07 `match` term | `Term.match` with `Term.matchDiscr` and alternatives |
  | 08 binders | explicit, implicit, instance and strict-implicit binder kinds |
  | 09 user `infixl` | a later `1 ⊕⊕ 2 ⊕⊕ 3` parses as `(term_⊕⊕_ (term_⊕⊕_ 1 2) 3)` (left-associative) |
  | 10 precedence | `1 + 2 * 3 - 4` → `(term_-_ (term_+_ 1 (term_*_ 2 3)) 4)` |
  | 11 comments | line, nested block and trailing comments in source order; doc comment in the tree |
  | 12 structure | fields, default values, structure instance `{ x := 1 }` |
  | 13 tactics | `rw [← h]` keeps `:←`; `simp only … at *` keeps `:only` and `Tactic.locationWildcard` |
  | 14 `do` | `Term.doLetArrow`, interpolated string `(interpolatedStrKind "x = " x "")` |
  | 15 `syntax` and `macro_rules` | the new term `myterm` parses in a later `def` |
  | 16 parse error | `(error @1:18 …)`, `(missing)`, recovery at the next `def`, exit status 1 |

* **Exit status.** `basic.lean` and `features.lean` parse without errors in AST, CST and `--pos`
  modes. `features.lean` covers universes, variables, classes, `extends`, attributes,
  `open … in`, `set_option … in`, `termination_by`, `mutual`, anonymous constructors,
  `let`/`have`/`where`, `calc`, `∀`/`∃`, `induction … with`, `<;>`/`first`, `#check`,
  `declare_syntax_cat`, `macro`, scoped `infixr`, literals of every kind, and `·` sections.
  `basic.lean` fails with `--imports=none`, as expected.
* **Structural assertions.** In-file and scoped notation are used by later commands, custom
  syntax categories work, and `--cst`, `--pos` and `--strict` produce the documented forms.

**`tests/corpus.sh`** parses a whole source tree. On the Lean v4.36.0 toolchain sources (`Init`,
`Std`, `Lean`, `Lake`), **2,585 of 2,591 files parse without errors**. The 6 failures are the
bootstrapping and parser-by-`def` cases described in section 7: `Init/Tactics.lean`,
`Init/Notation.lean`, `Lean/Parser/Term/Basic.lean`, `Lean/Elab/Deriving/Util.lean`,
`Lean/Server/Rpc/Deriving.lean` and `Lean/Elab/DocString/Builtin/Scopes.lean`. "Without errors"
means the parser reported no errors. The trees were spot-checked, not compared against Lean.

**`tests/projects/run_project_tests.sh`** checks parsing in other projects' environments (52
checks, including all of Mathlib's environment handling). Its results, and a run over all
8,769 Mathlib files, are in section 16 of the
[execution guide](LEAN_PROJECT_EXECUTION_GUIDE.md#16-verification-results).

## 10. Repository files

| File | Purpose |
|---|---|
| `Main.lean` | The whole implementation: driver, environment setup, CST/AST to S-expression conversion, comment extraction, pretty printer, command-line interface |
| `lakefile.toml`, `lean-toolchain` | Build configuration (one executable, no dependencies) |
| `scripts/lean4sexp-build` | Builds the binary for any Lean toolchain (one binary per toolchain) |
| `scripts/lean4sexp-project` | Runs the matching binary on files of a Lake project, in that project's environment |
| `tests/run_tests.sh` | Regression tests (golden outputs and structural assertions) |
| `tests/cases/*.lean`, `*.expected` | 16 small snippets with expected output |
| `tests/basic.lean`, `tests/features.lean`, `tests/uses_lean.lean` | Larger representative files |
| `tests/corpus.sh` | Parses a whole source tree (default: the Lean toolchain sources) and reports errors |
| `tests/projects/` | Test Lake projects (path, git and transitive dependencies; a Mathlib user) and `run_project_tests.sh` |
| `LEAN_PROJECT_EXECUTION_GUIDE.md` | How to run lean4sexp on Mathlib and other projects: toolchains, Lake, dependencies, diagnostics |
