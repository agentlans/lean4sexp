
# Running lean4sexp on Lean projects: toolchains, Lake, dependencies and parser environments

This guide explains how to run the `lean4sexp` parser (see [`README.md`](README.md)) on `.lean`
files that belong to other Lean projects:

* Mathlib itself;
* projects that depend on Mathlib;
* projects that depend on other Lean libraries, directly or transitively.

It covers what Lean's parser needs from a project, how Lake provides it, the commands to use,
and how to diagnose failures. It is written for developers who know how to build a Lean project
with Lake. Section 16 lists what was tested and what was not.

**Where to run commands.** Commands are labelled in a trailing comment:

* `# [project]`: run in the **target project's root directory** (or the command takes that
  directory as an argument). Lake and elan decide what to do from the current directory.
* `# [any]`: can be run from **any directory**; file paths can be absolute or relative.

Paths such as `~/mathlib4` and `~/myproj` are examples; replace them with your own.

## Contents

1. [Quick start](#1-quick-start)
2. [What the parser needs from a project](#2-what-the-parser-needs-from-a-project)
3. [Prerequisites and building the executable](#3-prerequisites-and-building-the-executable)
4. [Selecting the target project's Lean toolchain](#4-selecting-the-target-projects-lean-toolchain)
5. [Preparing (building) the target project](#5-preparing-building-the-target-project)
6. [Scenario A: Mathlib files](#6-scenario-a-mathlib-files)
7. [Scenario B: projects that depend on Mathlib](#7-scenario-b-projects-that-depend-on-mathlib)
8. [Scenario C: projects with other dependencies](#8-scenario-c-projects-with-other-dependencies)
9. [How Lake manages workspaces and dependencies](#9-how-lake-manages-workspaces-and-dependencies)
10. [Module search paths and environment variables](#10-module-search-paths-and-environment-variables)
11. [How compiled modules are located](#11-how-compiled-modules-are-located)
12. [How the parser obtains its environment](#12-how-the-parser-obtains-its-environment)
13. [Projects with different configurations](#13-projects-with-different-configurations)
14. [Troubleshooting and performance](#14-troubleshooting-and-performance)
15. [Known limitations](#15-known-limitations)
16. [Verification results](#16-verification-results)

---

## 1. Quick start

1. Build the parser once, for its own toolchain (Lean v4.36.0):

   ```bash
   cd /path/to/lean4sexp && lake build                        # [any]
   ```

2. Optional: build the target project, or download its compiled `.olean` files (details in
   section 5). **This is not required.** Imports that are not built are read from source at
   the syntax level, so nothing is compiled. A build makes parsing faster and exact:

   ```bash
   cd ~/mathlib4 && lake exe cache get                          # [project] Mathlib or Mathlib-based
   cd ~/myproj && lake build                                    # [project] any other project
   ```

3. Run the wrapper on one or more files of that project:

   ```bash
   /path/to/lean4sexp/scripts/lean4sexp-project ~/mathlib4/Mathlib/Order/Basic.lean   # [any]
   /path/to/lean4sexp/scripts/lean4sexp-project ~/myproj/Myproj/Foo.lean ~/myproj/Myproj/Bar.lean
   ```

The wrapper finds each file's project, builds or reuses a lean4sexp binary for that project's
toolchain, and parses the files in the project's own environment. The S-expressions go to
stdout. On first use for a new toolchain, the build output of the binary appears on stderr.

---

## 2. What the parser needs from a project

Lean's grammar is not fixed. Every `notation`, `infix`, `syntax`, `macro`, `declare_syntax_cat`,
`@[term_parser] def …`, scoped notation, Mathlib `notation3` and so on adds parsers or tokens.
These parsers live in the **environment** (`Lean.Environment`). A file's environment is built from
the compiled `.olean` files of **all** of its transitive imports. For example:

```lean
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
def s (n : ℕ) := ∑ i ∈ Finset.range n, i
```

* With only `Init` loaded (`--imports=init`, the default), `ℕ` and `∑ x ∈ s, f` are unknown. The
  file either fails to parse or parses **differently** from Lean.
* With the file's real imports loaded, it parses as Lean does: `(BigOperators.bigsum …)`.

To parse a file faithfully, lean4sexp therefore needs what the Lean compiler needs before it
elaborates the file's first command:

| Requirement | Needed? | Provided by |
|---|---|---|
| A lean4sexp binary built with **exactly** the project's Lean version | Essential, unless nothing is imported | `scripts/lean4sexp-build` (section 3) |
| `Init`/`Std`/`Lean` `.olean` files of that Lean version | Essential | The toolchain (`$(lean --print-prefix)/lib/lean`) |
| `.olean` files of every transitively imported module of the project and its dependencies | **Optional.** Without them, the modules are read from source at the syntax level (section 12.1) | A Lake build (`lake build`, `lake exe cache get`) |
| The location of each of those `.olean` files | Essential | Lake: `lake setup-file` (exact) or `LEAN_PATH` from `lake env` |
| Whether the file uses the module system (`module` header), and the import level | Essential for `module` files (e.g. Mathlib) | The file header and `lake setup-file` |
| Package Lean options (`leanOptions`) | Conditional: only options the parser reads matter (e.g. `doc.verso`) | `lake setup-file` |
| Plugins and dynlibs (`plugins`, `precompileModules`, `moreLinkArgs`) | Conditional: only if the project declares them | `lake setup-file` |
| Running the `initialize` code of imported modules | Essential for parsers registered by `@[…_parser] def`, for `register_option`, … | lean4sexp (`enableInitializersExecution`; the interpreter is linked in) |
| Running in-file `notation`/`syntax`/`macro`/`open`/`namespace`/… commands | Essential for in-file notation | lean4sexp (section 12) |
| Elaborating definitions, proofs and instances | **Not needed** | Not done |
| Source files of dependencies (`LEAN_SRC_PATH`) | Needed for imports that are not built | `lake env` (Lake clones the dependencies) |
| `.ilean` files | **Not needed** | — |
| A C compiler, `.c`/`.o` files, the project's executables | **Not needed** | — |

Parsing a file's **source text** is cheap. Its **environment** is not: it is the compiled state of
everything the file imports. Section 12 explains how lean4sexp builds it.

---

## 3. Prerequisites and building the executable

### 3.1 Prerequisites

* **elan** (`curl https://elan.lean-lang.org/elan-init.sh -sSf | sh`). elan installs `lean` and
  `lake` as *proxies*: each call runs the toolchain named in the nearest `lean-toolchain` file
  above the current directory, and downloads that toolchain if needed.
* **git**, because Lake clones git dependencies.
* **Disk space** for the target projects' build artifacts (Mathlib: about 5–7 GB per toolchain).

### 3.2 Building for the parser's own toolchain

The repository's `lean-toolchain` is `leanprover/lean4:v4.36.0`.

```bash
cd /path/to/lean4sexp          # [any]
lake build                        # produces .lake/build/bin/lean4sexp
tests/run_tests.sh                # expected: passed: 28, failed: 0
```

### 3.3 Building for another toolchain

The same `Main.lean` is compiled against the other Lean version; no source edits are needed for
the tested versions.

```bash
scripts/lean4sexp-build leanprover/lean4:v4.37.0-rc2      # [any] prints the binary's path
scripts/lean4sexp-build ~/mathlib4/lean-toolchain          # [any] reads the toolchain from a project
```

* The toolchain argument can be a full name (`leanprover/lean4:v4.37.0-rc2`), a short form
  (`v4.37.0-rc2` or `4.37.0-rc2`), the path of a `lean-toolchain` file, or a directory (the
  nearest `lean-toolchain` at or above it is used).
* Binaries for toolchains other than the repository's own are built from a copy of the sources in
  `${LEAN4SEXP_CACHE:-${XDG_CACHE_HOME:-~/.cache}/lean4sexp}/<toolchain>/`.
* Lake rebuilds only when `Main.lean`, `lakefile.toml` or the toolchain changes.
* Build output goes to stderr and stdout contains only the binary's path, so
  `BIN=$(scripts/lean4sexp-build …)` works.
* **Warning:** do not rebuild a binary while it is in use, for example during a corpus run with
  that binary. Running processes then fail with exit status 127.

**Supported toolchains** (tested by building): v4.28.0, v4.30.0, v4.31.0-rc1, v4.36.0 and
v4.37.0-rc2. `Main.lean` uses Lean's *internal* parser and import API (`Lean.Parser`,
`importModules`, `ModuleSetup`), which changes between releases. Other versions may need source
changes; `lean4sexp-build` then fails with Lean's compile errors. `--lake` needs
`lake setup-file` with JSON `ModuleSetup` output, which all the versions above provide.

The binary is about 240 MB, statically linked with Lean, and built with
`supportInterpreter = true`. The interpreter is required: it runs imported parsers defined by
`def` and in-file `macro`/`syntax` commands.

### 3.4 The wrapper script

`scripts/lean4sexp-project [wrapper options] [lean4sexp options] FILE...`

| Wrapper option | Effect |
|---|---|
| `--project DIR` | Lake workspace root. Default: found from the first `FILE` (or the current directory if no file is given) |
| `--toolchain TC` | Use toolchain `TC` instead of `DIR/lean-toolchain` |
| `--env` | Run `lake env lean4sexp --imports=file` (one Lake call for all files; faster, but without package options and plugins) instead of the default `lean4sexp --lake=DIR` (one `lake setup-file` call per file; exact) |
| `--which` | Print the binary that would be used, and exit |

All other options, and everything after `--`, are passed to lean4sexp. All files in one call
must belong to the same workspace; the wrapper refuses files of another workspace. A file outside
any workspace is accepted only with an explicit `--project`.

---

## 4. Selecting the target project's Lean toolchain

**Rule: the binary must be built with exactly the Lean version that built the project's `.olean`
files.** `.olean` files are memory images whose header contains the Lean githash. A mismatch is
rejected (`failed to read file '…/Init.olean', incompatible header`), so "close enough" versions
do not work.

How to identify the toolchain:

| Where | What it tells you |
|---|---|
| `PROJECT/lean-toolchain` | The configured toolchain, e.g. `leanprover/lean4:v4.36.0`; elan reads this file |
| `lean --version`, `lean --githash` (`# [project]`) | The Lean that elan actually resolves in the project |
| `lean --print-prefix` (`# [project]`) | Its installation directory (the "sysroot") |
| `lean4sexp --print-env` (`# [any]`) | The Lean version and githash the binary was built with |
| `.lake/packages/*/lean-toolchain` | Toolchains that dependencies *declare*. They are **ignored**: dependencies are built with the root project's toolchain |

What lean4sexp checks, by mode:

* **`--lake`.** For each workspace, lean4sexp asks elan which `lean` the workspace uses
  (`elan which lean`, run in the workspace root, with `ELAN_TOOLCHAIN`, `LEAN_SYSROOT`, `LAKE`
  and similar variables removed). It runs that `lean --githash` and compares the result with its
  own githash. On a mismatch it stops with `toolchain mismatch for the Lake project …` before
  calling Lake. Otherwise it uses that toolchain's `lake` for `lake setup-file`. Without elan,
  `lean` and `lake` come from `PATH`. Inside `lake env` of a *different* toolchain, it refuses to
  continue (see section 14.1).
* **`--imports=file` and `--setup`.** lean4sexp checks the githash of the Lean installation it
  reads `Init` from (`LEAN_SYSROOT`, as set by `lake env`; otherwise `lean` on `PATH`). On a
  mismatch it stops.
* **`--imports=init` (default).** lean4sexp needs only its own `Init`. If the `lean` found in the
  current directory is another version, it asks elan for its own toolchain
  (`lean +<toolchain> --print-prefix`), prints a `note:`, and continues. Without elan it stops
  with an error.

The wrapper reads `PROJECT/lean-toolchain`, calls `lean4sexp-build` for it, and runs the
matching binary. `--toolchain TC` overrides the file.

---

## 5. Preparing (building) the target project

lean4sexp **never builds the target** unless you pass `--build-deps`, and a build is **not
required**. If the imports of a file are not built (or are out of date), lean4sexp reads them
from source at the syntax level (section 12.1). The project only has to be loadable by Lake:
`lake env` must work, so git dependencies are cloned, but nothing is compiled.

Building is still worthwhile when you parse many files, or need the details that only compiled
modules provide (package options, plugins, `initialize`-registered syntax, `elab`-defined
commands such as `notation3`). Build with Lake, in the project:

```bash
# Mathlib, or a project that depends on Mathlib: download prebuilt .olean files
cd ~/mathlib4                 # [project] or the root of a Mathlib-based project
lake exe cache get            # Mathlib and its dependencies (batteries, aesop, Qq, ...) for the pinned revision
lake build                    # for a dependent project: builds the project's own modules

# Any other project
cd ~/myproj                   # [project]
lake build                    # fetches git dependencies (lake-manifest.json) and builds everything
lake build Myproj.Foo         # alternative: builds one module and its imports only
```

Things to know:

* **Partial builds are fine.** A module whose `.olean` is up to date (newer than its source, and
  the same holds for all of its imports) is loaded from the `.olean` file; the others are read
  from source. For example, after `lake exe cache get`, Mathlib is loaded compiled and the
  project's own unbuilt modules are read from source. The file being parsed never needs to be
  built, or even compile.
* **`--no-source`** restores the strict behaviour: fail with a diagnostic if the imports are not
  built. **`--from-source`** reads every import outside the Lean toolchain from source, even if
  it is built.
* **`--lake --build-deps`** asks Lake to build exactly the imports of each parsed file (the same
  request an editor makes when it opens a file). This can take a long time if nothing is built
  yet, for example Mathlib without `cache get`.
* **Lake may fetch dependencies.** If a workspace lacks the `.lake/packages/X` checkout of a
  dependency (or has no manifest), loading the workspace clones it, even with `--no-build`. This
  is how Lake loads every workspace; it is not specific to lean4sexp.

---

## 6. Scenario A: Mathlib files

Mathlib (`~/mathlib4`, a checkout of `leanprover-community/mathlib4`) is a Lake workspace. Its
dependencies (batteries, aesop, Qq, ProofWidgets, plausible, importGraph, LeanSearchClient, Cli)
are in `~/mathlib4/.lake/packages/`.

1. Download the build artifacts, once per Mathlib revision:

   ```bash
   cd ~/mathlib4 && lake exe cache get                          # [project]
   ```

2. Parse files with the wrapper (the toolchain comes from `~/mathlib4/lean-toolchain`):

   ```bash
   scripts/lean4sexp-project ~/mathlib4/Mathlib/Order/Filter/Defs.lean     # [any]
   ```

   Equivalent explicit form:

   ```bash
   BIN=$(scripts/lean4sexp-build ~/mathlib4/lean-toolchain)                # [any]
   $BIN --lake=$HOME/mathlib4 ~/mathlib4/Mathlib/Order/Filter/Defs.lean
   ```

3. Optional: check what will be used for a file.

   ```bash
   $BIN --print-env --lake ~/mathlib4/Mathlib/Order/Basic.lean            # [any]
   ```

   Expected output (tested with v4.37.0-rc2; paths shortened):

   ```
   lean4sexp built with: Lean 4.37.0-rc2 (toolchain leanprover/lean4:v4.37.0-rc2, githash 97c12b4b…)
   …
   ~/mathlib4/Mathlib/Order/Basic.lean: Lake workspace ~/mathlib4
     toolchain leanprover/lean4:v4.37.0-rc2, sysroot ~/.elan/toolchains/leanprover--lean4---v4.37.0-rc2: matches this binary
     module Mathlib.Order.Basic, module system: true, 186 transitive imports resolved by Lake, 0 dynlibs, 0 plugins
     options: {"autoImplicit":false,"maxSynthPendingDepth":3,"pp.unicode.fun":true,…}
   ```

**Mathlib as a dependency.** In another project, Mathlib lives in
`PROJECT/.lake/packages/mathlib/`. A file there belongs to the workspace `PROJECT`, because a
package checked out in `.lake/packages` has no workspace of its own. lean4sexp and the wrapper
apply this rule automatically:

```bash
scripts/lean4sexp-project ~/myproj/.lake/packages/mathlib/Mathlib/Order/Basic.lean   # [any]
# uses workspace ~/myproj and toolchain ~/myproj/lean-toolchain
```

**Mathlib's syntax commands.** `notation3` and `scoped[NS] …` used **inside** the parsed file are
recognised by name (section 12), so later commands in the same file parse correctly.

**All of Mathlib.** Run one process per file, in parallel (section 14.3 explains why):

```bash
LEAN4SEXP_BIN=$(scripts/lean4sexp-build ~/mathlib4/lean-toolchain) \
  tests/corpus.sh ~/mathlib4/Mathlib 16 -- --lake=$HOME/mathlib4                  # [any]
```

Set `CORPUS_LOG=FILE` to keep the first error lines of every file that does not parse cleanly.

---

## 7. Scenario B: projects that depend on Mathlib

A typical project (`lake new myproj math` creates one):

```toml
# ~/myproj/lakefile.toml
name = "myproj"

[[require]]
name = "mathlib"
scope = "leanprover-community"
rev = "v4.36.0"             # Mathlib revision; must match lean-toolchain

[[lean_lib]]
name = "Myproj"
```

```bash
cd ~/myproj && lake exe cache get && lake build                  # [project]
scripts/lean4sexp-project ~/myproj/Myproj/Basic.lean             # [any] exact (lake setup-file)
scripts/lean4sexp-project --env ~/myproj/Myproj/*.lean           # [any] faster, LEAN_PATH-based
```

Important points:

* **The toolchain comes from `myproj/lean-toolchain`**: not from Mathlib's file, and not from
  the toolchain lean4sexp was built with. Mathlib pins its toolchain, so a project's
  `lean-toolchain` must equal Mathlib's for the project to build at all.
* **Each Mathlib revision is a separate environment.** Two projects that depend on different
  Mathlib revisions have different `.olean` files. lean4sexp takes the module setup from the
  workspace that each file belongs to.
* **Options come from the file's own package** (`myproj`'s `leanOptions`), not from Mathlib's.
  `lake setup-file` reports exactly these.
* **Module-system files and plain files both work.** lean4sexp imports at the same level as Lean
  (`exported` for `module` files, `private` otherwise). A non-`public` `import` in a `module`
  file still makes its notation available in that file.

---

## 8. Scenario C: projects with other dependencies

Nothing in lean4sexp is Mathlib-specific except the names of two Mathlib commands (section 12).
All dependency information comes from Lake. The repository contains a test configuration of this
kind in `tests/projects/`:

| Project | Configuration | Defines or tests |
|---|---|---|
| `LibA` | `lakefile.toml`; no dependencies | infix `⊞`, syntax category `color`, scoped notation `⟪x⟫`, a `@[term_parser] def`, a `register_option` (runs at initialization) |
| `LibB` | `lakefile.toml`; requires LibA (`path = "../LibA"`) and batteries (git, rev `v4.36.0`); `leanOptions` `doc.verso = true` | notation `‖x‖₂` |
| `AppC` | `lakefile.lean` (Lean DSL); requires only LibB, so LibA and batteries are transitive | uses syntax from all of the above |
| `AppD` | `lakefile.toml`; requires LibB; deliberately left unbuilt | diagnostics for missing build artifacts |

```bash
cd tests/projects/AppC && lake build                                  # [project] clones batteries, builds everything
../../../scripts/lean4sexp-project AppC/Main.lean AppC/Extra.lean    # [any]
```

Output excerpt (tested). Each construct comes from a different package:

```lisp
(Command.in (Command.open (Command.openSimple [LibA]))
  (Command.declaration … (term_+_ (term_+_ (term_⊞_ (LibA.term⟪_⟫ x) (term‖_‖₂ x))
                                           (termPaint!_ (colorRed)))
                                   (Term.paren (LibA.tripleBang 2)))))
(Batteries.Tactic.command#printOpaques_ AppC.f)
```

Dependency kinds and what they mean for lean4sexp (`WS` is the workspace root):

| Dependency kind | Sources and build output | Notes |
|---|---|---|
| git (`git = …`, `rev = …`) | `WS/.lake/packages/NAME/`; build in `…/NAME/.lake/build/` | The revision is pinned in `WS/lake-manifest.json` |
| Reservoir (`scope = …`) | Same as git | |
| path (`path = "../LibA"`) | The directory itself; build in `../LibA/.lake/build/` | **The build directory is shared** by every workspace that uses the path dependency |
| transitive | Resolved from the dependencies' lakefiles and manifests, and flattened into the root workspace's `.lake/packages` and `lake-manifest.json` (`"inherited": true`) | lean4sexp needs no extra handling: `lake setup-file` lists the `.olean` of every transitive import |

**A path dependency opened directly** (for example a file in `tests/projects/LibB/`) belongs to
*its own* workspace (`LibB`), whose `.lake/packages` starts out empty. To parse it in the context
of a project that uses it, name that project's workspace explicitly:

```bash
lean4sexp --lake=tests/projects/AppC tests/projects/LibB/LibB/Basic.lean   # [any]
```

---

## 9. How Lake manages workspaces and dependencies

* **Workspace:** the root package (the directory where `lake` runs, containing `lakefile.lean` or
  `lakefile.toml`) plus all packages it requires, directly or transitively.
* **`lakefile.toml` / `lakefile.lean`:** package name, `[[require]]` entries, libraries
  (`[[lean_lib]]` with `srcDir`, `roots`, `globs`), executables, `leanOptions`, `moreLeanArgs`,
  `precompileModules`, `plugins`, … A `lakefile.lean` is a Lean program. Lake elaborates it with
  the project's toolchain and caches the result in `.lake/config/` (older Lake versions:
  `.lake/lakefile.olean`).
* **`lake-manifest.json`:** the exact resolved revision of every package in the workspace, direct
  and transitive (`"inherited": true` marks transitive ones). Lake checks out exactly these
  revisions into `.lake/packages/`. `lake update` resolves them again.
* **Resolution:** Lake reads the root's requirements, then each dependency's lakefile and
  manifest, recursively. The **root's** manifest wins when revisions conflict, and **only the
  root's `lean-toolchain`** is used to build everything.
* **Module to file:** module `A.B.C` of a library with source directory `s` is `s/A/B/C.lean`.
  Its build output is `PKG/.lake/build/lib/lean/A/B/C.olean`, plus `.ilean`, `.olean.server`,
  `.olean.private`, `.ir`, … depending on the Lean version. `leanOptions` apply per package or
  library.

lean4sexp relies on Lake for all of this and does not read lakefiles or manifests itself. It
only finds the workspace root: the nearest directory with a lakefile, except inside
`.lake/packages` (section 6).

---

## 10. Module search paths and environment variables

| Variable | Set by | Used by lean4sexp | Meaning |
|---|---|---|---|
| `LEAN_PATH` | `lake env` | `--imports=file`, `--setup`; ignored by `--lake`, which asks `lake env` for the workspace's own | `:`-separated directories searched for `A/B/C.olean`, one per package (`PKG/.lake/build/lib/lean`). The toolchain's `lib/lean` is always added |
| `LEAN_SYSROOT` | `lake env` | All modes except `--lake` | The Lean installation, for `Init`, `Lean` and `Std` |
| `LEAN_SRC_PATH` | `lake env` | No | Source directories (used by editors) |
| `LAKE`, `LAKE_HOME`, `LEAN`, `ELAN_TOOLCHAIN`, `LEAN_GITHASH`, `LEAN_AR`, `LEAN_CC` | `lake env`, elan | No. `--lake` removes the toolchain-selecting ones before it runs `elan`, `lean` and `lake` | |
| `LD_LIBRARY_PATH`, `DYLD_LIBRARY_PATH`, `PATH` | `lake env` | Indirectly (shared libraries of dynlibs and plugins) | |
| `LEAN4SEXP_LAKE` | You | `--lake` | The `lake` executable (default: the workspace toolchain's `lake`) |
| `LEAN4SEXP_CACHE` | You | `lean4sexp-build` | Where binaries for other toolchains are built |

Run `lake env` without arguments in a project (`# [project]`) to print what it sets.

**`LEAN_PATH` alone does not reproduce a Lake environment.** It gives the `.olean` locations,
but not:

* the package's `leanOptions`. For example, `doc.verso = true` changes how `/-- … -/` is
  *parsed* (tested, section 16);
* plugins and dynlibs;
* whether the imports are built and up to date: a stale `.olean` is loaded as it is, and a
  missing one is not found;
* the workspace boundary: a `LEAN_PATH` left over from another project's `lake env` silently
  points to *that* project's `.olean` files.

For these reasons, `--lake` uses `lake setup-file` and **ignores the `LEAN_PATH` it is run
with**. The `.olean` files come from Lake's explicit list. Behind that list, the module search
path is the toolchain's own `lib/lean` plus the target workspace's own `LEAN_PATH`, which
`lake env` reports when it runs in that workspace with the variables above removed. Lake itself
uses the same search path in `lake build`. Some Lake versions (seen with v4.28 and Mathlib) leave
out modules that are needed only for compiled code, such as private imports below a
`meta import`. Without this fallback, every Mathlib file failed with `unknown module prefix
'ImportGraph'`. Tests confirm that a foreign `LEAN_PATH` has no effect.

---

## 11. How compiled modules are located

`lake setup-file FILE` (`# [project]`) is also used by the Lean language server and by
`lake lean`. It prints one JSON object (`Lean.ModuleSetup`):

```json
{"name":"Mathlib.Order.Basic","package":"mathlib","isModule":true,
 "importArts":{"Batteries.Classes.Order":[[".../Order.olean",".../Order.olean.server",".../Order.olean.private"],[".../Order.ir.sig",".../Order.ir"]], …},
 "dynlibs":[],"plugins":[],
 "options":{"autoImplicit":false,"maxSynthPendingDepth":3, …}}
```

| Field | Meaning |
|---|---|
| `name` | The file's module name if it belongs to a library of the workspace; otherwise `_unknown` (an external file whose imports are still resolved in the workspace) |
| `importArts` | The artifact files of **every transitively imported module outside the core library**. Modules not listed (`Init`, `Std`, `Lean`, `Lake`) are found in the toolchain's `lib/lean` |
| `isModule`, `options`, `dynlibs`, `plugins` | As described in section 2 |

By default Lake would first build missing or outdated imports. lean4sexp passes `--no-build`
unless you give `--build-deps`, so parsing never starts a build. If `lake setup-file --no-build`
fails because something is not built, lean4sexp reads the imports from source instead
(section 12.1).

To inspect this yourself:

```bash
cd ~/myproj                                                            # [project]
lake setup-file --no-build Myproj/Basic.lean | python3 -m json.tool | head
lake env printenv LEAN_PATH | tr : '\n'
lake build --no-build Myproj.Basic      # exit status 3: something needs to be built
```

`--setup=FILE.json` accepts such a JSON file directly. This is useful when another build system
or a CI job produces the setup.

---

## 12. How the parser obtains its environment

For each file, lean4sexp performs these steps:

1. **Parse the header.** `Lean.Parser.parseHeader` parses `module`, `prelude` and `import` with
   the built-in header grammar; no environment is needed.
2. **Determine the module setup**, depending on the mode:
   * `--lake[=DIR]`: find the workspace, check its toolchain (section 4), and run
     `lake setup-file --no-build FILE` there. Imports, artifacts, options, plugins and dynlibs
     come from Lake. The search path is only the toolchain's `lib/lean`. If this fails because
     imports are not built, or with `--from-source`, the imports are read from source
     (section 12.1), with the search paths of `lake env`.
   * `--setup=FILE.json`: the same, read from a file.
   * `--imports=file`: the header's imports, found on `LEAN_PATH` (`lake env`). No options or
     plugins. When `LEAN_SRC_PATH` is set (as by `lake env`), imports without an up-to-date
     `.olean` are read from source (section 12.1).
   * `--imports=init` (default): only `Init`. `--imports=none`: nothing.
3. **Import.** `Lean.importModules` (with `loadExts := true`) runs at Lean's own import level:
   `exported` for `module` files, otherwise `private`, as in `Lean.Elab.processHeaderCore`.
   Dynlibs are loaded first, and plugins are passed along. `enableInitializersExecution` is
   called before *every* import, because Lean resets it during an import. This runs the
   `initialize` declarations that make parsers defined by `@[term_parser] def`, custom options
   (`register_option`) and attributes available. After this step, the parser tables (token
   table, syntax categories, parser extensions, scoped entries) are those that Lean would use for
   this file.
4. **Parse commands.** `Lean.Parser.parseCommand` parses one command at a time, with the current
   options, namespace and `open` declarations (scoped notation needs these). The initial options
   are the module's Lean options from step 2.
5. **Run in-file syntax extensions.** Commands that change the parser are run through Lean's
   command elaborator:
   * `notation`, `infix…`, `syntax`, `syntax … :=`, `declare_syntax_cat`, `macro`, `elab`,
     `binder_predicate`, `declare_simp_like_tactic`;
   * `namespace`, `section`, `end`, `open`, `set_option`;
   * `cmd in …` forms of these;
   * two Mathlib commands, matched *by name* only: `Mathlib.Notation3.notation3` and
     `Mathlib.Tactic.scopedNS`;
   * other libraries' syntax commands given with `--ext-cmd=Full.Kind.Name` (repeatable).
     `lean4sexp --full-names` shows a command's kind.

   Lean's quotation precheck (`quotPrecheck`) is turned off for these commands. It only reports
   unknown identifiers in a notation's right-hand side (for example `variable`s, which are not
   elaborated) and does not change the parser that is defined.
6. **Everything else is only parsed.** Definitions, theorems, proofs, instances, `#eval`,
   `macro_rules` and so on are never elaborated.

How the modes compare:

| | `--imports=init` | `--imports=file` (`lake env`) | `--lake` |
|---|---|---|---|
| Core notation (`+`, `∀`, `do`, tactics) | Yes | Yes | Yes |
| Notation from imported libraries | No (parse errors or a *different* tree) | Yes | Yes |
| Package options that affect the parser (`doc.verso`) | No | No | Yes |
| Plugins and dynlibs | No | No | Yes |
| Toolchain check | Own `Init` only | Lean installation checked | Workspace toolchain checked |
| Needs the project built | No | No (unbuilt imports read from source) | No (unbuilt imports read from source) |

### 12.1 Imports read from source

When the `.olean` files of a file's imports are missing or out of date, lean4sexp does not
compile anything. It works at the syntax level instead:

1. **Resolve every import.** Modules of the Lean toolchain (`Init`, `Std`, `Lean`, `Lake`) always
   come from the toolchain's `.olean` files, which ship with Lean. Any other module is looked
   up on `LEAN_SRC_PATH` (source) and `LEAN_PATH` (compiled), as set by `lake env`. It is loaded
   compiled if its `.olean` is newer than its source and all of its imports are loaded compiled
   (never with `--from-source`). Otherwise it is read from source.
2. **Import the compiled modules** in one `importModules` call (at the `private` level).
3. **Read the other modules from source**, in dependency order. Each module's commands are
   parsed and only the parser-affecting ones are run (step 5 above), plus declarations with a
   `*_parser` attribute (`@[term_parser] def …`). Namespaces and sections left open at the end
   of a module are closed, so `local` notation and `open` do not leak. Scoped notation is
   recorded and becomes active on `open NS`, as with compiled modules. Definitions, theorems
   and proofs are skipped, and nothing is written to disk.

`--verbose` shows which modules are compiled and which are read from source, and reports the
errors of commands that could not be run (`elab_rules` bodies that refer to skipped
definitions, for example; they do not affect the parser).

Differences from compiled imports:

* Package options (`leanOptions`), plugins and dynlibs are not applied.
* Syntax registered by `initialize`, `#eval` or other elaboration-time code in an imported module
  is missing, and so are custom options (`register_option`).
* Syntax commands that a library *implements* with `elab` (Mathlib's `notation3`) cannot run
  when that library itself is read from source, because their elaborators are definitions.
  Build or download such libraries (`lake exe cache get` for Mathlib); the project's own modules
  can still be read from source.
* Every file whose imports differ is set up again. Reading a large dependency tree from source
  for many files is slower than importing it compiled.

---

## 13. Projects with different configurations

* **One binary per toolchain.** The wrapper caches binaries by the `lean-toolchain` string. For
  moving toolchains such as `stable` or `nightly`, Lake rebuilds the binary when the resolved Lean
  version changes.
* **One workspace per wrapper call.** The wrapper refuses files from different workspaces. The
  binary itself (`--lake` without `=DIR`) accepts files from several workspaces that use the same
  toolchain and resolves each one separately.
* **`lakefile.lean` and `lakefile.toml`** make no difference to lean4sexp. Lake elaborates a
  `lakefile.lean`, so the project's toolchain must be installed (elan does this).
* **Custom `srcDir`, `roots`, `globs` and several libraries:** Lake maps files to modules. A file
  that belongs to no library is still parsed, as an external file (`_unknown`) with its imports
  resolved in the workspace.
* **Files outside any project** (scratch files): use `--lake=DIR` with the workspace whose
  packages the file imports (tested), or `--imports=init`.
* **Monorepos and nested packages:** the nearest lakefile wins, except inside `.lake/packages`.
  Override with `--lake=DIR` (binary) or `--project DIR` (wrapper).
* **Libraries that define their own syntax commands:** use `--ext-cmd=KIND`.
* **Projects with `precompileModules`, `plugins` or `moreLinkArgs`:** handled through
  `lake setup-file` (dynlibs and plugins are loaded). **Untested**: no such project was
  available.

---

## 14. Troubleshooting and performance

### 14.1 Common errors

| Message | Cause | Solution |
|---|---|---|
| `toolchain mismatch for the Lake project …` | The binary was built with a different Lean version than the project uses | Use `scripts/lean4sexp-project …`, or build a matching binary with `scripts/lean4sexp-build PROJECT/lean-toolchain` |
| `the Lean installation … is not the one this binary was built with` | `--imports=file` run under another project's `lake env`, or `lean` on `PATH` is another version | As above. In `init` mode this is only a `note:` and lean4sexp uses its own `Init` |
| `lean4sexp is running inside the environment of another Lean toolchain …` | `--lake` was started inside `lake env` of a project with a different toolchain; its `LEAN_SYSROOT` and `LD_LIBRARY_PATH` would mix toolchains | Run it outside `lake env` (the wrapper does not need `lake env`) |
| `failed to read file '….olean', incompatible header` | An `.olean` written by another Lean version, e.g. a stale build after a toolchain change | Rebuild the project (`lake build`) or use a matching binary |
| `` `lake setup-file` failed … target is out-of-date and needs to be rebuilt `` (only with `--no-source`) | Imports are not built or are outdated (`--no-build` is the default) | Drop `--no-source` to read them from source, run `lake build` in the project (Mathlib-based: `lake exe cache get` first), or pass `--build-deps` |
| `note: the imports of FILE are not built …; reading them from source` | Imports are not built; they are read at the syntax level | Nothing, or build the project for exact results (section 12.1) |
| `unknown module prefix 'X' … No directory 'X' … in the search path` | A module of package X was not found: lean4sexp was not run in the right project, or X is not built | Use `--lake` or run in the project; build X |
| `object file … of module X does not exist` | The package was found, but this module is not built | Run `lake build X` in the project |
| ``cannot import non-`module` X from `module` `` | The file breaks module-system rules; Lean reports the same error | Fix the file; it would not compile either |
| `… is not inside a Lake project` | No lakefile above the file | Use `--lake=DIR`, or `--imports=init` |
| `… belongs to the Lake workspace '…', not …` (wrapper) | The call mixes files of several workspaces | Make one call per workspace |
| ``could not run `lean --githash` `` or ``could not run `lake …` `` | No elan, `lean` or `lake` on `PATH` | Install elan, or set `PATH` / `LEAN4SEXP_LAKE` |
| Exit status 1 with `expected token` after a custom command | An in-file syntax command that lean4sexp does not know | Pass `--ext-cmd=Its.Kind` (find the kind with `--full-names`) |
| `error: building lean4sexp with … failed` | `Main.lean` is incompatible with that Lean version's API | See "Supported toolchains" in section 3.3 |

Exit status: `0` = parsed without errors; `1` = parse errors (the output is still printed);
`2` = usage, I/O or **environment** error (no output for that file).

### 14.2 Diagnostic commands

```bash
$BIN --print-env                          # [any] own version; Lean on PATH; search path
$BIN --print-env --lake FILE...           # [any] workspace, toolchain check, Lake's setup for each file
scripts/lean4sexp-project --which FILE    # [any] the binary the wrapper would use
$BIN --lake --verbose --time FILE         # [any] Lake's output, environment, timings, and
                                          #       messages of in-file syntax commands ([ext] …)

cat lean-toolchain && lean --version && lean --print-prefix   # [project]
lake env | grep -E 'LEAN_PATH|LEAN_SYSROOT'                   # [project]
lake setup-file --no-build FILE                               # [project]
lake build --no-build MyLib    # [project] exit status 3: something is not built. Name the library
                               #           or module: without a target only the default targets
                               #           are checked
elan show                      # [any] installed toolchains and the active override
```

### 14.3 Performance

* `--lake` runs one `lake setup-file` process per file (Lake caches the lakefile configuration)
  before importing the file's dependencies; parsing itself is cheap.
* Within **one** process, importing a *different* set of modules for each further file is slow,
  because `.olean` files that are already mapped are not reused. For many files, run **one
  process per file, in parallel** (`tests/corpus.sh`, `xargs -P`). Consecutive files with
  identical imports share one import.
* The wrapper's `--env` option (or `lake env … --imports=file`) avoids the per-file Lake call.
  Use it for large batches when package options and plugins do not matter.

---

## 15. Known limitations

* **Exact toolchain match.** One binary is needed per Lean version. Building for a new version
  can fail if Lean's internal API changed.
* **Unbuilt imports are read at the syntax level.** lean4sexp does not elaborate dependencies.
  Without `.olean` files, imports are read from source with the differences listed in
  section 12.1. Build the project for exact results.
* **Lake must be able to load the workspace.** A broken lakefile, missing network access for
  dependencies that are not fetched yet, or an unsupported Lake version makes `--lake` fail.
  `--imports=file` under a working `lake env` is the alternative.
* **Syntax built from the file's own declarations** is not reproduced in that file, because
  declarations are not elaborated:
  * syntax defined by ordinary declarations (`@[term_parser] def` used later in the file), and
    syntax added by `#eval` or `initialize` at elaboration time;
  * notation whose right-hand side names a constant defined earlier in the same file (e.g.
    `notation "Ω[" S "⁄" R "]" => KaehlerDifferential R S` after `def KaehlerDifferential …`),
    and `open NS` of a namespace that only the file's own declarations create.

  Later uses then fail to parse. Section 16 lists the Mathlib files affected. The same
  syntax works when it comes from an *imported* module.
* **Library syntax commands unknown to lean4sexp** need `--ext-cmd`. Only `notation3` and
  `scoped[NS]` (Mathlib) are built in.
* **`variable`s are not elaborated.** Syntax commands that depend on them in ways other than the
  quotation precheck may fail to register. No such case was seen in the Mathlib run.
* **Output depends on the Lean version.** Node kinds and tree shapes come from Lean's parser (for
  example, `Command.moduleDoc` differs between v4.28 and v4.36). Compare outputs only from the
  same toolchain.
* **Not supported:** `stdin` input (`-`) with `--lake`; use `--setup` instead.
* **Untested:**
  * Windows and macOS (the code handles `lean.exe`, but was not run there);
  * projects with plugins, dynlibs or `precompileModules`;
  * Lean versions other than those listed in section 3.3;
  * Lake edge cases with a different `lean-toolchain` per package.
* **Lake's side effects apply.** Loading a workspace may clone missing dependencies (section 5),
  and `--build-deps` builds.

---

## 16. Verification results

Test environment: Linux x86-64, 24 cores, elan with toolchains v4.28.0, v4.30.0, v4.31.0-rc1,
v4.36.0 and v4.37.0-rc2.

### 16.1 Scenario A: Mathlib

| # | Target | Lean | Configuration | Result |
|---|---|---|---|---|
| A1 | `mathlib4` checkout (commit 4ff82958b7, built, `lakefile.lean`, 8 dependencies) | v4.37.0-rc2 (the default binary is v4.36.0) | The wrapper built a v4.37.0-rc2 binary automatically. `--print-env`: 186 transitive imports via Lake, module system, Mathlib's options | `Mathlib/Order/Basic.lean`, `Order/Filter/Defs.lean`, `Order/Filter/FilterProduct.lean`: exit status 0 |
| A2 | All of `mathlib4/Mathlib` with `--lake` | v4.37.0-rc2 | `tests/corpus.sh … 16 -- --lake=…` | **No environment errors** (every file's imports resolved through Lake). The files with parse errors fail because of parser limitations, not environment problems; see below |
| A3 | Mathlib v4.36.0 as a *dependency* (`.lake/packages/mathlib/Mathlib/Order/Basic.lean` of an existing v4.36.0 project) | v4.36.0 | Workspace found through the `.lake/packages` rule | Exit status 0; 274 commands; 181 transitive imports |
| A4 | v4.36.0 binary run on the v4.37.0-rc2 Mathlib | Mismatch | `--lake`, `lake env … --imports=file`, `--imports=init` | `--lake` and `file`: exit status 2 with "toolchain mismatch" or "not the one this binary was built with". `init`: a note, and its own `Init` is used. (Before this work: a silent fallback to an empty environment and wrong parse trees) |

The Mathlib files with parse errors (A2), by cause:

* **Syntax defined by ordinary declarations in the same file and used there:**
  `Data/Finsupp/Notation.lean` (`fun₀`), `Tactic/TFAE.lean`, `Tactic/Have.lean`,
  `Tactic/CrossRefAttribute.lean`, `Tactic/WithoutCDot.lean`, `Util/Delaborators.lean`.
* **Notation whose right-hand side names a constant defined earlier in the same file:**
  `LinearAlgebra/TensorPower/Symmetric.lean` (`SymmetricPower`) and
  `RingTheory/Kaehler/Basic.lean` (`KaehlerDifferential`). Lean resolves the constant while it
  creates the notation's pretty-printer. Because declarations are not elaborated, that step fails
  and the notation is not registered. In `Kaehler/Basic.lean`, `open KaehlerDifferential` also
  fails because the namespace does not exist yet. `lean4sexp --verbose` shows these as
  `[ext] … Unknown constant`.

### 16.2 Scenario B: a project that depends on Mathlib

| # | Target | Lean | Configuration | Result |
|---|---|---|---|---|
| B1 | `tests/projects/MathlibUser` (independent project, `require mathlib` v4.36.0, 9 packages, its own `leanOptions`) | v4.36.0 | Wrapper (`--lake`) and `--env` | The project's files, including a `module` file: exit status 0. Parsed `∑ x ∈ s`, `‖x‖`, `𝓝[s] x` (`scoped[Topology]` with `open`), and an in-file `notation3` used in the same file and in another module |
| B2 | `MathlibUser/Modular.lean` without the import that provides `ℝ` notation | v4.36.0 | `--lake` | `ℝ` is parsed as an identifier, and `lake build` reports "Unknown identifier ℝ": the same behaviour as Lean |

### 16.3 Scenario C: projects with other dependencies

| # | Target | Lean | Configuration | Result |
|---|---|---|---|---|
| C1 | `tests/projects/AppC` → LibB (path) → LibA (path) and batteries (git, transitive); `lakefile.lean` | v4.36.0 | Wrapper, `--lake`, `--env` | Exit status 0. Syntax from LibA (transitive), LibB, batteries (transitive git dependency), a `@[term_parser] def` (interpreter), `register_option` (initializer), and notation from the same package |
| C2 | `LibB/Basic.lean`, with LibB's `doc.verso = true` | v4.36.0 | `--lake=AppC` compared with `lake env --imports=file` | `--lake`: `Command.versoCommentBody`, as in Lean. `LEAN_PATH` mode: a plain `commentBody`, which differs from Lean |
| C3 | `AppD` (dependencies not built) | v4.36.0 | `--lake`; `--lake --build-deps`; `lake env --imports=file` | Exit status 2 with diagnostics; exit status 0 after Lake built the one missing batteries module; `unknown module prefix 'Batteries'` with a hint |
| C4 | Isolation | v4.36.0 | A file importing `LibB`, run with `--lake=LibA` while AppC's `LEAN_PATH` is exported | Exit status 2 (`unknown module prefix 'LibB'`): the foreign `LEAN_PATH` is ignored. With `--lake=AppC`: exit status 0 |
| C5 | Toolchain range | v4.28.0, v4.30.0, v4.31.0-rc1, v4.37.0-rc2 | `lean4sexp-build` | All build; the v4.28.0 binary parses `tests/basic.lean` (exit status 0) |

### 16.4 Regression suites

* `tests/run_tests.sh`: all checks pass (parser behaviour unchanged).
* `tests/projects/run_project_tests.sh`, with `MATHLIB_REPO` set and MathlibUser set up: all
  checks pass.
* `tests/corpus.sh` on the Lean v4.36.0 toolchain sources: only the known failures listed in
  [`README.md`](README.md#8-tests) have parse errors.

### 16.5 Reproducing the results

```bash
lake build && tests/run_tests.sh                                      # [any], in the repository

# Scenario C needs network access once (to clone batteries).
# Scenario B needs MathlibUser set up, either with
#   (cd tests/projects/MathlibUser && lake exe cache get && lake build)
# or with MATHLIB_SEED=/path/to/a/project/with/the/same/lake-manifest (hard links, no download).
# Scenario A needs MATHLIB_REPO=/path/to/a/built/mathlib4.
MATHLIB_REPO=~/mathlib4 tests/projects/run_project_tests.sh

LEAN4SEXP_BIN=$(scripts/lean4sexp-build ~/mathlib4/lean-toolchain) \
  tests/corpus.sh ~/mathlib4/Mathlib 16 -- --lake=$HOME/mathlib4
```
