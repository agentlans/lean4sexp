/-
lean4sexp — parse Lean 4 source files with Lean's own parser and print the
syntax tree as S-expressions.

Strategy
  * The module header is parsed with `Lean.Parser.parseHeader`.
  * An environment is created by importing only `Init` (default), nothing, or
    the file's real imports. This supplies the parser tables (tokens, notation,
    syntax categories). No declarations are elaborated.
  * For files of a Lake project (`--lake`), the module setup (imports, the
    `.olean` files of all transitive imports, plugins, dynlibs, Lean options)
    is obtained from Lake itself via `lake setup-file`, exactly as the Lean
    language server does, and the target toolchain is checked against the one
    this binary was built with (`.olean` files are version specific).
    See LEAN_PROJECT_EXECUTION_GUIDE.md.
  * Imports that are not built are read from source instead of being compiled:
    only their parser-affecting commands are run (see "Imports read from
    source"), so parsing a project never requires building it.
  * Commands are parsed one at a time with `Lean.Parser.parseCommand`, which is
    what the Lean frontend itself uses.
  * Commands that change the parser state (`notation`, `infix`, `syntax`,
    `macro`, `elab`, `declare_syntax_cat`, `namespace`, `section`, `end`,
    `open`, `set_option`) are run through the command elaborator so that later
    commands parse the way they do in real Lean. Definitions, theorems, proofs
    and so on are never elaborated or type checked.
  * The resulting `Lean.Syntax` tree is a concrete syntax tree. It is printed
    either in full (`--cst`) or simplified to an AST-like form (default).
-/
import Lean

open Lean Elab

namespace L4S

/-! ## S-expressions with cached flat width (for pretty printing) -/

inductive SExp where
  | leaf (s : String)
  | list (opn cls : String) (xs : Array SExp) (width : Nat)
  deriving Inhabited

def SExp.width : SExp → Nat
  | .leaf s => s.length
  | .list _ _ _ w => w

def SExp.mk (opn cls : String) (xs : Array SExp) : SExp :=
  let inner := xs.foldl (fun acc x => acc + x.width) 0
  let seps := if xs.isEmpty then 0 else xs.size - 1
  .list opn cls xs (inner + seps + opn.length + cls.length)

/-- Leaves and empty lists stay on the current line when pretty printing. -/
def SExp.isLeaf : SExp → Bool
  | .leaf _ => true
  | .list _ _ xs _ => xs.isEmpty

partial def SExp.flat (e : SExp) (out : String) : String :=
  match e with
  | .leaf s => out ++ s
  | .list o c xs _ => Id.run do
    let mut out := out ++ o
    let mut first := true
    for x in xs do
      unless first do out := out.push ' '
      first := false
      out := x.flat out
    return out ++ c

def spaces (n : Nat) : String := String.ofList (List.replicate n ' ')

/-- Pretty print: a list that fits in the remaining width is printed on one
line. Otherwise its leading leaves (kind, position) stay on the first line and
every other child goes on its own, indented line. -/
partial def SExp.pretty (e : SExp) (indent width : Nat) (out : String) : String :=
  match e with
  | .leaf s => out ++ s
  | .list o c xs w =>
    if indent + w ≤ width || xs.isEmpty then e.flat out
    else Id.run do
      let mut out := out ++ o
      let mut i := 0
      let mut col := indent + o.length
      -- leading leaves on the first line
      while h : i < xs.size do
        let x := xs[i]
        if !x.isLeaf || (i > 0 && col + 1 + x.width > width) then break
        if i > 0 then out := out.push ' '; col := col + 1
        out := x.flat out
        col := col + x.width
        i := i + 1
      -- a sequence starting with a subtree: put it right after the bracket
      let mut ind := indent + 2
      if i == 0 then
        out := xs[0]!.pretty (indent + o.length) width out
        i := 1
        ind := indent + o.length
      while h : i < xs.size do
        out := out ++ "\n" ++ spaces ind
        out := xs[i].pretty ind width out
        i := i + 1
      return out ++ c

/-! ## Escaping -/

/-- `n` as exactly `w` lowercase hex digits. -/
def hexPad (n w : Nat) : String :=
  let h := String.ofList (Nat.toDigits 16 n)
  String.ofList (List.replicate (w - h.length) '0') ++ h

/-- Print `s` as a string literal that Racket's (and most Lisps') reader reads
back as `s`. Control characters and other non-printing code points are written
as `\uXXXX` / `\UXXXXXXXX` (fixed width, so a following hex digit is not
absorbed into the escape). -/
def quote (s : String) : String := Id.run do
  let mut r := "\""
  for c in s.toList do
    r := match c with
      | '"' => r ++ "\\\""
      | '\\' => r ++ "\\\\"
      | '\n' => r ++ "\\n"
      | '\t' => r ++ "\\t"
      | '\r' => r ++ "\\r"
      | c =>
        let n := c.toNat
        if n < 0x20 || (0x7F ≤ n && n < 0xA0) || n == 0x2028 || n == 0x2029 || n == 0xFEFF then
          r ++ "\\u" ++ hexPad n 4
        else r.push c
  return r.push '"'

/-- Characters Racket's `char-whitespace?` accepts (all of them delimit symbols). -/
def isRacketWhitespace (c : Char) : Bool :=
  let n := c.toNat
  (0x09 ≤ n && n ≤ 0x0D) || n == 0x20 || n == 0x85 || n == 0xA0 || n == 0x1680 ||
  (0x2000 ≤ n && n ≤ 0x200A) || n == 0x2028 || n == 0x2029 || n == 0x202F ||
  n == 0x205F || n == 0x3000

/-- Characters that end a symbol or have special meaning inside one for the
Racket reader: whitespace, brackets, `"`, `;`, the quote-like characters
`'` `` ` `` `,`, the symbol escapes `|` `\`, plus other control characters. -/
def isDelim (c : Char) : Bool :=
  isRacketWhitespace c || c.toNat < 0x20 || c.toNat == 0x7F ||
  c == '(' || c == ')' || c == '[' || c == ']' || c == '{' || c == '}' ||
  c == '"' || c == ';' || c == '|' || c == '\\' || c == ',' || c == '`' || c == '\''

/-- Print `s` as a symbol, using `|...|` quoting when it would not read back
as a plain symbol (in Racket: it contains a delimiter, starts with `#`, or
could be read as a number or as the dot of a dotted pair).

Inside `|...|` Racket takes every character literally (including `\`), so a
`|` in `s` is written by closing the bars, emitting `\|` and reopening them. -/
def sym (s : String) : String :=
  let cs := s.toList
  let bad := match cs with
    | [] => true
    | [c] => c == '.' || c == '#' || c.isDigit || isDelim c
    -- Anything starting with a digit, `+`, `-` or `.` may be a number
    -- (`1e3`, `+i`, `-inf.0`, `.5`, …); quoting is harmless for the rest.
    | c :: _ => c == '#' || c.isDigit || c == '+' || c == '-' || c == '.' || cs.any isDelim
  if !bad then s else Id.run do
    let mut r := "|"
    for c in cs do
      r := if c == '|' then r ++ "|\\||" else r.push c
    return r.push '|'

/-! ## Configuration -/

inductive ImportMode | none | init | file
  deriving BEq

structure Config where
  files      : Array String := #[]
  cst        : Bool := false
  pos        : Bool := false
  comments   : Bool := true
  imports    : ImportMode := .init
  ext        : Bool := true
  fullNames  : Bool := false
  strict     : Bool := false
  compact    : Bool := false
  width      : Nat := 100
  time       : Bool := false
  verbose    : Bool := false
  /-- `some dir`: take the module setup from `lake setup-file` run in the Lake
  workspace `dir` (`""` = discover it from each file's location). -/
  lake       : Option String := none
  /-- A `ModuleSetup` JSON file (as written by `lake setup-file`). -/
  setupJson  : Option String := none
  /-- Let `lake setup-file` build missing/outdated imports. -/
  buildDeps  : Bool := false
  /-- Read every non-core import from source, even when an up-to-date `.olean`
  exists (`--from-source`). -/
  fromSource : Bool := false
  /-- Never read imports from source; require `.olean` files (`--no-source`). -/
  noSource   : Bool := false
  /-- On import failure, continue with an empty environment (old behaviour). -/
  fallback   : Bool := false
  printEnv   : Bool := false
  /-- additional parser-affecting command kinds (`--ext-cmd=KIND`) -/
  extCmds    : Array SyntaxNodeKind := #[]
  /-- number of files parsed in parallel, each in its own worker process
  (`--jobs=N`); `none` = automatic (see `effectiveJobs`) -/
  jobs       : Option Nat := none
  /-- do not print one-time `note:` messages (set for all but the first worker) -/
  quietNotes : Bool := false

structure Ctx where
  cfg     : Config
  fileMap : FileMap

/-! ## Syntax → S-expression -/

def kindName (cfg : Config) (k : SyntaxNodeKind) : String :=
  let s := k.toString (escape := false)
  if cfg.fullNames then sym s else
  let s := if s.startsWith "Lean.Parser." then s.drop 12 |>.toString
    else if s.startsWith "Lean." then s.drop 5 |>.toString else s
  sym s

def posOf (ctx : Ctx) (p : String.Pos.Raw) : String :=
  let q := ctx.fileMap.toPosition p
  s!"{q.line}:{q.column}"

/-- `@l:c-l:c` range of a syntax tree (lines 1-based, columns 0-based in code points). -/
def rangeOf (ctx : Ctx) (stx : Syntax) : Option String := do
  let s ← stx.getPos? (canonicalOnly := false)
  let e ← stx.getTailPos? (canonicalOnly := false)
  return s!"@{posOf ctx s}-{posOf ctx e}"

def seq (ctx : Ctx) (xs : Array SExp) : SExp :=
  if ctx.cfg.strict then .mk "(" ")" (#[.leaf "list"] ++ xs) else .mk "[" "]" xs

def node (ctx : Ctx) (stx : Syntax) (k : SyntaxNodeKind) (xs : Array SExp) : SExp :=
  let head := #[SExp.leaf (kindName ctx.cfg k)]
  let head := if ctx.cfg.pos then
      match rangeOf ctx stx with
      | some r => head.push (.leaf r)
      | none => head
    else head
  .mk "(" ")" (head ++ xs)

def isPunct (s : String) : Bool := !s.toList.any Char.isAlphanum

def isEmptyNull (stx : Syntax) : Bool :=
  stx.isOfKind nullKind && stx.getNumArgs == 0

/-- Full concrete syntax tree: every node, atom and identifier is kept. -/
partial def toCst (ctx : Ctx) : Syntax → SExp
  | .missing => .mk "(" ")" #[.leaf "missing"]
  | .atom _ v => .leaf (quote v)
  | .ident _ _ val _ => .leaf (sym (val.toString))
  | stx@(.node _ k args) =>
    let xs := args.map (toCst ctx)
    if k == nullKind then seq ctx xs else node ctx stx k xs

/-- AST-like view of the syntax tree.
* Fixed tokens of a production (keywords, brackets, `:=`, ...) are dropped:
  the node kind already implies them.
* Empty optional/many slots (empty null nodes) are dropped.
* Non-empty null nodes (optional / many / sepBy groups) become `[...]`.
  Inside them, keyword tokens such as `only`, `at`, `←` are kept as `:only`,
  separators `,` `;` are dropped, and a punctuation token is dropped when the
  group also contains a subtree (e.g. the `:` of `[: Nat]`).
* Identifiers become symbols, literals become numbers / strings. -/
partial def toAst (ctx : Ctx) (inNull : Bool) (groupHasTree : Bool) :
    Syntax → Option SExp
  | .missing => some (.mk "(" ")" #[.leaf "missing"])
  | .atom _ v =>
    -- Atoms carrying raw text (literals, doc comments, string chunks) are
    -- handled by their parent node kinds below; all other atoms are tokens.
    if !inNull then none
    else if v == "," || v == ";" then none
    else if isPunct v && groupHasTree then none
    else some (.leaf (sym (":" ++ v)))
  | .ident _ _ val _ =>
    if val.isAnonymous then none else some (.leaf (sym val.toString))
  | stx@(.node _ k args) =>
    if k == hygieneInfoKind || k == ``Parser.Term.hygienicLParen then none
    else if k == nullKind then
      let hasTree := args.any fun a => !a.isAtom
      let xs := args.filterMap (toAst ctx true hasTree)
      if xs.isEmpty then none else some (seq ctx xs)
    else if k == numLitKind then
      some (.leaf (match stx.isNatLit? with | some n => toString n | none => sym (stx.getAtomVal)))
    else if k == strLitKind then
      some (.leaf (match stx.isStrLit? with | some s => quote s | none => quote stx[0].getAtomVal))
    else if k == interpolatedStrLitKind then
      some (.leaf (quote ((stx.isInterpolatedStrLit?).getD stx[0].getAtomVal)))
    else if k == fieldIdxKind then
      some (.leaf (stx.isFieldIdx?.map toString |>.getD (sym stx[0].getAtomVal)))
    else if k == charLitKind || k == scientificLitKind || k == nameLitKind || k == hexnumKind then
      some (node ctx stx k #[.leaf (quote stx[0].getAtomVal)])
    else if k == ``Parser.Command.commentBody then
      -- doc comment text, without the closing `-/`
      let txt := args.foldl (fun acc a => if a.getAtomVal == "-/" then acc else acc ++ a.getAtomVal) ""
      some (.leaf (quote (txt.trimAscii.toString)))
    else if k == `Lean.Parser.Command.versoCommentBody then
      -- Verso doc markup (`doc.verso` option): keep the source text
      let txt := (stx.reprint.getD "").trimAscii.toString
      let txt := if txt.endsWith "-/" then (txt.dropEnd 2).trimAscii.toString else txt
      some (.leaf (quote txt))
    else if k == choiceKind then
      some (node ctx stx k (args.filterMap (toAst ctx false false)))
    else
      let xs := args.filterMap (toAst ctx false false)
      -- a node that consists only of empty slots carries no information
      if xs.isEmpty && args.all isEmptyNull then none
      else some (node ctx stx k xs)

def convert (ctx : Ctx) (stx : Syntax) : Option SExp :=
  if ctx.cfg.cst then some (toCst ctx stx) else toAst ctx false false stx

/-! ## Comments

Lean stores whitespace and comments as trailing "trivia" in the `SourceInfo`
of the preceding token (the first token of the file also has leading trivia).
Trivia only ever contains whitespace, `--` line comments and (nested) `/- -/`
block comments, so a small scanner recovers the comments exactly. -/

def scanTrivia (s : String) (base : Nat) : Array (Nat × String) := Id.run do
  let cs := s.toList.toArray
  let mut i := 0
  let mut off := base
  let mut out := #[]
  while i < cs.size do
    let c := cs[i]!
    let c1 := cs[i+1]?.getD ' '
    if c == '-' && c1 == '-' then
      let start := i
      let startOff := off
      while i < cs.size && cs[i]! != '\n' do
        off := off + cs[i]!.utf8Size
        i := i + 1
      out := out.push (startOff, String.ofList (cs.extract start i).toList)
    else if c == '/' && c1 == '-' then
      let start := i
      let startOff := off
      let mut depth := 0
      while i < cs.size do
        let a := cs[i]!
        let b := cs[i+1]?.getD ' '
        if a == '/' && b == '-' then
          depth := depth + 1; off := off + 2; i := i + 2
        else if a == '-' && b == '/' then
          depth := depth - 1; off := off + 2; i := i + 2
          if depth == 0 then break
        else
          off := off + a.utf8Size; i := i + 1
      out := out.push (startOff, String.ofList (cs.extract start i).toList)
    else
      off := off + c.utf8Size
      i := i + 1
  return out

partial def collectComments (stx : Syntax) (acc : Array (Nat × String)) : Array (Nat × String) :=
  match stx with
  | .node _ _ args => args.foldl (fun acc a => collectComments a acc) acc
  | .missing => acc
  | _ =>
    match stx.getHeadInfo with
    | .original leading _ trailing _ =>
      let acc := acc ++ scanTrivia leading.toString leading.startPos.byteIdx
      acc ++ scanTrivia trailing.toString trailing.startPos.byteIdx
    | _ => acc

/-- Comments of a command, keyed by their byte offset. -/
def commentSExps (ctx : Ctx) (stx : Syntax) : Array (Nat × SExp) :=
  if !ctx.cfg.comments then #[] else
  let cs := collectComments stx #[]
  cs.map fun (off, text) =>
    (off, .mk "(" ")" #[.leaf "comment", .leaf s!"@{posOf ctx ⟨off⟩}", .leaf (quote text)])

/-! ## Driver -/

/-- Commands that change how the rest of the file is parsed. Only these are
passed to the elaborator. -/
def parserAffecting : List SyntaxNodeKind := [
  ``Parser.Command.mixfix, ``Parser.Command.notation, ``Parser.Command.syntax,
  ``Parser.Command.syntaxAbbrev, ``Parser.Command.syntaxCat, ``Parser.Command.macro,
  ``Parser.Command.elab, ``Parser.Command.namespace, ``Parser.Command.section,
  ``Parser.Command.end, ``Parser.Command.open, ``Parser.Command.set_option,
  ``Parser.Command.binderPredicate, `Lean.Parser.Tactic.declareSimpLikeTactic,
  -- Commands defined by libraries (not by Lean) that add syntax. They are
  -- matched by name only, so lean4sexp does not depend on these libraries;
  -- they only take effect when the library is imported (--lake / --imports=file).
  -- More can be added with --ext-cmd=KIND.
  `Mathlib.Notation3.notation3,  -- `notation3` (Mathlib)
  `Mathlib.Tactic.scopedNS]      -- `scoped[NS] notation ...` (Mathlib)

/-- `cmd₁ in cmd₂` (e.g. `set_option hygiene false in macro ...`) is
elaborated when `cmd₂` changes the parser. -/
partial def affectsParser (extra : Array SyntaxNodeKind) (cmd : Syntax) : Bool :=
  parserAffecting.contains cmd.getKind || extra.contains cmd.getKind ||
  (cmd.isOfKind ``Parser.Command.in && affectsParser extra cmd[2])

/-- Does the syntax contain an attribute `*_parser` (e.g. `@[term_parser]`)? -/
partial def hasParserAttr : Syntax → Bool
  | .ident _ _ n _ => n.toString.endsWith "_parser"
  | .atom _ v => v.endsWith "_parser"
  | .node _ _ args => args.any hasParserAttr
  | .missing => false

/-- A declaration registered as a parser (`@[term_parser] def ...`). Elaborated
only in modules that are read from source: importers of the module use the
parser, as with a compiled module. -/
def isParserDecl (cmd : Syntax) : Bool :=
  cmd.isOfKind ``Parser.Command.declaration && hasParserAttr cmd[0][1]

def errorSExp (ctx : Ctx) (m : Message) : IO (Nat × SExp) := do
  let p := ctx.fileMap.ofPosition m.pos
  return (p.byteIdx,
    .mk "(" ")" #[.leaf "error", .leaf s!"@{posOf ctx p}", .leaf (quote (← m.data.toString))])

/-- Output item keyed by the start offset of its syntax. -/
def keyed (stx : Syntax) (e : SExp) : Nat × SExp :=
  ((stx.getPos? (canonicalOnly := false)).getD 0 |>.byteIdx, e)

def render (cfg : Config) (e : SExp) : String :=
  if cfg.compact then e.flat "" else e.pretty 2 cfg.width ""

/-! ## Target environment

This section decides which environment a file is parsed in. It uses the
information the Lean frontend itself would use when compiling the file in its
project, and it fails loudly rather than parse in the wrong environment.

In the modes that use a file's real imports (`--lake`, `--imports=file`,
`--setup`), every process parses one file: several files are given to worker
processes (see `runWorkers`). So the functions below set up one file. -/

/-- Where the modules of a workspace are found when imports are read from
source: compiled modules (`LEAN_PATH`) and sources (`LEAN_SRC_PATH`). -/
structure SourcePaths where
  /-- the toolchain's `lib/lean` (`Init`, `Std`, `Lean`, `Lake`: always compiled) -/
  coreDir   : System.FilePath
  leanPath  : Array System.FilePath := #[]
  srcPath   : Array System.FilePath := #[]
  /-- use sources even when an up-to-date `.olean` exists -/
  force     : Bool := false

/-- Everything needed to build the parser environment of one file. -/
structure FileSetup where
  imports    : Array Import
  /-- the file participates in the module system (`module` header) -/
  isModule   : Bool := false
  mainModule : Name := .anonymous
  /-- the module setup from Lake (`--lake`, `--setup`): `.olean` files of all
  transitive imports, dynlibs, plugins and the package's Lean options -/
  setup?     : Option ModuleSetup := none
  /-- read non-core imports from source where no up-to-date `.olean` exists -/
  srcPaths?  : Option SourcePaths := none

def FileSetup.opts (fs : FileSetup) : Options :=
  (fs.setup?.map (·.options.toOptions)).getD {}

/-- A Lake workspace whose toolchain was checked against this binary. -/
structure Project where
  root      : System.FilePath
  toolchain : String
  sysroot   : System.FilePath
  /-- `lake` executable of the workspace's toolchain -/
  lake      : String

def ownVersion : String :=
  s!"Lean {Lean.versionString} (toolchain {Lean.toolchain}, githash {Lean.githash})"

def mismatchHint : String :=
  "hint: .olean files can only be read by the exact Lean version that wrote them. Use a \
  lean4sexp binary built with the target's toolchain: `scripts/lean4sexp-project FILE...` \
  selects (and if needed builds) it automatically; `scripts/lean4sexp-build TOOLCHAIN` \
  builds it explicitly. See LEAN_PROJECT_EXECUTION_GUIDE.md."

def strHas (s pat : String) : Bool := (s.splitOn pat).length > 1

/-- Explain common import failures. -/
def importHint (msg : String) : String :=
  if strHas msg "incompatible header" then
    s!"\nhint: the .olean files were written by a different Lean version than this binary \
      ({ownVersion}).\n{mismatchHint}"
  else if strHas msg "unknown module prefix" || strHas msg "does not exist" then
    "\nhint: an imported module's .olean file is not available. Parse the file inside its own \
    project (`--lake`, or `lake env lean4sexp --imports=file ...` run in the project) and build \
    the imports first (`lake build`; Mathlib-based projects: `lake exe cache get` first)."
  else ""

/-- Variables set by `lake env` / elan that select a toolchain or workspace.
They are removed for the `elan`/`lean`/`lake` processes of `--lake`, so that
the target workspace's own `lean-toolchain` decides, even when lean4sexp runs
inside another project's `lake env`. -/
def foreignEnv : Array (String × Option String) :=
  #["ELAN_TOOLCHAIN", "LEAN_SYSROOT", "LAKE", "LAKE_HOME", "LEAN", "LEAN_PATH",
    "LEAN_SRC_PATH", "LEAN_GITHASH", "LAKE_CACHE_DIR"].map (·, none)

def runProc (cmd : String) (args : Array String) (cwd : Option System.FilePath := none)
    (env : Array (String × Option String) := #[]) : IO IO.Process.Output := do
  try IO.Process.output { cmd, args, cwd, env }
  catch e =>
    let dir := match cwd with | some d => s!" in {d}" | none => ""
    throw <| IO.userError s!"could not run `{cmd} {" ".intercalate args.toList}`{dir}: {e}"

def leanExe (sysroot : System.FilePath) : System.FilePath :=
  sysroot / "bin" / (if System.Platform.isWindows then "lean.exe" else "lean")

/-- Git hash of the Lean installation at `sysroot` (`""` if it cannot be run). -/
def sysrootGithash (sysroot : System.FilePath) : IO String := do
  try return (← runProc (leanExe sysroot).toString #["--githash"]).stdout.trimAscii.toString
  catch _ => return ""

/-- Locate the Lean installation for the `init`, `file` and `--setup` modes
(`LEAN_SYSROOT`, as set by `lake env`, or `lean` on `PATH`) and check that it
is the one this binary was built with. -/
def resolveSysroot (cfg : Config) : IO System.FilePath := do
  let sr ← try findSysroot
    catch e => throw <| IO.userError s!"could not locate the Lean installation (no LEAN_SYSROOT \
      and `lean --print-prefix` failed): {e}"
  let gh ← sysrootGithash sr
  if gh == Lean.githash then return sr
  let what := s!"the Lean installation {sr} (githash {if gh.isEmpty then "unknown" else gh}) \
    is not the one this binary was built with: {ownVersion}"
  if cfg.imports == .init then
    -- `init` mode only needs this binary's own `Init`; elan can locate it.
    try
      let out ← runProc "lean" #[s!"+{Lean.toolchain}", "--print-prefix"]
      let own : System.FilePath := out.stdout.trimAscii.toString
      if out.exitCode == 0 && (← sysrootGithash own) == Lean.githash then
        unless cfg.quietNotes do
          IO.eprintln s!"note: {what}; using Init from {own} instead (notation that differs \
            in the target's Lean version is not reflected)."
        return own
    catch _ => pure ()
  if cfg.fallback then
    IO.eprintln s!"warning: {what}"
    return sr
  throw <| IO.userError s!"{what}\n{mismatchHint}"

def hasLakefile (dir : System.FilePath) : IO Bool := do
  return (← (dir / "lakefile.lean").pathExists) || (← (dir / "lakefile.toml").pathExists)

/-- The Lake workspace a file belongs to: the nearest enclosing directory with
a lakefile, except that a dependency checked out in `WS/.lake/packages/PKG`
belongs to the workspace `WS` (it is built there, it has no workspace of its
own). -/
partial def findWorkspace (dir : System.FilePath) : IO (Option System.FilePath) := do
  if ← hasLakefile dir then
    if let some pkgs := dir.parent then
      if pkgs.fileName == some "packages" then
        if let some dotLake := pkgs.parent then
          if dotLake.fileName == some ".lake" then
            if let some ws := dotLake.parent then
              if ← hasLakefile ws then return some ws
    return some dir
  match dir.parent with
  | some p => if p == dir then return none else findWorkspace p
  | none => return none

/-- The directory with the `lean`/`lake` executables of the workspace `root`.
With elan, this is elan's choice for `root` (its `lean-toolchain`), even when
`PATH` starts with another toolchain's `bin` (e.g. inside another project's
`lake env`). Without elan, `lean`/`lake` are taken from `PATH`. -/
def toolchainBinDir (root : System.FilePath) : IO (Option System.FilePath) := do
  try
    let out ← IO.Process.output
      { cmd := "elan", args := #["which", "lean"], cwd := root, env := foreignEnv }
    if out.exitCode == 0 then
      return (System.FilePath.mk out.stdout.trimAscii.toString).parent
  catch _ => pure ()
  return none

/-- Check the toolchain of the Lake workspace `root` against this binary. -/
def openProject (cfg : Config) (root : System.FilePath) : IO Project := do
  let tc ← try pure (← IO.FS.readFile (root / "lean-toolchain")).trimAscii.toString
    catch _ => pure "(no lean-toolchain file)"
  let bin ← toolchainBinDir root
  let exe (n : String) := match bin with
    | some d => (d / (if System.Platform.isWindows then n ++ ".exe" else n)).toString
    | none => n
  -- Inside `lake env` of another toolchain, `LD_LIBRARY_PATH` points at that
  -- toolchain's shared libraries, which the workspace's `lean`/`lake` would
  -- load. Refuse instead of running a mixed toolchain.
  if let (some d, some sr) := (bin, ← IO.getEnv "LEAN_SYSROOT") then
    if let some binSysroot := d.parent then
      if (← IO.FS.realPath binSysroot) != (← IO.FS.realPath sr) then
        throw <| IO.userError s!"lean4sexp is running inside the environment of another Lean \
          toolchain (LEAN_SYSROOT={sr}, e.g. `lake env` of another project), but the Lake \
          project {root} uses {binSysroot} ({tc}). Run lean4sexp --lake outside `lake env`."
  let lean := exe "lean"
  let lake := (← IO.getEnv "LEAN4SEXP_LAKE").getD (exe "lake")
  let out ← runProc lean #["--githash"] root foreignEnv
  if out.exitCode != 0 then
    throw <| IO.userError s!"`{lean} --githash` failed in {root} (toolchain {tc}):\n{out.stderr}"
  let gh := out.stdout.trimAscii.toString
  if gh != Lean.githash then
    throw <| IO.userError s!"toolchain mismatch for the Lake project {root}\n  \
      project toolchain: {tc} (lean githash {gh})\n  \
      this lean4sexp:    {ownVersion}\n{mismatchHint}"
  let sysroot := (← runProc lean #["--print-prefix"] root foreignEnv).stdout.trimAscii.toString
  if cfg.verbose then
    IO.eprintln s!"[env] project {root}: toolchain {tc}, sysroot {sysroot}, lake {lake}"
  return { root, toolchain := tc, sysroot, lake }

/-- `--lake[=dir]`: the real path of `path` and the (checked) Lake project it
belongs to. -/
def lakeProject (cfg : Config) (dir path : String) : IO (System.FilePath × Project) := do
  if path == "-" then
    throw <| IO.userError "--lake needs a file path (stdin is not supported); use --setup=FILE"
  let file ← IO.FS.realPath path
  let root ← if dir.isEmpty then
      match ← findWorkspace (file.parent.getD ".") with
      | some r => pure r
      | none => throw <| IO.userError s!"{path} is not inside a Lake project (no lakefile.lean \
          or lakefile.toml in any parent directory); pass --lake=DIR"
    else IO.FS.realPath dir
  return (file, ← openProject cfg root)

/-- Ask Lake for the module setup of `file` (the same request the Lean language
server makes): direct imports, `.olean` files of all transitive imports,
dynlibs, plugins and the package's Lean options. -/
def lakeSetupFile (cfg : Config) (proj : Project) (file : System.FilePath) : IO ModuleSetup := do
  let args := #["setup-file"] ++ (if cfg.buildDeps then #[] else #["--no-build"]) ++
    #[file.toString]
  let out ← runProc proj.lake args proj.root foreignEnv
  if cfg.verbose && !out.stderr.isEmpty then
    IO.eprint s!"[lake] {out.stderr}"
  if out.exitCode != 0 then
    let hint := if cfg.buildDeps then "" else
      "\nhint: with --no-build (the default) this usually means the file's imports are not \
      built or are out of date. Build them in the project (`lake build`; for Mathlib-based \
      projects first `lake exe cache get`), or pass --build-deps to let Lake build them."
    throw <| IO.userError s!"`lake setup-file` failed for {file} in {proj.root} \
      (exit {out.exitCode}):\n{out.stderr.trimAscii}{hint}"
  match Json.parse out.stdout.trimAscii.toString >>= fromJson? with
  | .ok s => return s
  | .error e => throw <| IO.userError s!"cannot read the output of `lake setup-file`: {e}"

def fromModuleSetup (ms : ModuleSetup) (header : Elab.HeaderSyntax) : FileSetup :=
  { imports := ms.imports?.getD (headerToImports header)
    isModule := ms.isModule || header.isModule, mainModule := ms.name, setup? := some ms }

def splitPath (s : String) : Array System.FilePath :=
  (s.splitOn System.SearchPath.separator.toString).filter (!·.isEmpty) |>.toArray.map (⟨·⟩)

/-- The search paths `lake env` sets up for the workspace `root`. This loads
the workspace (and may clone missing dependencies) but builds nothing. -/
def lakeEnvPaths (cfg : Config) (proj : Project) : IO SourcePaths := do
  let out ← runProc proj.lake #["env", "env"] proj.root foreignEnv
  if out.exitCode != 0 then
    throw <| IO.userError s!"`lake env` failed in {proj.root} (exit {out.exitCode}):\n\
      {out.stderr.trimAscii}"
  let mut leanPath := #[]
  let mut srcPath := #[]
  for l in out.stdout.splitOn "\n" do
    if l.startsWith "LEAN_PATH=" then leanPath := splitPath (l.drop 10).toString
    if l.startsWith "LEAN_SRC_PATH=" then srcPath := splitPath (l.drop 14).toString
  return { coreDir := proj.sysroot / "lib" / "lean", leanPath, force := cfg.fromSource,
           srcPath := srcPath.map fun d => if d.isAbsolute then d else proj.root / d }

/-- The module name of `file`, if it lies in one of the source directories. -/
def moduleNameIn (srcPath : Array System.FilePath) (file : System.FilePath) : IO Name := do
  for d in srcPath do
    try
      let d ← IO.FS.realPath d
      if file.toString.startsWith (d.toString ++ System.FilePath.pathSeparator.toString) then
        return ← moduleNameOfFileName file d
    catch _ => pure ()
  return `_unknown

/-- Where the parser environment of the file `path` comes from. -/
def fileSetup (cfg : Config) (path : String) (header : Elab.HeaderSyntax)
    (sysroot? : Option System.FilePath) : IO FileSetup := do
  let fileImports := headerToImports header
  let fromSource (sp : SourcePaths) (file : System.FilePath) : IO FileSetup := do
    return { imports := fileImports, isModule := header.isModule,
             mainModule := ← moduleNameIn sp.srcPath file, srcPaths? := some sp }
  if let some dir := cfg.lake then
    let (file, proj) ← lakeProject cfg dir path
    let setup? ← if cfg.fromSource then pure none else
      try pure (some (← lakeSetupFile cfg proj file))
      catch e =>
        if cfg.noSource || cfg.buildDeps then throw e
        if cfg.verbose then IO.eprintln s!"[lake] {e}"
        pure none
    -- The module search path is the workspace's `LEAN_PATH`, as in `lake
    -- build`, never the one lean4sexp runs with. Lake's module setup lists the
    -- `.olean` files of the imports, but some Lake versions (e.g. v4.28) omit
    -- modules that are only needed for their compiled code (private imports
    -- below a `meta import`); Lean looks for those on the search path.
    let sp ← lakeEnvPaths cfg proj
    searchPathRef.set ((← getBuiltinSearchPath proj.sysroot) ++ sp.leanPath.toList)
    if let some ms := setup? then return fromModuleSetup ms header
    unless cfg.fromSource || cfg.quietNotes do
      IO.eprintln s!"note: the imports of {path} are not built in {proj.root} (`lake setup-file \
        --no-build` failed); reading them from source at the syntax level instead (nothing is \
        built). Package options, plugins and `initialize`-registered syntax are not available \
        this way; build the project for exact results, or pass --no-source to require it."
    return ← fromSource sp file
  if let some j := cfg.setupJson then
    return fromModuleSetup (← ModuleSetup.load j) header
  match cfg.imports with
  | .none => return { imports := #[] }
  | .init =>
    let others := fileImports.filter (·.module != `Init) |>.map (·.module)
    unless others.isEmpty do
      IO.eprintln s!"warning: {path}: imports {others.toList} are not loaded (--imports=init); \
        notation/syntax they define will not parse correctly. Use --imports=file or --lake for \
        full fidelity."
    return { imports := if fileImports.any (·.module == `Init) then #[{ module := `Init }] else #[] }
  | .file =>
    -- `lake env` sets LEAN_SRC_PATH: imports without an up-to-date `.olean`
    -- are read from source
    let srcPath := splitPath ((← IO.getEnv "LEAN_SRC_PATH").getD "")
    match sysroot? with
    | some sysroot =>
      if cfg.noSource || (srcPath.isEmpty && !cfg.fromSource) then
        return { imports := fileImports, isModule := header.isModule }
      -- the search path (`initSearchPath`) already contains `LEAN_PATH`
      fromSource { coreDir := sysroot / "lib" / "lean", force := cfg.fromSource, srcPath,
                   leanPath := splitPath ((← IO.getEnv "LEAN_PATH").getD "") }
        (← if path == "-" then pure ⟨path⟩ else IO.FS.realPath path)
    | none => return { imports := fileImports, isModule := header.isModule }

/-! ## Imports read from source

When the `.olean` files of a file's imports are not built, the imports are
read at the syntax level instead of being compiled: each imported module's
source is parsed and only its parser-affecting commands are run (the same
commands as in the file itself, plus `@[term_parser] def`-style declarations).
Nothing is type checked, compiled or written to disk. Modules of the Lean
toolchain (`Init`, `Std`, `Lean`, `Lake`) always come from its `.olean` files,
and so do other modules whose `.olean` is up to date (newer than its source,
and the same holds for all of its imports), unless `--from-source` is given. -/

def findModFile (dirs : Array System.FilePath) (mod : Name) (ext : String) :
    IO (Option System.FilePath) :=
  dirs.findSomeM? fun d => do
    let p := modToFilePath d mod ext
    return if ← p.pathExists then some p else none

/-- Modification time in nanoseconds. -/
def mtime (p : System.FilePath) : IO Int := do
  let t := (← p.metadata).modified
  return t.sec * 1000000000 + t.nsec.toNat

structure ImportPlan where
  /-- module ↦ loaded from its `.olean` file? -/
  kinds   : Std.HashMap Name Bool := {}
  /-- compiled modules to import (their own imports are loaded with them) -/
  oleans  : Array Import := #[]
  /-- modules read from source, in dependency order -/
  sources : Array (Name × System.FilePath) := #[]

def ImportPlan.addOlean (p : ImportPlan) (m : Name) : ImportPlan :=
  if p.oleans.any (·.module == m) then p else { p with oleans := p.oleans.push { module := m } }

/-- Decide whether `mod` is loaded from its `.olean` file or read from source,
after doing so for its imports. Returns whether `mod` uses its `.olean`. -/
partial def planMod (sp : SourcePaths) (mod : Name) (visiting : List Name) :
    StateT ImportPlan IO Bool := do
  if let some olean := (← get).kinds[mod]? then return olean
  if visiting.contains mod then
    throw <| IO.userError s!"import cycle: {(mod :: visiting).reverse}"
  let core ← (modToFilePath sp.coreDir mod "olean").pathExists
  let olean? ← if core then pure none else findModFile sp.leanPath mod "olean"
  let src? ← if core then pure none else findModFile sp.srcPath mod "lean"
  let some src := src?
    | unless core || olean?.isSome do
        throw <| IO.userError s!"unknown module '{mod}': neither its source (LEAN_SRC_PATH: \
          {sp.srcPath.toList}) nor a compiled .olean (LEAN_PATH) was found"
      modify fun p => { p with kinds := p.kinds.insert mod true }
      return true
  let (header, _, _) ← Parser.parseHeader
    (Parser.mkInputContext (← IO.FS.readFile src) src.toString)
  let mut compiled := #[]
  for i in headerToImports header do
    if ← planMod sp i.module (mod :: visiting) then compiled := compiled.push i.module
  let useOlean ← match olean? with
    | some o => pure (!sp.force && compiled.size == (headerToImports header).size &&
        (← mtime o) >= (← mtime src))
    | none => pure false
  modify fun p =>
    let p := { p with kinds := p.kinds.insert mod useOlean }
    if useOlean then p else
      let p := compiled.foldl ImportPlan.addOlean p
      { p with sources := p.sources.push (mod, src) }
  return useOlean

/-- Run `act` in the command elaborator; on an exception, `s` is kept. -/
def runCmd (inputCtx : Parser.InputContext) (act : Command.CommandElabM Unit)
    (s : Command.State) (cmdPos : String.Pos.Raw := 0) : IO Command.State := do
  let ctx : Command.Context := {
    cmdPos, fileName := inputCtx.fileName, fileMap := inputCtx.fileMap, snap? := none,
    cancelTk? := none }
  match ← (act.run ctx |>.run s).toIO' with
  | .ok ((), s') => return s'
  | .error _ => return s

def elabCmd (inputCtx : Parser.InputContext) (cmd : Syntax) (s : Command.State) :
    IO Command.State :=
  runCmd inputCtx (Command.elabCommandTopLevel cmd) s (cmd.getPos?.getD 0)

/-- Parse the next command in the current scope (namespace, `open`s, options). -/
def parseNext (inputCtx : Parser.InputContext) (s : Command.State)
    (ps : Parser.ModuleParserState) : Syntax × Parser.ModuleParserState × MessageLog :=
  let scope := s.scopes.head!
  let pmctx : Parser.ParserModuleContext := {
    env := s.env, options := scope.opts,
    currNamespace := scope.currNamespace, openDecls := scope.openDecls }
  Parser.parseCommand inputCtx pmctx ps {}

/-- `quotPrecheck` only reports unknown identifiers in notation right-hand
sides; it does not change the parser being defined. It is disabled because
`variable`s and definitions those identifiers refer to are not elaborated. -/
def mkCmdState (env : Environment) (opts : Options) : Command.State :=
  Command.mkState env {} (opts.setBool `quotPrecheck false)

/-- Read the module `mod` from source into `env`: run its parser-affecting
commands. -/
def replayModule (cfg : Config) (env : Environment) (mod : Name) (path : System.FilePath) :
    IO Environment := do
  let inputCtx := Parser.mkInputContext (← IO.FS.readFile path) path.toString
  let (_, parserState, _) ← Parser.parseHeader inputCtx
  -- names of auxiliary declarations (`macro`, `syntax`) are derived from it
  let mut s := mkCmdState (env.setMainModule mod) {}
  let mut pstate := parserState
  let mut nErr := 0
  repeat
    let (cmd, ps, msgs) := parseNext inputCtx s pstate
    pstate := ps
    nErr := nErr + msgs.toList.length
    if Parser.isTerminalCommand cmd then break
    if affectsParser cfg.extCmds cmd || isParserDecl cmd then
      let before := s.messages.toList.length
      s ← elabCmd inputCtx cmd s
      if cfg.verbose then
        for m in s.messages.toList.drop before do
          if m.severity == .error then IO.eprintln s!"[src] {← m.toString}"
  -- namespaces/sections left open at the end of the module are closed, so that
  -- `local` notation and `open` do not leak into the importer
  s ← runCmd inputCtx (for _ in [1:s.scopes.length] do Lean.popScope) s
  if cfg.verbose then
    IO.eprintln s!"[src] {mod}: read from {path}{if nErr > 0 then s!" ({nErr} parse errors)" else ""}"
  return s.env

/-- Import compiled modules with `act`. `initialize` declarations of the
imported modules (custom parsers, options, attributes) are run; `importModules`
resets that flag, so it is set before every import (as `Lean.Elab.runFrontend`
does). -/
unsafe def importWith (cfg : Config) (imports : Array Import) (act : IO Environment) :
    IO Environment := do
  if imports.isEmpty then return ← mkEmptyEnvironment
  enableInitializersExecution
  try act
  catch e =>
    let mods := imports.foldl (fun acc i => if acc.contains i.module then acc else acc.push i.module) #[]
    let msg := s!"could not import {mods.toList}: {e}{importHint (toString e)}"
    unless cfg.fallback do throw <| IO.userError msg
    IO.eprintln s!"warning: {msg}\nwarning: --import-fallback: continuing with the built-in \
      parsers only; the output can differ from what Lean parses"
    mkEmptyEnvironment

unsafe def loadEnv (cfg : Config) (fs : FileSetup) : IO Environment := do
  let env ← match fs.srcPaths?, fs.setup? with
    | some sp, _ =>
      -- some imports are read from source (see "Imports read from source")
      let planAll : StateT ImportPlan IO Unit := fs.imports.forM fun i => do
        if ← planMod sp i.module [] then modify (·.addOlean i.module)
      let ((), plan) ← planAll.run {}
      if cfg.verbose then
        IO.eprintln s!"[src] compiled imports: {plan.oleans.toList.map (·.module)}; \
          read from source: {plan.sources.toList.map (·.1)}"
      -- `.private`: everything the modules define is visible, as for a non-`module` file
      let mut env ← importWith cfg plan.oleans <|
        importModules plan.oleans fs.opts (loadExts := true) (level := .private)
      for (m, p) in plan.sources do
        env ← replayModule cfg env m p
      pure env
    | none, some ms =>
      for d in ms.dynlibs do Lean.loadDynlib d
      importWith cfg fs.imports <|
        -- same import level as `Lean.Elab.processHeaderCore` outside the server
        importModules fs.imports fs.opts (plugins := ms.plugins) (loadExts := true)
          (level := if fs.isModule then .exported else .private) (arts := ms.importArts)
    | none, none =>
      importWith cfg fs.imports <|
        importModules fs.imports {} (loadExts := true)
          (level := if fs.isModule then .exported else .private)
  return env.setMainModule fs.mainModule

/-- An imported environment, reused for the next file with the same imports
(only in the `init` and `none` modes: elsewhere each process parses one file). -/
abbrev EnvCache := Option (Array Import × Environment)

structure FileResult where
  output  : String
  nErrors : Nat

unsafe def processFile (cfg : Config) (path : String) (sysroot? : Option System.FilePath)
    (cache : EnvCache) : IO (FileResult × EnvCache) := do
  let t0 ← IO.monoMsNow
  let input ← if path == "-" then (← IO.getStdin).readToEnd else IO.FS.readFile path
  let inputCtx := Parser.mkInputContext input path
  let (header, parserState, headerMsgs) ← Parser.parseHeader inputCtx
  let fs ← fileSetup cfg path header sysroot?
  let t1 ← IO.monoMsNow
  let env ← match cache with
    | some (imports, env) =>
      if fs.setup?.isNone && fs.srcPaths?.isNone && imports == fs.imports then pure env
      else loadEnv cfg fs
    | none => loadEnv cfg fs
  let cache := some (fs.imports, env)
  let t2 ← IO.monoMsNow
  let ctx : Ctx := { cfg, fileMap := inputCtx.fileMap }
  -- (byte offset, item); sorted by offset before printing
  let mut items : Array (Nat × SExp) := #[]
  let mut nErrors := 0
  let mut nCmds := 0
  -- header
  if let some h := convert ctx header then items := items.push (keyed header h)
  items := items ++ commentSExps ctx header
  for m in headerMsgs.toList do
    nErrors := nErrors + 1
    items := items.push (← errorSExp ctx m)
    IO.eprint (← m.toString)
  -- commands
  let mut cmdState := mkCmdState env fs.opts
  let mut pstate := parserState
  repeat
    let (cmd, ps, msgs) := parseNext inputCtx cmdState pstate
    pstate := ps
    for m in msgs.toList do
      nErrors := nErrors + 1
      items := items.push (← errorSExp ctx m)
      IO.eprint (← m.toString)
    if Parser.isTerminalCommand cmd then
      -- `eoi` (or `exit`); keep a real `#exit` in the output
      unless cmd.isOfKind ``Parser.Command.eoi do
        if let some e := convert ctx cmd then items := items.push (keyed cmd e)
        if cmd.isOfKind ``Parser.Command.import then
          -- Lean stops here as well; everything after is not processed
          nErrors := nErrors + 1
          let p := ctx.fileMap.toPosition (cmd.getPos?.getD 0)
          let msg := "invalid 'import' command, it must be used in the beginning of the file"
          IO.eprintln s!"{path}:{p.line}:{p.column}: error: {msg}"
          items := items.push (keyed cmd
            (.mk "(" ")" #[.leaf "error", .leaf s!"@{p.line}:{p.column}", .leaf (quote msg)]))
      break
    nCmds := nCmds + 1
    if let some e := convert ctx cmd then items := items.push (keyed cmd e)
    items := items ++ commentSExps ctx cmd
    if cfg.ext && affectsParser cfg.extCmds cmd then
      let before := cmdState.messages.toList.length
      cmdState ← elabCmd inputCtx cmd cmdState
      if cfg.verbose then
        for m in cmdState.messages.toList.drop before do
          IO.eprintln s!"[ext] {← m.toString}"
  let t3 ← IO.monoMsNow
  let mut out := "(module " ++ quote path
  -- stable sort by source offset (comments before the first command are
  -- stored in that command's leading trivia, errors are reported first)
  let sorted := items.mapIdx (fun i (off, e) => (off, i, e))
    |>.qsort (fun (a, i, _) (b, j, _) => a < b || (a == b && i < j))
  for (_, _, it) in sorted do
    out := out ++ "\n  " ++ render cfg it
  out := out ++ ")\n"
  let t4 ← IO.monoMsNow
  if cfg.time then
    IO.eprintln s!"[time] {path}: read+header+setup {t1-t0} ms, import {t2-t1} ms, \
      parse {t3-t2} ms ({nCmds} commands), print {t4-t3} ms"
  return ({ output := out, nErrors }, cache)
def usage : String := "usage: lean4sexp [options] FILE.lean... ('-' reads stdin)

Parses Lean 4 files with Lean's own parser and prints S-expressions.

options:
  --cst             print the full concrete syntax tree (all tokens, empty slots)
  --pos             add @line:col-line:col source ranges to every node
  --no-comments     do not emit (comment ...) entries
  --imports=MODE    environment used for parsing:
                      init (default) built-in parsers + notation from Init
                      none           built-in parsers only (fastest)
                      file           the file's own imports, found on LEAN_PATH
                                     (run via `lake env` inside the project)
  --lake[=DIR]      parse each file in its Lake project's environment, as given by
                    `lake setup-file` (imports, .olean files of all transitive
                    dependencies, plugins, Lean options). DIR is the workspace
                    root; default: found from each file's location. Checks that
                    the project's toolchain is the one this binary was built with.
                    If the file's imports are not built, they are read from
                    source instead (see --no-source); nothing is built.
  --build-deps      with --lake: let Lake build missing/outdated imports
                    (default: --no-build; unbuilt imports are read from source)
  --from-source     --lake / --imports=file: read every import outside the Lean
                    toolchain from source (only its notation/syntax/macro/open/
                    namespace commands are run), even if an up-to-date .olean exists
  --no-source       never read imports from source; fail if they are not built
  --setup=FILE      use a module setup JSON file (output of `lake setup-file`)
  --import-fallback if the imports cannot be loaded, warn and continue with the
                    built-in parsers only (default: error, exit status 2)
  --print-env       print the Lean version of this binary, the Lean installation
                    and search path it would use (and, with --lake, the project
                    of each FILE), then exit
  --no-ext          do not run in-file notation/syntax/macro/namespace/open commands
  --ext-cmd=KIND    also run in-file commands of syntax kind KIND (full name, e.g.
                    MyLib.myNotationCmd); for libraries that define their own
                    syntax-extending commands (repeatable)
  --full-names      print full node kinds (Lean.Parser.Term.app, not Term.app)
  --strict          print sequences as (list ...) instead of [...]
  --compact         one line per top-level item
  --width=N         pretty-printer line width (default 100)
  --jobs=N          parse up to N files at a time, each in its own process
                    (default 8). With --lake, --imports=file or --setup, files
                    are always parsed in separate processes; otherwise only
                    with N > 1 (default: all files in one process)
  --time            print timings to stderr
  --verbose         show messages from the in-file syntax extension commands,
                    from Lake, and the environment that is used
  -h, --help        show this help

environment: LEAN_SYSROOT, LEAN_PATH (init/file/setup modes), LEAN4SEXP_LAKE
(lake executable for --lake, default `lake`)

exit status: 0 = parsed without errors, 1 = parse errors,
             2 = usage / IO / environment error (e.g. imports cannot be loaded)"

def parseArgs : List String → Config → Except String Config
  | [], c => .ok c
  | a :: rest, c =>
    let next := parseArgs rest
    match a with
    | "--cst" => next { c with cst := true }
    | "--pos" => next { c with pos := true }
    | "--no-comments" => next { c with comments := false }
    | "--no-ext" => next { c with ext := false }
    | "--full-names" => next { c with fullNames := true }
    | "--strict" => next { c with strict := true }
    | "--compact" => next { c with compact := true }
    | "--time" => next { c with time := true }
    | "--verbose" => next { c with verbose := true }
    | "--imports=init" => next { c with imports := .init }
    | "--imports=none" => next { c with imports := .none }
    | "--imports=file" => next { c with imports := .file }
    | "--lake" => next { c with lake := some "" }
    | "--build-deps" => next { c with buildDeps := true }
    | "--from-source" => next { c with fromSource := true }
    | "--no-source" => next { c with noSource := true }
    | "--import-fallback" => next { c with fallback := true }
    | "--print-env" => next { c with printEnv := true }
    | "--quiet-notes" => next { c with quietNotes := true }
    | _ =>
      if a.startsWith "--width=" then
        match (a.drop 8).toString.toNat? with
        | some n => next { c with width := n }
        | none => .error s!"bad width: {a}"
      else if a.startsWith "--jobs=" then
        match (a.drop 7).toString.toNat? with
        | some n => if n == 0 then .error s!"bad job count: {a}" else next { c with jobs := some n }
        | none => .error s!"bad job count: {a}"
      else if a.startsWith "--lake=" then
        next { c with lake := some (a.drop 7).toString }
      else if a.startsWith "--ext-cmd=" then
        next { c with extCmds := c.extCmds.push ((a.drop 10).toString.toName) }
      else if a.startsWith "--setup=" then
        next { c with setupJson := some (a.drop 8).toString }
      else if a.startsWith "-" && a != "-" then .error s!"unknown option: {a}"
      else next { c with files := c.files.push a }

/-- `--print-env`: show what the binary would use, without parsing. -/
def printEnv (cfg : Config) : IO Unit := do
  IO.println s!"lean4sexp built with: {ownVersion}"
  for v in ["LEAN_SYSROOT", "LEAN_PATH", "LAKE", "ELAN_TOOLCHAIN", "LEAN4SEXP_LAKE"] do
    IO.println s!"  {v}={(← IO.getEnv v).getD "(unset)"}"
  try
    let sr ← findSysroot
    let gh ← sysrootGithash sr
    IO.println s!"Lean installation (LEAN_SYSROOT or `lean` on PATH): {sr}"
    IO.println s!"  githash {gh}: {if gh == Lean.githash then "matches this binary" else "DIFFERS from this binary"}"
  catch e => IO.println s!"Lean installation: not found ({e})"
  let some dir := cfg.lake
    | initSearchPath (← findSysroot) <|> pure ()
      IO.println "module search path (init/file modes):"
      for p in ← searchPathRef.get do IO.println s!"  {p}"
  for f in cfg.files do
    try
      let (file, p) ← lakeProject cfg dir f
      IO.println s!"{f}: Lake workspace {p.root}"
      IO.println s!"  toolchain {p.toolchain}, sysroot {p.sysroot}: matches this binary"
      let ms ← try lakeSetupFile cfg p file
        catch e =>
          if cfg.noSource || cfg.buildDeps then throw e
          IO.println s!"  imports not built (`lake setup-file --no-build` failed): they would be \
            read from source"
          continue
      IO.println s!"  module {ms.name}, module system: {ms.isModule}, \
        {ms.importArts.toList.length} transitive imports resolved by Lake, \
        {ms.dynlibs.size} dynlibs, {ms.plugins.size} plugins"
      IO.println s!"  options: {(toJson ms.options).compress}"
    catch e => IO.println s!"{f}: {e}"

/-- Run `exe args` with this process's stdin; returns exit code, stdout, stderr. -/
def runChild (exe : String) (args : Array String) : IO (UInt32 × String × String) := do
  let child ← IO.Process.spawn
    { cmd := exe, args, stdin := .inherit, stdout := .piped, stderr := .piped }
  let err ← IO.asTask child.stderr.readToEnd (prio := .dedicated)
  let out ← child.stdout.readToEnd
  let code ← child.wait
  return (code, out, ← IO.ofExcept err.get)

/-- Parse every file in its own worker process (this binary, given one file),
up to `--jobs` at a time, and print the results in the order of the files.

Lean never frees an imported environment within a process (`importModules`
marks it persistent), so one process that imports different modules for each
file would grow without bound (Mathlib: about 1 GB per file) and get slower
with every file. A process per file frees it, and files are parsed in
parallel. -/
def runWorkers (cfg : Config) (args : List String) : IO UInt32 := do
  let exe := (← IO.appPath).toString
  let n := cfg.files.size
  let jobs := cfg.jobs.getD 8
  -- every argument that is not a file is an option (see `parseArgs`)
  let opts := (args.filter fun a => a.startsWith "-" && a != "-").toArray
  let spawn (i : Nat) :=
    -- one-time notes are printed by the first file's worker only
    let quiet := if i == 0 then #[] else #["--quiet-notes"]
    IO.asTask (runChild exe (opts ++ quiet ++ #[cfg.files[i]!])) (prio := .dedicated)
  let mut tasks := #[]
  let mut status : UInt32 := 0
  for i in [0:n] do
    -- `--lake`: the first file's Lake calls run alone, so that Lake prepares
    -- the workspace (e.g. clones missing dependencies) only once
    let ahead := if cfg.lake.isSome && i == 0 then 1 else jobs
    while tasks.size < min n (i + ahead) do
      tasks := tasks.push (← spawn tasks.size)
    let r ← IO.wait tasks[i]!
    tasks := tasks.set! i (.pure (.error (IO.userError "done")))  -- release the output
    match r with
    | .ok (code, out, err) =>
      IO.eprint err
      IO.print out
      (← IO.getStdout).flush
      if code ≤ 2 then status := max status code
      else
        IO.eprintln s!"error: {cfg.files[i]!}: worker process failed (exit status {code})"
        status := 2
    | .error e =>
      IO.eprintln s!"error: {cfg.files[i]!}: could not run a worker process ({exe}): {e}"
      status := 2
  return status

end L4S

open L4S in
unsafe def main (args : List String) : IO UInt32 := do
  if args.contains "-h" || args.contains "--help" then
    IO.println usage; return 0
  let cfg ← match parseArgs args {} with
    | .ok c => pure c
    | .error e => IO.eprintln s!"error: {e}\n\n{usage}"; return 2
  -- --lake / --setup always use the file's real imports
  let cfg := if cfg.lake.isSome || cfg.setupJson.isSome then { cfg with imports := .file } else cfg
  if cfg.printEnv then
    printEnv cfg; return 0
  if cfg.files.isEmpty then
    IO.eprintln usage; return 2
  if cfg.files.size > 1 && (cfg.imports == .file || cfg.jobs.any (· > 1)) then
    return ← runWorkers cfg args
  -- init/file/setup modes: Init (and LEAN_PATH entries) from the Lean
  -- installation, which must be the one this binary was built with.
  -- --lake: the sysroot of each file's project is checked in `openProject`.
  let mut sysroot? := none
  if cfg.imports != .none && cfg.lake.isNone then
    try
      let sr ← resolveSysroot cfg
      initSearchPath sr
      sysroot? := some sr
    catch e =>
      IO.eprintln s!"error: {e}"
      unless cfg.fallback do return 2
  let mut cache : EnvCache := none
  let mut status : UInt32 := 0
  for f in cfg.files do
    try
      let (r, c) ← processFile cfg f sysroot? cache
      cache := c
      IO.print r.output
      (← IO.getStdout).flush
      if r.nErrors > 0 then status := max status 1
    catch e =>
      IO.eprintln s!"error: {f}: {e}"
      status := 2
  return status
