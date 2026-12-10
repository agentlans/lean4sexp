import Lean
open Lean Parser

namespace LibA
def boxPlus (a b : Nat) : Nat := a + b
end LibA

/-- A new infix operator. -/
infixl:65 " ⊞ " => LibA.boxPlus

/-- A new syntax category with a term-level entry point. -/
declare_syntax_cat color
syntax "red" : color
syntax "blue" : color
syntax "paint! " color : term
macro_rules
  | `(paint! red) => `(1)
  | `(paint! blue) => `(2)

namespace LibA
/-- Scoped notation: only active after `open LibA`. -/
scoped notation "⟪" x "⟫" => x + 1
end LibA

/-- A term parser defined by an ordinary declaration. Registering it needs the
interpreter (it is evaluated when an importer loads this module). -/
@[term_parser] def LibA.tripleBang := leading_parser "!!! " >> termParser maxPrec
