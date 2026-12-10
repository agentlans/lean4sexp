import LibB

/-! Uses syntax from a direct dependency (LibB), from transitive ones (LibA,
batteries) and a parser that LibA registers through `@[term_parser]`. -/

open LibA in
def AppC.f (x : Nat) : Nat := ⟪x⟫ ⊞ ‖x‖₂ + paint! red + (!!! 2)

infixr:70 " ⊠ " => Nat.mul

#print opaques AppC.f

set_option libA.verbose true in
def AppC.g : Nat := 2 ⊠ 3
