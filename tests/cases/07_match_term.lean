def g (o : Option Nat) : Nat :=
  match o with
  | some n => n
  | none => 0
