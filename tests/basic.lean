import Init
/-! Module doc: a small test file. -/

namespace Demo

-- a line comment
/-- Doc comment for `double`. -/
def double (n : Nat) : Nat := n + n

theorem double_eq {n : Nat} : double n = 2 * n := by
  unfold double
  omega

inductive Tree (α : Type) where
  | leaf : Tree α
  | node : Tree α → α → Tree α → Tree α
  deriving Repr

def Tree.size {α} : Tree α → Nat
  | .leaf => 0
  | .node l _ r => l.size + 1 + r.size

def sum (xs : List Nat) : Nat :=
  xs.foldl (fun acc x => acc + x) 0

example : (fun (x : Nat) => x * 2) 3 = 6 := rfl

/- block /- nested -/ comment -/
structure Point where
  x : Int
  y : Int := 0

instance : Add Point := ⟨fun p q => { x := p.x + q.x, y := p.y + q.y }⟩

def classify (n : Nat) : String :=
  match n with
  | 0 => "zero"
  | n + 1 => if n < 10 then s!"small {n}" else "big"

infixl:65 " +++ " => fun a b => a ++ b ++ a
#eval [1, 2] +++ [3]

notation "‖" x "‖" => Int.natAbs x
example : ‖(-3 : Int)‖ = 3 := by decide

theorem and_swap (p q : Prop) (h : p ∧ q) : q ∧ p := by
  obtain ⟨hp, hq⟩ := h
  constructor
  · exact hq
  · exact hp

theorem t2 (a b : Nat) (h : a = b) : b = a := by
  rw [← h]

def withDo (xs : Array Nat) : IO Unit := do
  for x in xs do
    if x > 2 then
      IO.println s!"{x}"
  let mut s := 0
  s := s + 1
  return ()

end Demo
