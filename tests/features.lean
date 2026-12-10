universe u v

section Basics
variable {α : Type u} [Inhabited α] (xs : List α)

/-- A class with a default method. -/
class Shape (σ : Type) where
  area : σ → Float
  name : σ → String := fun _ => "shape"

structure Point3 extends Prod Nat Nat where
  z : Nat
deriving Repr, BEq

@[simp, inline] private def head! : List α → α
  | [] => default
  | x :: _ => x

open Nat in
theorem succ_pos' (n : Nat) : 0 < succ n := Nat.succ_pos n

set_option maxRecDepth 1000 in
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n
termination_by n => n

mutual
  def isEven : Nat → Bool
    | 0 => true
    | n + 1 => isOdd n
  def isOdd : Nat → Bool
    | 0 => false
    | n + 1 => isEven n
end

def swap : α × β → β × α := fun ⟨a, b⟩ => (b, a)

def f (x : Nat) : Nat :=
  let y := x * 2
  have h : y = x * 2 := rfl
  y + go x
where
  go (n : Nat) : Nat := n

example (a b c : Nat) (h₁ : a = b) (h₂ : b = c) : a = c :=
  calc a = b := h₁
    _ = c := h₂

theorem forall_ex : ∀ n : Nat, ∃ m, m > n := fun n => ⟨n + 1, Nat.lt_succ_self n⟩

theorem induct (n : Nat) : n + 0 = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [Nat.add_zero] at *

example (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  refine ⟨?_, ?_⟩ <;> first | exact hp | exact hq

#check @List.map
#print axioms induct
end Basics

declare_syntax_cat color
syntax "red" : color
syntax "blue" : color
syntax "paint! " color : term
macro_rules
  | `(paint! red) => `("R")
  | `(paint! blue) => `("B")
#eval paint! blue

macro "twice! " t:term : term => `($t + $t)
example : (twice! 2) = 4 := rfl

namespace Scoped
scoped infixr:67 " ::: " => List.cons
example : 1 ::: [2] = [1, 2] := rfl
end Scoped
open Scoped in
example : 1 ::: [] = [1] := rfl

def chars := ['a', '\n'] ++ "x".toList
def sci : Float := 1.5e3
def nm : Lean.Name := `Foo.bar
def anon := (·.1) (3, 4)
