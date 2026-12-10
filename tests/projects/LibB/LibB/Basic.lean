import LibA
import Batteries.Tactic.PrintOpaques

/-- Adds a number to itself with *LibA's* operator. -/
def LibB.twice (n : Nat) : Nat := n ⊞ n

/-- Postfix-style notation defined by LibB. -/
notation:max "‖" x "‖₂" => LibB.twice x

/-- Uses LibA's syntax category. -/
def LibB.code : Nat := paint! blue

-- a command defined by batteries
#print opaques LibB.code
