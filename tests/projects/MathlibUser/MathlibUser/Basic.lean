import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.Order.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

/-! Mathlib notation: big operators, norms, `↦`, filters, scoped topology
notation, and a Mathlib tactic. -/

open Finset Filter Topology

def MathlibUser.sumTo (n : ℕ) : ℕ := ∑ i ∈ range n, i

example (x : ℝ) : 0 ≤ ‖x‖ := norm_nonneg x

example : (fun x : ℝ ↦ x + 1) 1 = 2 := by norm_num

example (f : ℕ → ℝ) (h : ∀ᶠ n in atTop, 0 < f n) : ∀ᶠ n in atTop, 0 ≤ f n :=
  h.mono fun _ hn ↦ hn.le

example (s : Set ℝ) (x : ℝ) : 𝓝[s] x ≤ 𝓝 x := nhdsWithin_le_nhds

example (a : ℝ) : 0 < a ^ 2 + 1 := by positivity

/-- Notation defined with Mathlib's `notation3` command. -/
notation3 "∑' "(...)" ≤ₘ "n", "r:(scoped f => Finset.sum (Finset.range n) f) => r

-- uses the `notation3` from the line above
example : (∑' i ≤ₘ 3, i) = 3 := by decide
