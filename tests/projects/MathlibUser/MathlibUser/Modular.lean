module

public import Mathlib.Topology.Order.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! A file that uses Lean's module system (`module`, `public import`), like
Mathlib itself. A private `import` still provides its notation to this file. -/

open Topology

public section

theorem MathlibUser.nhds_le {X : Type} [TopologicalSpace X] (s : Set X) (x : X) : 𝓝[s] x ≤ 𝓝 x :=
  nhdsWithin_le_nhds

noncomputable def MathlibUser.half (x : ℝ) : ℝ := x / 2

def MathlibUser.sq (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, (2 * i + 1)

end
