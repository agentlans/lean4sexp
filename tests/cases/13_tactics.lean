example (a b : Nat) (h : a = b) : b = a := by
  rw [← h]
  simp only [Nat.add_comm] at *
