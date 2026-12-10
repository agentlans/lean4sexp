import MathlibUser.Basic

-- notation3 defined in another module of this package
theorem MathlibUser.sumTo_eq : MathlibUser.sumTo 4 = ∑' i ≤ₘ 4, i := rfl
