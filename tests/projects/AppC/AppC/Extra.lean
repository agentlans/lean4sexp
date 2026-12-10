import AppC.Main

-- notation from a module of the same package
theorem AppC.extra : 2 ⊠ 3 = 6 := rfl

example : AppC.f 0 = 8 := by decide
