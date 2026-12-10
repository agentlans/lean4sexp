def m : IO Unit := do
  let x ← pure 1
  IO.println s!"x = {x}"
