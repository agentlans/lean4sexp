import Lean

/-- An option registered through an `initialize` declaration. -/
register_option libA.verbose : Bool := {
  defValue := false
  descr := "an option defined by LibA"
}
