import LibA.Notation

-- uses the parser registered by `@[term_parser]` in the imported module
macro_rules
  | `(!!! $x) => `($x * 3)

example : (!!! 2) = 6 := rfl
