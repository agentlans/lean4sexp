-- Application: Lean-DSL lakefile, depends only on LibB. LibA (path) and
-- batteries (git) are transitive dependencies.
import Lake
open Lake DSL

package AppC where
  leanOptions := #[⟨`autoImplicit, false⟩]

require LibB from "../LibB"

@[default_target]
lean_lib AppC
