import Lean
open Lean Elab Command

syntax (name := hello) "#hello " ident : command

@[command_elab hello] def elabHello : CommandElab := fun stx => do
  logInfo m!"hello {stx[1].getId}"

#hello world

elab "#count_consts" : command => do
  let n := (← getEnv).constants.fold (fun n _ _ => n + 1) 0
  logInfo m!"{n}"

def q : MetaM Unit := do
  let e ← `(term| 1 + 2)
  logInfo m!"{e}"
