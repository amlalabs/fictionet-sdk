import Lean

/-! Meta code in hand-written Lean that can raise a limit with no
`set_option` in sight: `run_cmd`, `run_elab`, `run_meta`, and any elaborator,
helper or `#eval` naming a function that changes the options or the scope.
This file must fail to build, with one error for each. -/

open Lean Elab Command

run_cmd modifyScope id
-- error: raised limit: run_cmd in hand-written Lean; make the proof smaller instead of raising the limit
-- error: raised limit: Lean.Elab.Command.modifyScope in hand-written Lean; make the proof smaller instead of raising the limit

run_elab pure ()
-- error: raised limit: run_elab in hand-written Lean; make the proof smaller instead of raising the limit

run_meta pure ()
-- error: raised limit: run_meta in hand-written Lean; make the proof smaller instead of raising the limit

def raise : CommandElabM Unit := withScope id (pure ())
-- error: raised limit: Lean.Elab.Command.withScope in hand-written Lean; make the proof smaller instead of raising the limit

elab "raise_limits" : command => raise

elab "big" : tactic => do
  withOptions (fun o => Lean.Options.set o `maxHeartbeats (0 : Nat)) (Tactic.evalTactic (← `(tactic| trivial)))
-- error: raised limit: Lean.MonadWithOptions.withOptions in hand-written Lean; make the proof smaller instead of raising the limit
-- error: raised limit: Lean.Options.set in hand-written Lean; make the proof smaller instead of raising the limit

def fresh : CoreM Unit := withReader (fun c => { c with maxHeartbeats := 0 }) (pure ())
-- error: raised limit: Lean.Core.Context.Cold.maxHeartbeats in hand-written Lean; make the proof smaller instead of raising the limit

#eval show CommandElabM Unit from modifyScope id
-- error: raised limit: Lean.Elab.Command.modifyScope in hand-written Lean; make the proof smaller instead of raising the limit

def reset : IO Unit := IO.setNumHeartbeats 0
-- error: raised limit: IO.setNumHeartbeats in hand-written Lean; make the proof smaller instead of raising the limit

structure Steps where
  config : Meta.Simp.Config := {}

def unbounded (s : Steps) : Steps := { s with config.maxSteps := 0 }
-- error: raised limit: Lean.Meta.Simp.Config.maxSteps in hand-written Lean; make the proof smaller instead of raising the limit

macro "bigger" : tactic => `(tactic| set_option maxHeartbeats 0 in trivial)
-- error: raised limit: maxHeartbeats in hand-written Lean; make the proof smaller instead of raising the limit

elab "fine" : tactic => do Tactic.evalTactic (← `(tactic| trivial))

theorem one : True := by fine
