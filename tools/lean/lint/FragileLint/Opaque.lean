import FragileLint.Resolve

/-!
Whether a goal closed by evaluation (`rfl`, `Eq.refl`, `decide`, ...) needs a
translated function's body: it does when it no longer closes with every
translated function kept opaque. `{ t with wake := seq.FAR }.wake = seq.FAR`
closes without unfolding `seq.FAR` (and holds whatever its value), so it is
not fragile; `double 2 = 4` needs `double`'s body.
-/

open Lean Meta

namespace FragileLint

/-- Whether `goal` closes by evaluation while no translated function is
unfolded. -/
def closesOpaque (goal : Expr) : MetaM Bool := do
  let env ← getEnv
  withCanUnfoldPred (fun cfg info =>
      if translatedFunction env info.name then pure false else canUnfoldDefault cfg info) do
    let goal ← instantiateMVars goal
    match goal.consumeMData.eq? with
    | some (_, a, b) => isDefEq a b
    | none =>
      match goal.consumeMData.iff? with
      | some (a, b) => isDefEq a b
      | none =>
        match goal.consumeMData.heq? with
        | some (_, a, _, b) => isDefEq a b
        | none => return (← whnfD (← mkDecide goal)).isConstOf ``true

/-- Runs `closesOpaque` where a goal lives; `false` when it cannot run (the
site is then refused, as before). -/
def safely (run : IO Bool) : IO Bool := do
  try run catch _ => pure false

end FragileLint
