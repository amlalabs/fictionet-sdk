import Lean

/-! # Forward chaining over a counted run's facts

`held_forward [r₁, …]`: for each named rule `rᵢ : ∀ …, A → B₁ → … → C` and
each hypothesis `h : A` (the rule's first premise, a step's run), close the
other premises `Bⱼ` with hypotheses and add `C`; repeated until nothing new is
added (at most eight rounds). A host bound reads the state its steps leave
this way: `RowsHeld` of each table an arrival writes, `P` of each row it
reads. Only the rule's own metavariables are assigned. -/

open Lean Meta Elab Tactic

namespace TcpWork

/-- The rule `rule` with its first proposition premise `h` and the others
closed by hypotheses; `none` when it does not apply. -/
def forwardWith (rule : Expr) (h : LocalDecl) (hyps : Array LocalDecl) :
    MetaM (Option Expr) :=
  withNewMCtxDepth do
    let ty ← inferType rule
    let (ms, _, _) ← forallMetaTelescopeReducing ty
    let mut props : Array Expr := #[]
    for m in ms do
      if ← isProp (← inferType m) then props := props.push m
    let some p0 := props[0]? | return none
    unless ← isDefEq (← inferType p0) h.type do return none
    p0.mvarId!.assign (mkFVar h.fvarId)
    for p in props[1:] do
      if ← p.mvarId!.isAssigned then continue
      let pty ← instantiateMVars (← inferType p)
      let mut found := false
      for d in hyps do
        if ← isDefEq pty d.type then
          p.mvarId!.assign (mkFVar d.fvarId)
          found := true
          break
      unless found do return none
    let pf ← instantiateMVars (mkAppN rule ms)
    if pf.hasExprMVar then return none
    return some pf

elab "held_forward " "[" rs:ident,* "]" : tactic => withMainContext do
  let mut g ← getMainGoal
  for _ in [0:8] do
    let mut added := false
    let (rules, hyps) ← g.withContext do
      let rules ← rs.getElems.mapM fun r => do
        let d ← getLocalDeclFromUserName r.getId
        pure (mkFVar d.fvarId)
      let hyps := ((← getLCtx).decls.toList.filterMap id).filter (!·.isImplementationDetail)
      pure (rules, hyps.toArray)
    let mut known : Array Expr := ← g.withContext (hyps.mapM fun d => instantiateMVars d.type)
    for rule in rules do
      for h in hyps do
        let some pf ← g.withContext (forwardWith rule h hyps) | continue
        let pty ← g.withContext (do instantiateMVars (← inferType pf))
        let dup ← g.withContext (known.anyM fun t => withReducible (isDefEq t pty))
        if dup then continue
        let (_, g') ← (← g.assert `held pty pf).intro1P
        g := g'
        known := known.push pty
        added := true
    unless added do break
  replaceMainGoal [g]

end TcpWork
