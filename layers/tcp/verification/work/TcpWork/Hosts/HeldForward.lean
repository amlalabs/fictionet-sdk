import Lean
import CoreProofs.Lemmas.CountedBound

/-! # Forward chaining over a counted run's facts

`held_forward [r₁, …]`: for each named rule `rᵢ : ∀ …, A → B₁ → … → C` and
each hypothesis `h : A` (the rule's first premise, a step's run), close the
other premises `Bⱼ` with hypotheses and add `C`; repeated until nothing new is
added (at most eight rounds). A host bound reads the state its steps leave
this way: `RowsHeld` of each table an arrival writes, `P` of each row it
reads. Only the rule's own metavariables are assigned. A goal that is a
comparison is left as it is: its facts are the counts' (`bound_prep`). -/

open Lean Meta Elab Tactic

namespace TcpWork

/-- What a premise is about: for `x = y`, the function `x` applies (the twin
a run runs, through `C.run`); else the proposition's own head. -/
partial def factKey (e : Expr) : Option Name :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``Eq 3 then
    let lhs := (e.getArg! 1).cleanupAnnotations
    let lhs := if lhs.getAppFn.constName? == some `Counted.C.run && lhs.getAppNumArgs ≥ 2 then
      lhs.getArg! 1 else lhs
    lhs.getAppFn.constName?
  else e.getAppFn.constName?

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
    let p0ty ← instantiateMVars (← inferType p0)
    let hty ← instantiateMVars h.type
    unless factKey p0ty == factKey hty && (factKey p0ty).isSome do return none
    unless ← isDefEq p0ty hty do return none
    p0.mvarId!.assign (mkFVar h.fvarId)
    for p in props[1:] do
      if ← p.mvarId!.isAssigned then continue
      let pty ← instantiateMVars (← inferType p)
      let key := factKey pty
      let mut found := false
      for d in hyps do
        if key.isSome && factKey (← instantiateMVars d.type) != key then continue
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
  let tgt ← instantiateMVars (← g.getType)
  if tgt.isAppOfArity ``LE.le 4 || tgt.isAppOfArity ``LT.lt 4 then return
  for _ in [0:8] do
    let mut added := false
    let (rules, hyps) ← g.withContext do
      let rules ← rs.getElems.mapM fun r => do
        let d ← getLocalDeclFromUserName r.getId
        pure (mkFVar d.fvarId)
      let hyps := ((← getLCtx).decls.toList.filterMap id).filter (!·.isImplementationDetail)
      let hyps ← hyps.filterM fun d => isProp d.type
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

/-- `bound_bind_match` only for a match on an `Option` of a machine integer (a
place, such as the listener a TIME-WAIT hand-off names): the table the step
writes back is then known in each branch. -/
elab "bound_bind_match_option" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  unless tgt.isAppOfArity ``Counted.Bounded 3 do throwError "not a bound"
  let t := tgt.getArg! 1
  if (← instantiateMVars (tgt.getArg! 2)).isMVar then throwError "an open bound"
  let m ← if t.isAppOfArity ``Counted.C.bind 4 then pure (t.getArg! 2)
    else if t.isAppOfArity ``Bind.bind 6 then pure (t.getArg! 4)
    else throwError "not a bind"
  let some info := isMatcherAppCore? (← getEnv) m | throwError "not a match"
  let d := m.getAppArgs[info.getFirstDiscrPos]!
  unless d.isFVar do throwError "not on a variable"
  let dty ← whnfR (← inferType d)
  unless dty.isAppOf ``Option do throwError "not an option"
  unless (← whnfR (dty.getArg! 0)).isAppOf ``Aeneas.Std.UScalar do throwError "not a place"
  evalTactic (← `(tactic| bound_bind_match))

/-- `bound_walk`, casing first on the `Option` variable a bound `match` reads. -/
elab "bound_walk_option" : tactic => do
  let mut todo ← getGoals
  let mut stuck : Array MVarId := #[]
  while true do
    match todo with
    | [] => break
    | g :: rest =>
      if ← g.isAssigned then
        todo := rest
        continue
      setGoals [g]
      let s ← saveState
      try
        evalTactic (← `(tactic| first | bound_bind_match_option | bound_step))
        todo := (← getGoals) ++ rest
      catch _ =>
        s.restore
        stuck := stuck.push g
        todo := rest
  setGoals stuck.toList

/-- `bound_bind_match` only for a match on an `Option` variable (the row a
step reads back, the listener a hand-off names): the rest of the twin then
sees which it was. -/
elab "bound_bind_match_some" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  unless tgt.isAppOfArity ``Counted.Bounded 3 do throwError "not a bound"
  let t := tgt.getArg! 1
  if (← instantiateMVars (tgt.getArg! 2)).isMVar then throwError "an open bound"
  let m ← if t.isAppOfArity ``Counted.C.bind 4 then pure (t.getArg! 2)
    else if t.isAppOfArity ``Bind.bind 6 then pure (t.getArg! 4)
    else throwError "not a bind"
  let some info := isMatcherAppCore? (← getEnv) m | throwError "not a match"
  let d := m.getAppArgs[info.getFirstDiscrPos]!
  unless d.isFVar do throwError "not on a variable"
  unless (← whnfR (← inferType d)).isAppOf ``Option do throwError "not an option"
  evalTactic (← `(tactic| bound_bind_match))

/-- `bound_walk`, casing first on the `Option` variable a bound `match` reads. -/
elab "bound_walk_some" : tactic => do
  let mut todo ← getGoals
  let mut stuck : Array MVarId := #[]
  while true do
    match todo with
    | [] => break
    | g :: rest =>
      if ← g.isAssigned then
        todo := rest
        continue
      setGoals [g]
      let s ← saveState
      try
        evalTactic (← `(tactic| first | bound_bind_match_some | bound_step))
        todo := (← getGoals) ++ rest
      catch _ =>
        s.restore
        stuck := stuck.push g
        todo := rest
  setGoals stuck.toList

/-- In a goal the walk left, take apart the run of a `match` on an `Option`
variable (`(match d with …).run = ok r`): case on `d`, walk the run in each
case, and read what the `pure` that ends it answered. -/
elab "held_split_runs" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  if tgt.isAppOfArity ``LE.le 4 || tgt.isAppOfArity ``LT.lt 4 then throwError "a comparison"
  let env ← getEnv
  let some (h, d) ← g.withContext do
      for decl in (← getLCtx) do
        if decl.isImplementationDetail then continue
        let ty := (← instantiateMVars decl.type).cleanupAnnotations
        let some (_, lhs, _) := ty.eq? | continue
        unless lhs.isAppOfArity ``Counted.C.run 2 do continue
        let m := lhs.getArg! 1
        let some info := isMatcherAppCore? env m | continue
        let d := m.getAppArgs[info.getFirstDiscrPos]!
        unless d.isFVar do continue
        unless (← whnfR (← inferType d)).isAppOf ``Option do continue
        return some (decl.fvarId, d.fvarId!)
      return none
    | throwError "held_split_runs: no run of a match on an option"
  let g ← g.rename h `hsplit
  let g ← g.rename d `dsplit
  setGoals [g]
  let ds := mkIdent `dsplit
  evalTactic (← `(tactic| (rcases $ds:ident with _ | _ <;> (try dsimp only at *))))

/-- Walk one run whose action is a `pure`, a bind or a `match` (not a step's
own call), and read what its `pure` answered. -/
elab "walk_one_run" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  if tgt.isAppOfArity ``LE.le 4 || tgt.isAppOfArity ``LT.lt 4 then throwError "a comparison"
  let env ← getEnv
  let some h ← g.withContext do
      for decl in (← getLCtx) do
        if decl.isImplementationDetail then continue
        let ty := (← instantiateMVars decl.type).cleanupAnnotations
        let some (_, lhs, _) := ty.eq? | continue
        unless lhs.isAppOfArity ``Counted.C.run 2 do continue
        let m := (lhs.getArg! 1).cleanupAnnotations
        let f := m.getAppFn
        if f.isConstOf ``Counted.C.pure || f.isConstOf ``Counted.C.bind ||
            f.isConstOf ``Bind.bind || f.isConstOf ``Pure.pure ||
            (isMatcherAppCore? env m).isSome || m.isAppOf ``ite then
          return some decl.fvarId
      return none
    | throwError "walk_one_run: none"
  let g ← g.rename h `hwalk
  setGoals [g]
  let hw := mkIdent `hwalk
  evalTactic (← `(tactic| (run_walk $hw:ident; all_goals (first
    | (obtain ⟨hy, -⟩ := Counted.run_pure_ok $hw:ident; clear $hw:ident; (try cases hy))
    | clear $hw:ident))))

end TcpWork
