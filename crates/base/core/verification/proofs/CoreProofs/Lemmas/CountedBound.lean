module

public import CoreProofs.Lemmas.CountedBound.Core

@[expose] public section

open Aeneas Aeneas.Std Result

namespace Counted

/-! ## The walk -/

open Lean Meta Elab Tactic

/-- The goals left that are propositions: the bounds' metavariables are
assigned by the walk, not proved. -/
meta def propGoals (gs : List MVarId) : MetaM (List MVarId) :=
  gs.filterM fun g => do
    if ← g.isAssigned then return false
    isProp (← g.getType)

/-- Beta-reduce the goal everywhere. -/
meta def betaGoal (g : MVarId) : MetaM MVarId := g.withContext do
  let e ← Core.betaReduce (← instantiateMVars (← g.getType))
  g.replaceTargetDefEq e

/-- The parts of a goal `Bounded t K`. -/
meta def boundedParts? (e : Expr) : Option (Expr × Expr) :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``Counted.Bounded 3 then some (e.getArg! 1, e.getArg! 2) else none

/-- Whether the goal's bound is still to be built (a metavariable). -/
meta def boundIsOpen (K : Expr) : MetaM Bool := do
  let K ← instantiateMVars K
  if !K.isMVar then return false
  return (← K.mvarId!.getKind).isNatural

/-- `K_i ≤ max K₁ (max K₂ (… Kₙ))`, for the `i`-th of `ks`. -/
meta partial def leMaxChain (ks : List Expr) (i : Nat) : MetaM Expr := do
  match ks with
  | [] => throwError "leMaxChain: no bounds"
  | [k] => mkAppM ``Nat.le_refl #[k]
  | k :: rest =>
    let r ← maxChain rest
    if i == 0 then mkAppM ``Nat.le_max_left #[k, r]
    else
      let inner ← leMaxChain rest (i - 1)
      mkAppM ``Nat.le_trans #[inner, ← mkAppM ``Nat.le_max_right #[k, r]]
where
  maxChain : List Expr → MetaM Expr
    | [] => return mkNatLit 0
    | [k] => return k
    | k :: rest => do mkAppM ``Max.max #[k, ← maxChain rest]

/-- `max K₁ (max K₂ (… Kₙ))`. -/
meta def maxOf (ks : List Expr) : MetaM Expr := leMaxChain.maxChain ks

/-- Split the main goal with `split`, and when its bound is open give each
branch a bound of its own, the bound of the whole being their `max`. -/
meta def boundBranches (g : MVarId) (drop : Array FVarId) (split : TacticM Unit) :
    TacticM Unit := do
  let tgt ← instantiateMVars (← g.getType)
  let some (_, K) := boundedParts? tgt | throwError "not a Bounded goal"
  let isOpen ← boundIsOpen K
  let rest := (← getGoals).drop 1
  -- The context the branches' bounds live in: the goal's, without what the
  -- split takes apart, so that a bound cannot read it (and the split does
  -- not abstract the bounds over it).
  let (lctx, insts) ← g.withContext do
    let mut lctx ← getLCtx
    let mut gone := drop
    for d in (← getLCtx) do
      if gone.contains d.fvarId then
        lctx := lctx.erase d.fvarId
      else if (← instantiateMVars d.type).hasAnyFVar (gone.contains ·) then
        gone := gone.push d.fvarId
        lctx := lctx.erase d.fvarId
    return (lctx, ← getLocalInstances)
  let J? ← if isOpen then do
      let J ← mkFreshExprMVarAt lctx insts (mkConst ``Nat)
      K.mvarId!.assign J
      pure (some J)
    else pure none
  setGoals [g]
  split
  let gs ← getGoals
  let some J := J? | setGoals (gs ++ rest); return
  -- One bound per branch; the whole's is their `max`.
  let ks ← gs.mapM fun _ => mkFreshExprMVarAt lctx insts (mkConst ``Nat)
  J.mvarId!.assign (← maxOf ks)
  let mut out := []
  for (b, i) in gs.zipIdx do
    let bty := (← instantiateMVars (← b.getType)).cleanupAnnotations
    let some (t, K') := boundedParts? bty
      | out := out ++ [b]; continue
    let k := ks[i]!
    let α := bty.getArg! 0
    let lvls := bty.getAppFn.constLevels!
    let hb ← b.withContext <| mkFreshExprSyntheticOpaqueMVar
      (mkAppN (mkConst ``Counted.Bounded lvls) #[α, t, k])
    let le ← b.withContext <| leMaxChain ks i
    b.assign (mkAppN (mkConst ``Counted.Bounded.mono lvls) #[α, t, k, K', hb, le])
    out := out ++ [hb.mvarId!]
  setGoals (out ++ rest)

/-- Case on the first `match` (or pattern `let`) of the twin in the goal. -/
elab "bound_cases" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let some (t, _) := boundedParts? tgt | throwError "bound_cases: not a Bounded goal"
  let env ← getEnv
  let isUncurry (e : Expr) : Bool :=
    e.isAppOfArity ``Function.uncurry 5 || e.isAppOfArity ``Aeneas.Std.uncurry 5
  let some m := t.find? (fun e =>
      if isUncurry e then !e.getAppArgs[4]!.hasLooseBVars else
      match isMatcherAppCore? env e with
      | some info => !(e.getAppArgs[info.getFirstDiscrPos]?.getD e).hasLooseBVars
      | none => false)
    | throwError "bound_cases: no match in the twin"
  let d := if isUncurry m then m.getAppArgs[4]! else
    match isMatcherAppCore? env m with
    | some info => m.getAppArgs[info.getFirstDiscrPos]!
    | none => m
  let drop := if d.isFVar then #[d.fvarId!] else #[]
  let byCases : TacticM Unit := do
    let g ← getMainGoal
    let (fv, g) ← if d.isFVar then pure (d.fvarId!, g) else do
      let (fvs, g') ← g.generalize #[{ expr := d, xName? := `d }]
      pure (fvs[0]!, g')
    let subgoals ← g.cases fv
    let mut out := []
    for sg in subgoals.toList do
      setGoals [sg.mvarId]
      try evalTactic (← `(tactic| simp only [Aeneas.Std.uncurry_apply_pair,
        Function.uncurry_apply_pair])) catch _ => pure ()
      try evalTactic (← `(tactic| dsimp only)) catch _ => pure ()
      out := out ++ (← getGoals)
    setGoals out
  -- A match on a number's literals is split, not cased (casing a scalar
  -- leaves its bit vector, and the match on it, to unfold; casing a `Nat`
  -- leaves the match on its successor, without end).
  let dty ← whnfR (← instantiateMVars (← inferType d))
  if dty.isAppOf ``Aeneas.Std.UScalar || dty.isAppOf ``Aeneas.Std.IScalar || dty.isConstOf ``Nat then
    boundBranches g drop (evalTactic (← `(tactic| split)))
    return
  let s ← saveState
  try
    boundBranches g drop byCases
    -- A match on literals that casing leaves unreduced is split instead.
    for g' in (← getGoals) do
      let ty ← instantiateMVars (← g'.getType)
      if let some (t', _) := boundedParts? ty then
        if (t'.find? (fun e => e == m)).isSome then throwError "unreduced"
  catch _ =>
    s.restore
    boundBranches g drop (evalTactic (← `(tactic| split)))

/-- An `if` of the twin: the larger bound of the two branches when the bound
is open, the same bound in each branch when it is given. -/
elab "bound_ite" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let some (t, K) := boundedParts? tgt | throwError "bound_ite: not a Bounded goal"
  unless t.isAppOfArity ``ite 5 || t.isAppOfArity ``dite 5 do throwError "bound_ite: not an if"
  let isOpen ← boundIsOpen K
  let lem := match t.isAppOfArity ``ite 5, isOpen with
    | true, true => ``Counted.Bounded.ite
    | true, false => ``Counted.Bounded.ite_same
    | false, true => ``Counted.Bounded.dite
    | false, false => ``Counted.Bounded.dite_same
  let gs ← propGoals (← g.apply (← mkConstWithFreshMVarLevels lem))
  let mut out := []
  for g' in gs do
    if (← instantiateMVars (← g'.getType)).isForall then
      let (_, g'') ← g'.intro1
      out := out ++ [g'']
    else
      out := out ++ [g']
  replaceMainGoal out

/-- A bind of the twin. A lifted action or a callback whose result a
hypothesis `m = ok v` gives is run with that result; any other is bound for
every result. -/
elab "bound_bind" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let some (t, K) := boundedParts? tgt | throwError "bound_bind: not a Bounded goal"
  let m ← if t.isAppOfArity ``C.bind 4 then pure (t.getArg! 2)
    else if t.isAppOfArity ``Bind.bind 6 then pure (t.getArg! 4)
    else throwError "bound_bind: not a bind"
  let isOpen ← boundIsOpen K
  -- The action's kind, and the action a hypothesis `x = ok v` may know.
  let kind : Option (String × Expr) :=
    if m.isAppOfArity ``Counted.lift 2 then some ("lift", m.getArg! 1)
    else if m.isAppOfArity ``MonadLift.monadLift 5 then some ("monadLift", m.getArg! 4)
    else if m.isAppOfArity ``MonadLiftT.monadLift 5 then some ("liftT", m.getArg! 4)
    else if m.isAppOfArity ``liftM 5 then some ("liftM", m.getArg! 4)
    else if m.isAppOfArity ``Counted.storage 2 then some ("storage", m.getArg! 1)
    else if m.isConstOf ``Counted.tick || m.isAppOfArity ``Counted.tick 0 then
      some ("tick", m)
    else none
  -- Apply `lem`, closing its first premise with `hyp` if given, and enter the
  -- rest (introducing what it binds).
  let run (lem : Name) (hyp : Option Expr) : TacticM Unit := do
    let mut gs ← propGoals (← g.apply (← mkConstWithFreshMVarLevels lem))
    if let some h := hyp then
      let some hgoal := gs.head? | throwError "no premise"
      unless ← isDefEq (mkMVar hgoal) h do throwError "not this hypothesis"
      gs ← propGoals gs.tail
    let mut out := []
    for g' in gs do
      let mut g' := g'
      while (← instantiateMVars (← g'.getType)).isForall do
        let (_, g'') ← g'.intro1
        g' := g''
      out := out ++ [← liftMetaM (betaGoal g')]
    replaceMainGoal out
  if let some (k, x) := kind then
    -- A known result.
    let knownLem? := match k, isOpen with
      | "lift", _ => some ``Counted.Bounded.lift_known
      | "monadLift", _ => some ``Counted.Bounded.monadLift_known
      | "liftT", _ => some ``Counted.Bounded.liftT_known
      | "liftM", _ => some ``Counted.Bounded.liftT_known
      | "storage", true => some ``Counted.Bounded.storage_known
      | "storage", false => some ``Counted.Bounded.storage_known_sub
      | _, _ => none
    if let some lem := knownLem? then
      for d in (← getLCtx) do
        if d.isImplementationDetail then continue
        let ty ← instantiateMVars d.type
        let some (_, lhs, rhs) := ty.eq? | continue
        unless rhs.isAppOfArity ``Aeneas.Std.Result.ok 2 do continue
        unless lhs.getAppFn == x.getAppFn do continue
        unless ← withReducible (isDefEq lhs x) do continue
        let s ← saveState
        try
          run lem (some (mkFVar d.fvarId))
          return
        catch _ => s.restore
    -- Any result.
    let lem := match k, isOpen with
      | "lift", _ => ``Counted.Bounded.bind_lift
      | "monadLift", _ => ``Counted.Bounded.bind_monadLift
      | "liftT", _ => ``Counted.Bounded.bind_liftT
      | "liftM", _ => ``Counted.Bounded.bind_liftT
      | "storage", true => ``Counted.Bounded.bind_storage
      | "storage", false => ``Counted.Bounded.bind_storage_sub
      | _, true => ``Counted.Bounded.bind_tick
      | _, false => ``Counted.Bounded.bind_tick_sub
    let s ← saveState
    try
      run lem none
      return
    catch _ => s.restore
  run (if isOpen then ``Counted.Bounded.bind_dep else ``Counted.Bounded.bind_sub) none

/-- A leaf of the twin: `pure`, a lifted action, a callback, `tick`, a copy,
a call of another twin (by its `bounded` lem) or a hypothesis. With a given
bound the leaf's own bound is left to compare, `K' ≤ K`. -/
elab "bound_leaf" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let some (t, K) := boundedParts? tgt | throwError "bound_leaf: not a Bounded goal"
  let isOpen ← boundIsOpen K
  -- The candidate proofs: the kit's leaves, the callee's `bounded`, the hypotheses.
  let mut cands : Array Expr := #[]
  -- The kit's leaves, each tried only on its own action (a try at another
  -- would unfold the twin to match it).
  let head := t.getAppFn.constName?
  if !isOpen && (head == some ``Pure.pure || head == some ``C.pure) then
    let s ← saveState
    try
      let gs ← propGoals (← g.apply (← mkConstWithFreshMVarLevels ``Counted.Bounded.pure_le))
      replaceMainGoal gs
      return
    catch _ => s.restore
  let kit : List (Name × Name) :=
    [(``Pure.pure, ``Counted.Bounded.pure), (``C.pure, ``Counted.Bounded.pure),
      (``Counted.lift, ``Counted.Bounded.lift),
      (``MonadLift.monadLift, ``Counted.Bounded.monadLift),
      (``MonadLiftT.monadLift, ``Counted.Bounded.liftT), (``liftM, ``Counted.Bounded.liftT),
      (``Counted.storage, ``Counted.Bounded.storage), (``Counted.tick, ``Counted.Bounded.tick),
      (``Counted.copy_from_slice, ``Counted.Bounded.copy_from_slice_min),
      (``Counted.copy_from_slice, ``Counted.Bounded.copy_from_slice_dst),
      (``Counted.copy_from_slice, ``Counted.Bounded.copy_from_slice),
      (``Counted.copy_from_slice, ``Counted.Bounded.copy_from_slice_le),
      (``Counted.fill, ``Counted.Bounded.fill), (``Counted.costed, ``Counted.Bounded.costed)]
  for (h, n) in kit do
    if head == some h then
      cands := cands.push (← mkConstWithFreshMVarLevels n)
  -- The callee's own bound: `f.bounded` (a numeral), `f_rounds_le` (a loop's
  -- rounds) or `f.work` (a bound with premises, left as goals).
  if let .const c _ := t.getAppFn then
    for n in [c ++ `bounded, c.appendAfter "_rounds_le", c ++ `work, c ++ `work_le] do
      if (← getEnv).contains n then
        cands := cands.push (← mkConstWithFreshMVarLevels n)
  -- The latest hypotheses first: an induction's own hypothesis comes before
  -- the bound made from it.
  for d in (← getLCtx).decls.toList.reverse.filterMap id do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let isBound ← forallTelescopeReducing ty fun _ b => return (boundedParts? b).isSome
    if isBound then cands := cands.push (mkFVar d.fvarId)
  for c in cands do
    let s ← saveState
    try
      if isOpen then
        let gs ← propGoals (← g.apply c)
        replaceMainGoal gs
      else
        let gs ← propGoals (← g.apply (← mkConstWithFreshMVarLevels ``Counted.Bounded.mono))
        let some h := gs.head? | throwError "no premise"
        let gs' ← propGoals (← h.apply c)
        replaceMainGoal (gs' ++ (← propGoals gs.tail))
      return
    catch _ => s.restore
  throwError "bound_leaf: no leaf bound fits"

/-- A premise a leaf leaves (not a bound): close it with a hypothesis, or
with a hypothesis `∀ x, A x → B x` whose premises hypotheses close. -/
elab "bound_premise" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  if (boundedParts? tgt).isSome then throwError "bound_premise: a bound"
  let mut rules : Array Expr := #[]
  for d in (← getLCtx).decls.toList.reverse.filterMap id do
    if d.isImplementationDetail then continue
    if (← instantiateMVars d.type).isForall then rules := rules.push (mkFVar d.fvarId)
  for n in [``Counted.len_le_index_range_from, ``Counted.len_le_index_mut_range_from,
      ``Counted.len_le_index_range_to, ``Counted.len_le_index_mut_range_to,
      ``Counted.len_le_index_range, ``Counted.len_le_index_mut_range] do
    rules := rules.push (← mkConstWithFreshMVarLevels n)
  for rule in rules do
    let s ← saveState
    try
      let gs ← g.apply rule
      for g' in gs do
        unless ← g'.isAssigned do
          if ← isProp (← g'.getType) then g'.assumption
      if (← gs.filterM fun g' => do return !(← g'.isAssigned) && (← isProp (← g'.getType))).isEmpty
      then
        replaceMainGoal []
        return
      s.restore
    catch _ => s.restore
  throwError "bound_premise: no hypothesis closes it"

/-- Add `B a` for each hypothesis `∀ x…, A x → B x` and each `A a` in context. -/
elab "bound_saturate" : tactic => withMainContext do
  let mut g ← getMainGoal
  let decls := (← getLCtx).decls.toList.filterMap id |>.filter (!·.isImplementationDetail)
  let mut added := false
  -- The hypotheses `∀ x…, A x → B x`, and the kit's slice length facts.
  let mut rules : Array Expr := #[]
  for d in decls do
    if (← instantiateMVars d.type).isForall then rules := rules.push (mkFVar d.fvarId)
  for n in [``Counted.len_index_range_from, ``Counted.len_index_mut_range_from',
      ``Counted.len_index_range_to, ``Counted.len_index_mut_range_to', ``Counted.len_index_range,
      ``Counted.len_index_mut_range', ``Counted.len_copy_from_slice, ``Counted.uscalar_add_ok,
      ``Counted.uscalar_sub_ok, ``Counted.iscalar_add_ok] do
    rules := rules.push (← mkConstWithFreshMVarLevels n)
  for rule in rules do
    let ty ← instantiateMVars (← inferType rule)
    for e in decls do
      unless ← isProp e.type do continue
      let s ← saveState
      try
        let pf ← g.withContext do
          let (ms, _, _) ← forallMetaTelescopeReducing ty
          let some last := ms.back? | throwError "no premise"
          let pt ← instantiateMVars (← inferType last)
          unless ← isProp pt do throwError "not a premise"
          -- A cheap look first: the same relation, and the same head on the left
          -- (unifying a run with an unrelated one would unfold the twin).
          let et ← instantiateMVars e.type
          let sameHead (a b : Expr) : Bool :=
            match a.getAppFn, b.getAppFn with
            | .const n _, .const m _ => n == m
            | .fvar x, .fvar y => x == y
            | _, _ => false
          unless sameHead pt et && pt.getAppNumArgs == et.getAppNumArgs do
            throwError "no match"
          if let (some (_, l1, _), some (_, l2, _)) := (pt.eq?, et.eq?) then
            unless l1.getAppFn.isMVar || sameHead l1 l2 do throwError "no match"
          unless ← isDefEq pt et do throwError "no match"
          unless ← isDefEq last (mkFVar e.fvarId) do throwError "no match"
          instantiateMVars (mkAppN rule ms)
        if pf.hasMVar then
          s.restore
          continue
        let pty ← g.withContext do
          let ty ← inferType pf
          -- Projections of the structures the run built (`{ start := a }.start`).
          let ctx ← Simp.mkContext (config := { }) (simpTheorems := #[])
            (congrTheorems := ← getSimpCongrTheorems)
          return (← Meta.dsimp ty ctx).1
        unless ← isProp pty do
          s.restore
          continue
        let (_, g') ← (← g.assert `hsat pty pf).intro1P
        g := g'
        added := true
      catch _ => s.restore
  unless added do throwError "bound_saturate: nothing to add"
  replaceMainGoal [g]

/-- Take apart a pair variable the goal reads: by a `match`, a pattern `let`
or a projection (the twin's `do` reads a bound pair by projections). -/
elab "bound_pair" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  let env ← getEnv
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty ← whnfR (← instantiateMVars d.type)
    unless ty.isAppOfArity ``Prod 2 do continue
    let fv := mkFVar d.fvarId
    let read := tgt.find? (fun e =>
      ((e.isAppOfArity ``Function.uncurry 5 || e.isAppOfArity ``Aeneas.Std.uncurry 5) &&
        e.getAppArgs[4]! == fv) ||
      ((e.isAppOfArity ``Prod.fst 3 || e.isAppOfArity ``Prod.snd 3) && e.getAppArgs[2]! == fv) ||
      (match e with
       | .proj ``Prod _ x => x == fv
       | _ => false) ||
      (match isMatcherAppCore? env e with
       | some info => (e.getAppArgs[info.getFirstDiscrPos]?.getD e) == fv
       | none => false))
    if read.isNone then continue
    let rest := (← getGoals).drop 1
    let subgoals ← (← getMainGoal).cases d.fvarId
    let mut out := []
    for sg in subgoals.toList do
      setGoals [sg.mvarId]
      try evalTactic (← `(tactic| simp only [Aeneas.Std.uncurry_apply_pair,
        Function.uncurry_apply_pair])) catch _ => pure ()
      try evalTactic (← `(tactic| dsimp only)) catch _ => pure ()
      out := out ++ (← getGoals)
    setGoals (out ++ rest)
    return
  throwError "bound_pair: no pair variable read"

/-- A bind of a `match` on a variable: case on the variable first, so the
rest of the twin sees what each branch gives (`pure x >>= k` is `k x`). -/
elab "bound_bind_match" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let some (t, _) := boundedParts? tgt | throwError "bound_bind_match: not a Bounded goal"
  let m ← if t.isAppOfArity ``C.bind 4 then pure (t.getArg! 2)
    else if t.isAppOfArity ``Bind.bind 6 then pure (t.getArg! 4)
    else throwError "bound_bind_match: not a bind"
  let env ← getEnv
  let some info := isMatcherAppCore? env m | throwError "bound_bind_match: not a match"
  let d := m.getAppArgs[info.getFirstDiscrPos]!
  unless d.isFVar do throwError "bound_bind_match: not on a variable"
  let gs ← g.cases d.fvarId!
  let mut out := []
  for sg in gs.toList do
    setGoals [sg.mvarId]
    try evalTactic (← `(tactic| simp only [Counted.c_bind_std, Counted.c_bind_assoc, Counted.c_pure_bind_explicit, Counted.c_pure_bind_value]))
    catch _ => pure ()
    out := out ++ (← getGoals)
  replaceMainGoal out

/-- Close a premise a leaf leaves: by a hypothesis, by `bound_premise`, or a
bound `a ≤ ?X` to be built by `?X := a`. A comparison of two given bounds is
left for `scalar_tac` (unifying them would unfold their arithmetic). -/
elab "bound_close_premise" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  if (boundedParts? tgt).isSome then throwError "a bound"
  let isCmp := tgt.isAppOfArity ``LE.le 4 || tgt.isAppOfArity ``LT.lt 4
  if isCmp && !tgt.hasExprMVar then throwError "a comparison for scalar_tac"
  let s ← saveState
  try
    g.assumption
    replaceMainGoal []
    return
  catch _ => s.restore
  try
    evalTactic (← `(tactic| bound_premise))
    return
  catch _ => s.restore
  if tgt.isAppOfArity ``LE.le 4 && (tgt.getArg! 3).isMVar then
    g.apply (← mkConstWithFreshMVarLevels ``Nat.le_refl) |> discard
    replaceMainGoal []
    return
  throwError "bound_close_premise: nothing closes it"

/-- For each `index_mut … s r = ok (x, back)` in context and each `back y` in
the goal, add `(back y).length = s.length`: a range's back function keeps
the slice's length. -/
elab "bound_back_len" : tactic => withMainContext do
  let mut g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let mut added := false
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let some (_, lhs, rhs) := ty.eq? | continue
    unless lhs.isAppOf ``core.slice.index.Slice.index_mut do continue
    unless rhs.isAppOfArity ``Aeneas.Std.Result.ok 2 do continue
    let pr := rhs.getArg! 1
    unless pr.isAppOfArity ``Prod.mk 4 do continue
    let back := pr.getArg! 3
    unless back.isFVar do continue
    -- The applications `back y` the goal reads.
    let ref ← IO.mkRef (#[] : Array Expr)
    let scan (x : Expr) : MetaM Unit := forEachExpr x fun e => do
      if e.isApp && e.appFn! == back && !e.appArg!.hasLooseBVars then
        ref.modify (·.push e.appArg!)
    scan tgt
    for d' in (← getLCtx) do
      unless d'.isImplementationDetail do scan (← instantiateMVars d'.type)
    let ys ← ref.get
    for y in ys do
      for (n, k) in [(``Counted.len_index_mut_range_to, 2), (``Counted.len_index_mut_range, 2),
          (``Counted.len_index_mut_range_from, 1)] do
        let s ← saveState
        try
          let pf ← g.withContext do
            let h ← mkAppM n #[mkFVar d.fvarId]
            let mut q := h
            for _ in [0:k] do q ← mkAppM ``And.right #[q]
            return mkApp q y
          let pty ← g.withContext (inferType pf)
          let (_, g') ← (← g.assert `hback pty pf).intro1P
          g := g'
          added := true
          break
        catch _ => s.restore
  unless added do throwError "bound_back_len: nothing to add"
  replaceMainGoal [g]

/-- One step of the walk. -/
macro "bound_step" : tactic => `(tactic| first
  | bound_pair
  | (simp only [Counted.c_bind_std, Counted.c_bind_assoc, Counted.c_pure_bind_explicit, Counted.c_pure_bind_value])
  | bound_bind
  | bound_ite
  | bound_leaf
  | bound_cases
  | (dsimp only)
  | bound_close_premise)

/-- Walk a twin's body, bounding it: the step on each goal until it applies to
none, depth first, with a work list (a long twin is deeper than `repeat'`'s
recursion allows). -/
elab "bound_walk_by " step:tactic : tactic => do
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
        evalTactic step
        todo := (← getGoals) ++ rest
      catch _ =>
        s.restore
        stuck := stuck.push g
        todo := rest
  setGoals stuck.toList

/-- Walk a twin's body with `bound_step`. -/
macro "bound_walk" : tactic => `(tactic| bound_walk_by bound_step)

/-- Write each `f.cost` in the goal as its numeral. -/
elab "cost_norm" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let tgt' ← deltaExpand tgt (fun n => match n with | .str _ "cost" => true | _ => false)
  if tgt' == tgt then throwError "cost_norm: no cost in the goal"
  replaceMainGoal [← g.replaceTargetDefEq tgt']

/-- Ready the comparisons the walk leaves for `scalar_tac`: costs as numerals,
and the facts hypotheses give. -/
macro "bound_sat" : tactic => `(tactic| all_goals (try bound_saturate))

/-- Ready the comparisons for `scalar_tac`: costs as numerals, and facts
three steps deep. -/
macro "bound_sat3" : tactic => `(tactic| (bound_sat; bound_sat; bound_sat))

macro "bound_prep" : tactic =>
  `(tactic| (all_goals (try cost_norm); bound_sat3; all_goals (try bound_back_len)))

/-- `bound_step`, casing first on the variable a bound `match` reads. -/
macro "bound_step_split" : tactic => `(tactic| first
  | bound_bind_match
  | (simp only [Counted.c_bind_std, Counted.c_bind_ite, Counted.c_pure_bind_explicit, Counted.c_pure_bind_value, Counted.c_bind_assoc])
  | bound_step)

/-- `bound_walk` with `bound_step_split`. -/
macro "bound_walk_split" : tactic => `(tactic| bound_walk_by bound_step_split)

/-- Close `K ≤ B` for a bound `K` a walk built: costs as numerals, then
`scalar_tac`. -/
macro "bound_le" : tactic => `(tactic| first | (cost_norm; scalar_tac) | scalar_tac)

/-- Walk a twin's body under a given bound, and close what the walk leaves
(the comparisons `K' ≤ K` of its leaves, in their branches) with
`scalar_tac`. -/
macro "bound_done" : tactic => `(tactic| (bound_walk; bound_prep; all_goals scalar_tac))

/-- `bound_done` with `bound_walk_split`. -/
macro "bound_done_split" : tactic =>
  `(tactic| (bound_walk_split; bound_prep; all_goals scalar_tac))

/-- The value of a closed bound: numerals, `+`, `*`, `max` and constants
whose value is one. -/
meta partial def evalCost (e : Expr) : MetaM Nat := do
  let e ← instantiateMVars e
  if let some n := e.rawNatLit? then return n
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[_, n, _]) => evalCost n
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => return (← evalCost a) + (← evalCost b)
  | (``HMul.hMul, #[_, _, _, _, a, b]) => return (← evalCost a) * (← evalCost b)
  | (``Max.max, #[_, _, a, b]) => return max (← evalCost a) (← evalCost b)
  | (``Nat.add, #[a, b]) => return (← evalCost a) + (← evalCost b)
  | (``Nat.mul, #[a, b]) => return (← evalCost a) * (← evalCost b)
  | (``Nat.max, #[a, b]) => return max (← evalCost a) (← evalCost b)
  | (``HSub.hSub, #[_, _, _, _, a, b]) => return (← evalCost a) - (← evalCost b)
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) => return (← evalCost a) / (← evalCost b)
  | (``Nat.sub, #[a, b]) => return (← evalCost a) - (← evalCost b)
  | _ =>
    if let .const c _ := e then
      if let some v := (← getConstInfo c).value? then return ← evalCost v
    -- A closed term that computes to a numeral (`(4#usize).val`).
    let e' ← whnf e
    if e' != e then return ← evalCost e'
    let e'' ← withTransparency .all <| Meta.reduce e (skipTypes := true) (skipProofs := true)
    if let some n := e''.rawNatLit? then return n
    if let some n ← Meta.evalNat e'' then return n
    throwError "evalCost: not a closed bound: {e}"

open Lean Elab Command Term in
/-- `counted_cost f`: bound the twin `f` by a numeral for every input, and
declare `f.cost` and `f.bounded : ∀ args, Bounded (f args) f.cost`. -/
elab "counted_cost " id:ident : command => do
  let twin ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  liftTermElabM do
    let info ← getConstInfo twin
    let lvls := info.levelParams.map mkLevelParam
    let K ← mkFreshExprMVar (mkConst ``Nat)
    let stmt (bound : Expr) : MetaM Expr :=
      forallTelescope info.type fun xs _ => do
        mkForallFVars xs (← mkAppM ``Counted.Bounded #[mkAppN (mkConst twin lvls) xs, bound])
    let goal ← mkFreshExprSyntheticOpaqueMVar (← stmt K)
    let rest ← Tactic.run goal.mvarId! do
      evalTactic (← `(tactic| intros))
      evalTactic (← `(tactic| unfold $(mkIdent twin)))
      evalTactic (← `(tactic| bound_walk))
    unless rest.isEmpty do
      throwError "counted_cost: {twin}: the walk left {rest.length} goals: {← rest.mapM (·.getType)}"
    let v ← evalCost K
    let costName := twin ++ `cost
    -- Exported with its value: callers' bounds are checked by computing it.
    withExporting do
      addDecl (Declaration.defnDecl (DefinitionVal.mk (ConstantVal.mk costName [] (mkConst ``Nat))
        (mkNatLit v) ReducibilityHints.abbrev DefinitionSafety.safe [costName]))
    let proof ← instantiateMVars goal
    let bty ← stmt (mkConst costName)
    addDecl (Declaration.thmDecl (TheoremVal.mk
      (ConstantVal.mk (twin ++ `bounded) info.levelParams bty) proof [twin ++ `bounded]))

open Lean Elab Command Term in
/-- `counted_work f (h : P) …`: bound the twin `f` under the premises given,
which may name `f`'s parameters, the bound being what the walk builds (it may
read the parameters and the premises' variables, not what `f` computes), and
declare `f.work : ∀ args premises, Bounded (f args) K`. -/
elab "counted_work " id:ident bs:bracketedBinder* : command => do
  let twin ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  liftTermElabM do
    let info ← getConstInfo twin
    let lvls := info.levelParams.map mkLevelParam
    let (ty, proof) ← forallTelescope info.type fun xs _ => do
      elabBinders bs fun ys => do
        synthesizeSyntheticMVarsNoPostponing
        let K ← mkFreshExprMVar (mkConst ``Nat)
        let goal ← mkFreshExprSyntheticOpaqueMVar
          (← mkAppM ``Counted.Bounded #[mkAppN (mkConst twin lvls) xs, K])
        let rest ← Tactic.run goal.mvarId! do
          evalTactic (← `(tactic| unfold $(mkIdent twin)))
          evalTactic (← `(tactic| bound_walk))
        unless rest.isEmpty do
          throwError "counted_work: {twin}: the walk left {rest.length} goals: {← rest.mapM (·.getType)}"
        let K ← instantiateMVars K
        if K.hasExprMVar then throwError "counted_work: {twin}: the bound is not built: {K}"
        let ty ← mkForallFVars (xs ++ ys)
          (← mkAppM ``Counted.Bounded #[mkAppN (mkConst twin lvls) xs, K])
        let proof ← mkLambdaFVars (xs ++ ys) (← instantiateMVars goal)
        return (ty, proof)
    let ty ← instantiateMVars ty
    let proof ← instantiateMVars proof
    if ty.hasMVar || proof.hasMVar then
      throwError "counted_work: {twin}: metavariables left in {ty}"
    addDecl (Declaration.thmDecl (TheoremVal.mk
      (ConstantVal.mk (twin ++ `work) info.levelParams ty) proof [twin ++ `work]))

-- Two differently sized universe levels still keep each callback's cost.
example {α : Type u} {β : Type v} (m : Result α) (n : Result β) :
    Bounded (C.bind (Counted.storage m) (fun _ => Counted.storage n)) 2 := by
  bound_done

example {α : Type u} {β : Type v} (m : Result α) (n : Result β) :
    Bounded (C.bind (Counted.storage n) (fun _ => Counted.storage m)) 2 := by
  bound_done

-- A match on a number's literals takes the largest bound of its branches.
example (n : Nat) (m : Result Nat) : Bounded (match n with
    | 0 => Counted.storage m
    | 1 => C.bind Counted.tick (fun _ => Counted.storage m)
    | _ => C.pure n) 2 := by
  bound_done

end Counted
