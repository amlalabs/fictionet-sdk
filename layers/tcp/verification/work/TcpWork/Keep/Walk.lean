import CoreProofs.Lemmas.CountedBound

/-! # Taking a counted run apart for what it keeps

`keep_walk_all` takes apart every run hypothesis `t.run = ok (r, c)` of the
goal: a bind into the runs of its two parts, an `if` or a `match` into its
branches, a `pure` into the equation of what it answers, a lifted action or a
callback into the equation of its result, a step into nothing. What is left
are runs of other twins. `keep_saturate` adds, for each such run of a twin
`f` with a lemma `f.keep`, what `f.keep` says of it: a twin's `keep` lemma
takes the run as its one explicit argument. -/

open Lean Meta Elab Tactic

namespace Counted

/-- The twin `t` of a hypothesis `t.run = ok _`. -/
def keepRunOf? (ty : Expr) : MetaM (Option Expr) := do
  let ty := (← instantiateMVars ty).cleanupAnnotations
  let some (_, lhs, _) := ty.eq? | return none
  unless lhs.isAppOfArity ``Counted.C.run 2 do return none
  return some (lhs.getArg! 1).headBeta

/-- How `keep_walk` takes a run of `t` apart, if it does: `0` a legacy bind,
`1` an explicit bind, `2` a split, `3` a `pure`, `4` a lifted action, `5` a
callback, `6` a step. -/
def keepStepOf (t : Expr) : MetaM (Option Nat) := do
  if t.isAppOfArity ``Bind.bind 6 then return some 0
  if t.isAppOfArity ``Counted.C.bind 4 then return some 1
  if t.isAppOfArity ``ite 5 || t.isAppOfArity ``dite 5 then return some 2
  if t.isAppOfArity ``Pure.pure 4 || t.isAppOfArity ``Counted.C.pure 2 then return some 3
  if t.isAppOfArity ``Counted.lift 2 || t.isAppOfArity ``MonadLift.monadLift 5 ||
      t.isAppOfArity ``MonadLiftT.monadLift 5 || t.isAppOfArity ``liftM 5 then return some 4
  if t.isAppOfArity ``Counted.storage 2 then return some 5
  if t.isConstOf ``Counted.tick || t.isAppOfArity ``Counted.tick 0 then return some 6
  if (← isMatcherApp t) then return some 2
  return none

/-- One step of the walk on the main goal: take apart the first run
hypothesis that can be, answering whether there was one. -/
def keepWalkOne (fresh : Name) (partsOnly : Bool) : TacticM Bool := withMainContext do
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    if partsOnly then
      let base := d.userName.eraseMacroScopes
      unless base == `hpart || (base.toString.startsWith "keep_h") ||
        (base.toString.startsWith "keep_part") do continue
    let some t ← keepRunOf? d.type | continue
    let some k ← keepStepOf t | continue
    -- Taking only the runs `run_walk` left apart, split only those whose
    -- answer holds a row, a table or a state: the others answer numbers.
    if partsOnly && k == 2 then
      let ty := (← instantiateMVars d.type).cleanupAnnotations
      let some (_, _, rhs) := ty.eq? | continue
      let aTy ← inferType ((rhs.getArg! 1).getArg! 2)
      let relevant := (aTy.find? fun e => e.isConstOf `fictionet_layer_tcp.conn.Conn ||
        e.isConstOf `fictionet_layer_tcp.conn.Incarnation ||
        e.isConstOf `fictionet_layer_tcp.conn.State || e.isConstOf `fictionet_layer_tcp.conn.Sending ||
        e.isConstOf `fictionet_layer_tcp.flight.Flight ||
        e.isConstOf `fictionet_layer_tcp.assemble.Runs).isSome
      unless relevant do continue
    let g ← getMainGoal
    let g ← g.rename d.fvarId fresh
    replaceMainGoal [g]
    let h := mkIdent fresh
    match k with
    | 0 => evalTactic (← `(tactic| obtain ⟨_, _, _, $h:ident, $h:ident, -⟩ :=
        Counted.run_bind_inv $h:ident))
    | 1 => evalTactic (← `(tactic| obtain ⟨_, _, _, $h:ident, $h:ident, -⟩ :=
        Counted.run_bind_inv_explicit $h:ident))
    | 2 => evalTactic (← `(tactic| split at $h:ident))
    | 3 => evalTactic (← `(tactic| first
        | obtain ⟨$h:ident, -⟩ := Counted.run_pure_value_ok $h:ident
        | obtain ⟨$h:ident, -⟩ := Counted.run_pure_ok $h:ident))
    | 4 => evalTactic (← `(tactic| replace $h:ident := Counted.run_lift_ok $h:ident))
    | 5 => evalTactic (← `(tactic| replace $h:ident := Counted.run_storage_ok $h:ident))
    | _ => evalTactic (← `(tactic| clear $h:ident))
    -- A continuation applied to what its first part answered.
    for g' in (← getGoals) do
      setGoals [g']
      try evalTactic (← `(tactic| beta_reduce at $h:ident)) catch _ => pure ()
    return true
  return false

/-- Take apart every run hypothesis of every goal, down to the runs of other
twins. -/
def keepWalk (partsOnly : Bool) : TacticM Unit := do
  let mut fuel := 4000
  let mut todo ← getGoals
  let mut done : List MVarId := []
  let mut n := 0
  while fuel > 0 do
    fuel := fuel - 1
    match todo with
    | [] => break
    | g :: rest =>
      setGoals [g]
      n := n + 1
      let progressed ← keepWalkOne (Name.mkSimple s!"keep_h{n}") partsOnly
      if progressed then
        todo := (← getGoals) ++ rest
      else
        done := done ++ [g]
        todo := rest
  setGoals (done ++ todo)

/-- Take apart every run hypothesis of every goal, down to the runs of other
twins. -/
elab "keep_walk_all" : tactic => keepWalk false

/-- Take apart the runs `run_walk` left (its `hpart`s) and their parts. -/
elab "keep_walk_parts" : tactic => keepWalk true

/-- What a lemma or hypothesis `lem : ∀ …, (run) → P` says of the run
hypothesis `d`: `P` with `lem`'s other premises from unification or, for a
proposition, a hypothesis. -/
def keepApply (lem : Expr) (d : LocalDecl) : MetaM (Option (Expr × Expr)) := do
  let (args, _, body) ← forallMetaTelescopeReducing (← inferType lem)
  let some last := args.back? | return none
  unless ← isDefEq (← inferType last) d.type do return none
  last.mvarId!.assign (mkFVar d.fvarId)
  for a in args.pop do
    if ← a.mvarId!.isAssigned then continue
    let aty ← instantiateMVars (← inferType a)
    unless ← isProp aty do continue
    for d' in (← getLCtx) do
      if d'.isImplementationDetail then continue
      if ← isDefEq d'.type aty then
        a.mvarId!.assign (mkFVar d'.fvarId)
        break
  let pf ← instantiateMVars (mkAppN lem args)
  if pf.hasExprMVar then return none
  return some (pf, ← instantiateMVars body)

/-- For each run of a twin `f` with a lemma `f.keep`, add what `f.keep` says
of it; for each run of a function variable `F`, what a hypothesis
`∀ …, (F …).run = ok _ → P` says of it. -/
elab "keep_saturate" : tactic => do
  let gs ← getGoals
  let mut out := []
  for g0 in gs do
    let g1 ← g0.withContext do
      let mut g := g0
      let lctx ← getLCtx
      for d in lctx do
        if d.isImplementationDetail then continue
        let some t ← keepRunOf? d.type | continue
        let mut lems : Array Expr := #[]
        match t.getAppFn with
        | .const c _ =>
          let n := c ++ `keep
          if (← getEnv).contains n then lems := lems.push (← mkConstWithFreshMVarLevels n)
        | .fvar f =>
          for d' in lctx do
            if d'.isImplementationDetail || d'.fvarId == d.fvarId then continue
            let ty ← instantiateMVars d'.type
            unless ty.isForall do continue
            let mentions ← forallTelescopeReducing ty fun xs _ => do
              let some x := xs.back? | return false
              let xty ← inferType x
              return xty.containsFVar f
            if mentions then lems := lems.push (mkFVar d'.fvarId)
        | _ => pure ()
        for lem in lems do
          let s ← saveState
          let some (pf, body) ← keepApply lem d | s.restore; continue
          let g' ← g.assert `kept body pf
          let (_, g'') ← g'.intro1P
          g := g''
      return g
    out := out ++ [g1]
  setGoals out

open Aeneas Aeneas.Std in
/-- A slice of an array, taken up to a bound, is no longer than the array. -/
theorem len_le_array_index_range_to {T : Type _} {N : Usize} {a : Array T N}
    {r : core.ops.range.RangeTo Usize} {x : Slice T}
    (h : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice T)) a r = Result.ok x) :
    x.length ≤ N.val := by
  have := Counted.len_le_index_range_to (s := a.to_slice) h
  simpa [Array.to_slice, Slice.length] using this

/-- For each sum `x + y = ok z` or difference `x - y = ok z` of machine
integers, add what it says of the values; for each slice of an array up to
a bound, that it is no longer than the array. -/
elab "keep_arith" : tactic => withMainContext do
  let mut g ← getMainGoal
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).cleanupAnnotations
    let some (_, lhs, rhs) := ty.eq? | continue
    unless rhs.isAppOfArity ``Aeneas.Std.Result.ok 2 do continue
    let lems : List Name :=
      if lhs.isAppOfArity ``HAdd.hAdd 6 then [``Counted.uscalar_add_ok]
      else if lhs.isAppOfArity ``HSub.hSub 6 then [``Counted.uscalar_sub_ok]
      else [``Counted.len_le_array_index_range_to]
    for lem in lems do
      try
        let pf ← mkAppM lem #[mkFVar d.fvarId]
        let g' ← g.assert `added (← inferType pf) pf
        let (_, g'') ← g'.intro1P
        g := g''
      catch _ => pure ()
  replaceMainGoal [g]

/-- For each run of a `match` on a TCP state `st` answering a pair `a` (the
pattern `let (s, b) ← match st with | X => pure (X, …) | …`), add
`a.1 = st` when every branch answers `st` first. -/
elab "keep_states" : tactic => do
  let mut n := 0
  let ds ← withMainContext do return (← getLCtx).decls.toList.filterMap id
  for d in ds do
    if d.isImplementationDetail then continue
    let found ← withMainContext do
      let some t ← keepRunOf? d.type | return none
      unless ← isMatcherApp t do return none
      let some mapp ← matchMatcherApp? t | return none
      let some discr := mapp.discrs[0]? | return none
      let dty ← whnfR (← inferType discr)
      unless dty.isConstOf `fictionet_layer_tcp.conn.State do return none
      let ty := (← instantiateMVars d.type).cleanupAnnotations
      let some (_, _, rhs) := ty.eq? | return none
      unless rhs.isAppOfArity ``Aeneas.Std.Result.ok 2 do return none
      let pr := rhs.getArg! 1
      unless pr.isAppOfArity ``Prod.mk 4 do return none
      let a := pr.getArg! 2
      let aTy ← whnfR (← inferType a)
      unless aTy.isAppOfArity ``Prod 2 do return none
      unless (← whnfR (aTy.getArg! 0)).isConstOf `fictionet_layer_tcp.conn.State do return none
      return some (a, discr)
    let some (a, discr) := found | continue
    n := n + 1
    let hn := Name.mkSimple s!"keep_sh{n}"
    let g ← getMainGoal
    replaceMainGoal [← g.rename d.fvarId hn]
    let s ← saveState
    try
      withMainContext do
        let goalTy ← mkEq (← mkAppM ``Prod.fst #[a]) discr
        let mv ← mkFreshExprSyntheticOpaqueMVar goalTy
        let hv := (← getLCtx).findFromUserName? hn
        let toKeep := match hv with | some x => #[x.fvarId] | none => #[]
        let mv' ← mv.mvarId!.cleanup (toPreserve := toKeep) (indirectProps := false)
        let h := mkIdent hn
        let rest ← Term.withoutErrToSorry <| Tactic.run mv' do
          evalTactic (← `(tactic| split at $h:ident <;>
            (obtain ⟨keep_e, -⟩ := Counted.run_pure_value_ok $h:ident; rw [keep_e];
             exact Eq.symm ‹_›)))
        unless rest.isEmpty do throwError "keep_states: not closed"
        let g ← getMainGoal
        let g' ← g.assert (Name.mkSimple s!"keep_st{n}") goalTy (← instantiateMVars mv)
        let (_, g'') ← g'.intro1P
        replaceMainGoal [g'']
    catch e =>
      s.restore
      logInfo m!"keep_states: {e.toMessageData}"

/-- When `h` is the run of a `pure`, put its answer in place of what the run
answers. -/
elab "keep_pure " h:ident : tactic => withMainContext do
  let some d := (← getLCtx).findFromUserName? h.getId | return
  let some t ← keepRunOf? d.type | return
  if t.isAppOfArity ``Counted.C.pure 2 then
    evalTactic (← `(tactic| (obtain ⟨keep_eq, -⟩ := Counted.run_pure_value_ok $h:ident; subst keep_eq)))
  else if t.isAppOfArity ``Pure.pure 4 then
    evalTactic (← `(tactic| (obtain ⟨keep_eq, -⟩ := Counted.run_pure_ok $h:ident; subst keep_eq)))

/-- The facts the closing reads, unfolded: each `Shrinks`, `RowWork` or
`TableKeeps` hypothesis by its definition, each equation of pairs by its
parts, each state named by `keep_states` put in place; then the goal. -/
elab "keep_unfold" : tactic => do
  let ds ← withMainContext do return (← getLCtx).decls.toList.filterMap id
  let mut n := 0
  let mut facts : Array Ident := #[]
  let mut states : Array Ident := #[]
  for d in ds do
    if d.isImplementationDetail then continue
    let ty := (← withMainContext (instantiateMVars d.type)).cleanupAnnotations
    let isFact := ty.isAppOf `fictionet_layer_tcp.Counted.Shrinks ||
      ty.isAppOf `fictionet_layer_tcp.Counted.RowWork
    let isState := match ty.eq? with
      | some (_, l, _) => l.isAppOfArity ``Prod.fst 3
      | none => false
    let isPairEq := match ty.eq? with
      | some (_, l, r) => l.isAppOf ``Prod.mk || r.isAppOf ``Prod.mk
      | none => false
    unless isFact || isState || isPairEq do continue
    n := n + 1
    let hn := Name.mkSimple s!"keep_u{n}"
    let g ← getMainGoal
    let some g' ← (do
        try pure (some (← g.rename d.fvarId hn)) catch _ => pure none) | continue
    replaceMainGoal [g']
    let h := mkIdent hn
    if isFact then facts := facts.push h
    else if isState then states := states.push h
    else
      let s ← saveState
      try evalTactic (← `(tactic| simp only [Prod.mk.injEq] at $h:ident)) catch _ => s.restore
  try evalTactic (← `(tactic| subst_vars)) catch _ => pure ()
  let names : Array Ident := #[mkIdent `fictionet_layer_tcp.Counted.Shrinks,
    mkIdent `fictionet_layer_tcp.Counted.RowWork, mkIdent `fictionet_layer_tcp.Counted.openSpan,
    mkIdent `fictionet_layer_tcp.Counted.spanOf_same,
    mkIdent `fictionet_layer_tcp.Counted.spanOf_Closed,
    mkIdent `fictionet_layer_tcp.Counted.spanOf_Listen,
    mkIdent `fictionet_layer_tcp.Counted.spanOf_SynSent,
    mkIdent `fictionet_layer_tcp.Counted.spanOf_SynReceived,
    mkIdent `fictionet_layer_tcp.Counted.spanOf_Established,
    mkIdent `fictionet_layer_tcp.Counted.spanOf_FinWait1,
    mkIdent `fictionet_layer_tcp.Counted.spanOf_FinWait2,
    mkIdent `fictionet_layer_tcp.Counted.spanOf_CloseWait,
    mkIdent `fictionet_layer_tcp.Counted.spanOf_Closing,
    mkIdent `fictionet_layer_tcp.Counted.spanOf_LastAck,
    mkIdent `fictionet_layer_tcp.Counted.spanOf_TimeWait]
  let lemmas ← (names ++ states).mapM fun i => `(Lean.Parser.Tactic.simpLemma| $i:ident)
  for h in facts do
    let s ← saveState
    try evalTactic (← `(tactic| simp only [$lemmas,*] at $h:ident)) catch _ => s.restore
  try evalTactic (← `(tactic| simp only [$lemmas,*])) catch _ => pure ()

/-- Each equation of pairs by its parts, then every variable an equation
names put in place. -/
elab "keep_pairs" : tactic => do
  let ds ← withMainContext do return (← getLCtx).decls.toList.filterMap id
  let mut n := 0
  for d in ds do
    if d.isImplementationDetail then continue
    let ty := (← withMainContext (instantiateMVars d.type)).cleanupAnnotations
    let isPairEq := match ty.eq? with
      | some (_, l, r) => l.isAppOf ``Prod.fst || l.isAppOf ``Prod.mk || r.isAppOf ``Prod.mk
      | none => false
    unless isPairEq do continue
    n := n + 1
    let hn := Name.mkSimple s!"keep_p{n}"
    let g ← getMainGoal
    let some g' ← (do
        try pure (some (← g.rename d.fvarId hn)) catch _ => pure none) | continue
    replaceMainGoal [g']
    let h := mkIdent hn
    let s ← saveState
    try evalTactic (← `(tactic| simp only [Prod.mk.injEq] at $h:ident)) catch _ => s.restore
  try evalTactic (← `(tactic| subst_vars)) catch _ => pure ()

/-- Report the run hypotheses of the goal and how they are made (debugging). -/
elab "keep_debug" : tactic => withMainContext do
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let some t ← keepRunOf? d.type | continue
    let m ← isMatcherApp t
    let info ← if m then do
        let some mapp ← matchMatcherApp? t | pure m!"matcher, no app"
        let ds ← mapp.discrs.mapM fun x => do return m!"{x} : {← inferType x}"
        pure m!"matcher {mapp.matcherName} discrs {ds.toList}"
      else pure m!"head {t.getAppFn}"
    logInfo m!"{d.userName}: {info}"

/-- Clear every run hypothesis `t.run = ok _` once what it says was read:
the closing works on the facts alone, and a large run stays out of every
substitution. -/
elab "keep_clear_runs" : tactic => withMainContext do
  let mut fvs : Array FVarId := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    if (← keepRunOf? d.type).isSome then fvs := fvs.push d.fvarId
  let g ← getMainGoal
  replaceMainGoal [← g.tryClearMany fvs]

/-- One step of `keep_chain` on the main goal: take apart the run named by
`isChain` that can be, answering whether there was one. A bind's first part
is named `keep_part…` (a lifted action, a callback or a step read at once),
its continuation `keep_c…`; a final `pure` puts its answer in place. -/
def keepChainOne (isChain : Name → Bool) (n : Nat) : TacticM Bool := withMainContext do
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    unless isChain d.userName.eraseMacroScopes do continue
    let some t ← keepRunOf? d.type | continue
    let some k ← keepStepOf t | continue
    let c := Name.mkSimple s!"keep_c{n}"
    let part := Name.mkSimple s!"keep_part{n}"
    let g ← getMainGoal
    replaceMainGoal [← g.rename d.fvarId c]
    let h := mkIdent c
    let p := mkIdent part
    match k with
    | 0 | 1 =>
      let lem := mkIdent (if k == 0 then ``Counted.run_bind_inv else ``Counted.run_bind_inv_explicit)
      evalTactic (← `(tactic| obtain ⟨_, _, _, $p:ident, $h:ident, -⟩ := $lem:ident $h:ident))
      for g' in (← getGoals) do
        setGoals [g']
        try evalTactic (← `(tactic| replace $p:ident := Counted.run_lift_ok $p:ident)) catch _ =>
          try evalTactic (← `(tactic| replace $p:ident := Counted.run_storage_ok $p:ident)) catch _ =>
            pure ()
        try evalTactic (← `(tactic| beta_reduce at $h:ident)) catch _ => pure ()
    | 2 => evalTactic (← `(tactic| split at $h:ident))
    | 3 => evalTactic (← `(tactic| first
        | (obtain ⟨keep_eq, -⟩ := Counted.run_pure_value_ok $h:ident; first | subst keep_eq | skip)
        | (obtain ⟨keep_eq, -⟩ := Counted.run_pure_ok $h:ident; first | subst keep_eq | skip)))
    | 4 => evalTactic (← `(tactic| replace $h:ident := Counted.run_lift_ok $h:ident))
    | 5 => evalTactic (← `(tactic| replace $h:ident := Counted.run_storage_ok $h:ident))
    | _ => evalTactic (← `(tactic| clear $h:ident))
    return true
  return false

/-- Take the run `h` apart down to its end on every path: each bind into its
first part (`keep_part…`, kept whole unless a lifted action, a callback or a
step) and its continuation, each `if` and `match` of the continuation into
its branches, a final `pure` into its answer put in place. Unlike
`run_walk`, it walks as far as the run goes. -/
elab "keep_chain " h:ident : tactic => do
  let start := h.getId.eraseMacroScopes
  let isChain : Name → Bool := fun nm => nm == start || nm.toString.startsWith "keep_c"
  let mut todo ← getGoals
  let mut done : List MVarId := []
  let mut n := 0
  let mut fuel := 20000
  while fuel > 0 do
    fuel := fuel - 1
    match todo with
    | [] => break
    | g :: rest =>
      setGoals [g]
      n := n + 1
      if ← keepChainOne isChain n then
        todo := (← getGoals) ++ rest
      else
        done := done ++ [g]
        todo := rest
  setGoals (done ++ todo)

end Counted
