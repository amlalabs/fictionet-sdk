import CoreProofs.Lemmas.CountedBound

/-! # What the runs of a goal keep

`keep_saturate` adds, for each run hypothesis `t.run = ok (r, c)` of a twin
`f` with a lemma `f.keeps`, what `f.keeps` says of it (each part of a
conjunction on its own): a twin's `keeps` lemma takes the run as its last
argument. `keep_arith` adds what sums and differences of machine integers
say; `keep_unfold` unfolds the facts the closing reads (`Shrinks`, `Grows`,
`RowWork`) for `omega`. `keep_state_subst` puts a TCP state in place of the
state a twin's `match` on it answers first; `keep_walk` proves what a twin
keeps of a row from its run with these. -/

open Lean Meta Elab Tactic

namespace Counted

/-- The twin `t` of a hypothesis `t.run = ok _`. -/
def keepRunOf? (ty : Expr) : MetaM (Option Expr) := do
  let ty := (← instantiateMVars ty).cleanupAnnotations
  let some (_, lhs, _) := ty.eq? | return none
  unless lhs.isAppOfArity ``Counted.C.run 2 do return none
  return some (lhs.getArg! 1).headBeta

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

/-- A conjunction's parts, with their proofs. -/
partial def keepParts (pf ty : Expr) : List (Expr × Expr) :=
  if ty.isAppOfArity ``And 2 then
    let a := ty.getArg! 0
    let b := ty.getArg! 1
    keepParts (mkApp3 (mkConst ``And.left) a b pf) a ++
      keepParts (mkApp3 (mkConst ``And.right) a b pf) b
  else [(pf, ty)]

/-- For each run of a twin `f` with a lemma `f.keeps`, add what `f.keeps` says
of it; for each run of a function variable `F`, what a hypothesis
`∀ …, (F …).run = ok _ → P` says of it. A conjunction adds each part. -/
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
          let n := c ++ `keeps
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
          for (pf', body') in keepParts pf body do
            let g' ← g.assert `kept body' pf'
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

/-- The facts the closing reads, unfolded: each `Shrinks`, `Grows`, `RowWork` or
`TableKeeps` hypothesis by its definition, each equation of pairs by its
parts, each equation `x.1 = st` of a state put in place; then the goal. -/
elab "keep_unfold" : tactic => do
  let ds ← withMainContext do return (← getLCtx).decls.toList.filterMap id
  let mut n := 0
  let mut facts : Array Ident := #[]
  let mut states : Array Ident := #[]
  for d in ds do
    if d.isImplementationDetail then continue
    let ty := (← withMainContext (instantiateMVars d.type)).cleanupAnnotations
    let isFact := ty.isAppOf `fictionet_layer_tcp.Counted.Shrinks ||
      ty.isAppOf `fictionet_layer_tcp.Counted.Grows ||
      ty.isAppOf `fictionet_layer_tcp.Counted.RunsGrows ||
      ty.isAppOf `fictionet_layer_tcp.Counted.FlightGrows ||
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
    mkIdent `fictionet_layer_tcp.Counted.Grows, mkIdent `fictionet_layer_tcp.Counted.RunsGrows,
    mkIdent `fictionet_layer_tcp.Counted.FlightGrows, mkIdent `Nat.add_zero,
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

/-- For each run of a `match` on a TCP state answering a pair whose first
part is a state variable `x` (`let (x, b) ← match st with | X => pure (X, …)
| …`), prove `x = st` and put `st` in place of `x`. -/
elab "keep_state_subst" : tactic => do
  let ds ← withMainContext do return (← getLCtx).decls.toList.filterMap id
  let mut done := false
  for d in ds do
    if d.isImplementationDetail then continue
    let found ← withMainContext do
      let some t ← keepRunOf? d.type | return none
      let some mapp ← matchMatcherApp? t | return none
      let some discr := mapp.discrs[0]? | return none
      unless (← whnfR (← inferType discr)).isConstOf `fictionet_layer_tcp.conn.State do
        return none
      let ty := (← instantiateMVars d.type).cleanupAnnotations
      let some (_, _, rhs) := ty.eq? | return none
      unless rhs.isAppOfArity ``Aeneas.Std.Result.ok 2 do return none
      let pr := rhs.getArg! 1
      unless pr.isAppOfArity ``Prod.mk 4 do return none
      let a := pr.getArg! 2
      unless a.isAppOfArity ``Prod.mk 4 do return none
      let x := a.getArg! 2
      unless x.isFVar do return none
      return some (x, discr)
    let some (x, discr) := found | continue
    let s ← saveState
    try
      withMainContext do
        let h := mkIdent (← mkFreshUserName `ks_h)
        let g ← getMainGoal
        replaceMainGoal [← g.rename d.fvarId h.getId]
        let xS ← Term.exprToSyntax x
        let dS ← Term.exprToSyntax discr
        let e := mkIdent (← mkFreshUserName `ks_e)
        evalTactic (← `(tactic| have $e:ident : $xS = $dS := by
          split at $h:ident <;>
            (obtain ⟨ks_v, -⟩ := _root_.Counted.run_pure_value_ok $h:ident
             simp only [Prod.mk.injEq] at ks_v
             first
               | (obtain ⟨⟨rfl, -⟩, -⟩ := ks_v; exact Eq.symm ‹_›)
               | (obtain ⟨rfl, -⟩ := ks_v; exact Eq.symm ‹_›)
               | simp at ks_v)))
        evalTactic (← `(tactic| subst $e:ident))
      done := true
    catch _ => s.restore
  unless done do throwError "keep_state_subst: no state match"

/-- Whether a value of type `ty` holds what a plan reads of a row: a row, its
incarnation, its state, a run table or a flight. -/
def keepRelevant (ty : Expr) : MetaM Bool := do
  let ty ← instantiateMVars ty
  return (ty.find? fun e => e.isConstOf `fictionet_layer_tcp.conn.Conn ||
    e.isConstOf `fictionet_layer_tcp.conn.Incarnation ||
    e.isConstOf `fictionet_layer_tcp.conn.State ||
    e.isConstOf `fictionet_layer_tcp.assemble.Runs ||
    e.isConstOf `fictionet_layer_tcp.flight.Flight).isSome

/-- The first run `t.run = ok (v, c)` of the goal that is not a call (a bind,
an `if`, a `match` or a `pure`) and gives what a plan reads, with `t` and `v`. -/
def keepPart? : MetaM (Option (LocalDecl × Expr × Expr)) := do
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    if d.userName.eraseMacroScopes.toString.startsWith "kp_done" then continue
    let ty := (← instantiateMVars d.type).cleanupAnnotations
    let some t ← keepRunOf? ty | continue
    let t := t.headBeta
    let walkable := t.isAppOfArity ``Bind.bind 6 || t.isAppOfArity ``Counted.C.bind 4 ||
      t.isAppOfArity ``ite 5 || t.isAppOfArity ``dite 5 ||
      t.isAppOfArity ``Counted.C.pure 2 || t.isAppOfArity ``Pure.pure 4 ||
      (← isMatcherApp t)
    unless walkable do continue
    let some (_, _, rhs) := ty.eq? | continue
    unless rhs.isAppOfArity ``Aeneas.Std.Result.ok 2 do continue
    let pr := rhs.getArg! 1
    unless pr.isAppOfArity ``Prod.mk 4 do continue
    let v := pr.getArg! 2
    unless ← keepRelevant (← inferType v) do continue
    return some (d, t, v)
  return none

/-- The state a `match` on a TCP state answers first (`match st with | X =>
pure (X, …) | …`), when `t` is one: `st`. -/
def keepStateMatch? (t v : Expr) : MetaM (Option Expr) := do
  let some mapp ← matchMatcherApp? t | return none
  let some discr := mapp.discrs[0]? | return none
  unless (← whnfR (← inferType discr)).isConstOf `fictionet_layer_tcp.conn.State do return none
  let vty ← whnfR (← inferType v)
  unless vty.isAppOfArity ``Prod 2 do return none
  unless (← whnfR (vty.getArg! 0)).isConstOf `fictionet_layer_tcp.conn.State do return none
  return some discr

/-- Take apart, in every goal, the runs that are not calls and give what a
plan reads: a `pure` puts its value in place, a `match` on a TCP state
answering the state first gives `v.1 = st`, and any other is taken apart
by `run_walk`, path by path. The runs of calls are left for `keep_saturate`. -/
elab "keep_parts" : tactic => do
  let mut todo ← getGoals
  let mut done : Array MVarId := #[]
  let mut n := 0
  while true do
    match todo with
    | [] => break
    | g :: rest =>
      todo := rest
      if n > 4000 then
        done := done.push g
        continue
      n := n + 1
      let some (d, t, v) ← g.withContext keepPart? | done := done.push g; continue
      let hn := Name.mkSimple s!"kp_h{n}"
      let h := mkIdent hn
      let g ← g.rename d.fvarId hn
      setGoals [g]
      let isPure := t.isAppOfArity ``Counted.C.pure 2 || t.isAppOfArity ``Pure.pure 4
      if isPure then
        let e := mkIdent (Name.mkSimple s!"kp_e{n}")
        evalTactic (← `(tactic| obtain ⟨$e:ident, -⟩ := _root_.Counted.run_pure_ok $h:ident))
        evalTactic (← `(tactic| try clear $h:ident))
        evalTactic (← `(tactic| first | subst $e:ident | cases $e:ident | skip))
        todo := (← getGoals) ++ todo
        continue
      if let some discr ← g.withContext (keepStateMatch? t v) then
        let s ← saveState
        try
          let (vS, dS) ← g.withContext do
            return (← Term.exprToSyntax v, ← Term.exprToSyntax discr)
          let e := mkIdent (Name.mkSimple s!"kp_s{n}")
          evalTactic (← `(tactic| have $e:ident : Prod.fst $vS = $dS := by
            split at $h:ident <;>
              (obtain ⟨kp_v, -⟩ := _root_.Counted.run_pure_value_ok $h:ident
               first | subst kp_v | cases kp_v
               first | rfl | exact Eq.symm ‹_›)))
          evalTactic (← `(tactic| clear $h:ident))
          evalTactic (← `(tactic| try dsimp only at $e:ident))
          evalTactic (← `(tactic| try subst $e:ident))
          todo := (← getGoals) ++ todo
          continue
        catch _ => s.restore
      let s ← saveState
      try
        evalTactic (← `(tactic| run_walk $h:ident))
        let gs ← getGoals
        let mut out := []
        for g' in gs do
          -- The part's own run, at the end of each path, is a call or a
          -- `pure`; a call is left as it is under a name the walk passes over.
          -- `run_walk` keeps the runs it took apart, under the same name:
          -- only the last is read.
          let g' ← g'.withContext do
            let lctx ← getLCtx
            let some last := lctx.findFromUserName? hn | pure g'
            let mut g' := g'
            for d' in lctx do
              if d'.userName == hn && d'.fvarId != last.fvarId then g' ← g'.tryClear d'.fvarId
            pure g'
          let g'' ← g'.withContext do
            match (← getLCtx).findFromUserName? hn with
            | some d' =>
              let some t' ← keepRunOf? d'.type | pure g'
              let t' := t'.headBeta
              if t'.isAppOfArity ``Counted.C.pure 2 || t'.isAppOfArity ``Pure.pure 4 then pure g'
              else g'.rename d'.fvarId (Name.mkSimple s!"kp_done{n}")
            | none => pure g'
          out := out ++ [g'']
        if out == [g] then
          let g ← g.rename d.fvarId (Name.mkSimple s!"kp_done{n}")
          todo := g :: todo
        else
          todo := out ++ todo
      catch _ =>
        s.restore
        let g ← g.rename d.fvarId (Name.mkSimple s!"kp_done{n}")
        todo := g :: todo
  setGoals done.toList

/-- `keep_walk h`: what a twin keeps of a row, from its run `h` taken apart
path by path (`keep_parts`). At each path's end the row it
answers is put in place, and what the twins it called keep (`keep_saturate`)
and the TCP states its `match`es answer close the goal by `omega`, unfolded
(`keep_unfold`). -/
macro "keep_walk " _h:ident : tactic => `(tactic| (
  keep_parts
  all_goals keep_saturate
  all_goals (try keep_state_subst)
  all_goals keep_unfold
  all_goals omega))

end Counted
