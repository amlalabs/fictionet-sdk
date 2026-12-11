import CoreProofs.Lemmas.CountedBound

/-! # What the runs of a goal keep

`keep_saturate` adds, for each run hypothesis `t.run = ok (r, c)` of a twin
`f` with a lemma `f.keep`, what `f.keep` says of it: a twin's `keep` lemma
takes the run as its one explicit argument. `keep_arith` adds what sums and
differences of machine integers say; `keep_unfold` unfolds the facts the
closing reads (`Shrinks`, `RowWork`) for `omega`. -/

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

/-- The facts the closing reads, unfolded: each `Shrinks`, `RowWork` or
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

end Counted
