import Library
import TcpWork.Keep.Walk

/-! # Taking a translated function's run apart for what it keeps

`shrink_walk h [l₁, …]` takes apart `h : f … = ok r`, the run of a
translated function (its body put in place by its effect lemma): a bind
into the run of its first part and the rest, an `if` or a `match` into its
branches, a final `ok v` into `r := v`. A first part that gives a row, a
host or a table is taken apart the same way; a call is read by the first
of the lemmas `lᵢ` that takes its run (a callee's frame: what it keeps of
the row or the table), and a call no lemma takes is kept as it is (a row
read for writing, for `table_chain`). Each path ends with the goal and the
facts the lemmas gave. -/

open Lean Meta Elab Tactic

namespace Counted

/-- The left side of `h : x = ok _`. -/
def swLhs? (ty : Expr) : MetaM (Option Expr) := do
  let ty := (← instantiateMVars ty).cleanupAnnotations
  let some (_, lhs, rhs) := ty.eq? | return none
  unless rhs.isAppOfArity ``Aeneas.Std.Result.ok 2 do return none
  return some lhs.headBeta

/-- The first part of a bind, and the type of what it gives. -/
def swBind? (t : Expr) : Option (Expr × Expr) :=
  if t.isAppOfArity ``Aeneas.Std.bind 4 then some (t.getArg! 2, t.getArg! 0)
  else if t.isAppOfArity ``Bind.bind 6 then some (t.getArg! 4, t.getArg! 2)
  else none

/-- Whether a value of type `ty` may hold a row, a host or a row table (a
type of the memory, a variable): what a step keeps is read off such
values. -/
def swRelevant (ty : Expr) : MetaM Bool := do
  let ty ← instantiateMVars ty
  return (ty.find? fun e => e.isConstOf `fictionet_layer_tcp.conn.Conn ||
    e.isConstOf `fictionet_layer_tcp.Tcp || e.isFVar).isSome

/-- When `m` is a `match` on a TCP state and gives a pair whose first part is
a state (`ty`), that state. -/
def swStateDiscr? (m ty : Expr) : MetaM (Option Expr) := do
  let ty ← whnfR (← instantiateMVars ty)
  unless ty.isAppOfArity ``Prod 2 do return none
  unless (← whnfR (ty.getArg! 0)).isConstOf `fictionet_layer_tcp.conn.State do return none
  let some mapp ← matchMatcherApp? m | return none
  let some discr := mapp.discrs[0]? | return none
  unless (← whnfR (← inferType discr)).isConstOf `fictionet_layer_tcp.conn.State do return none
  return some discr

/-- Whether `t` branches: an `if` or a `match`. -/
def swBranch (t : Expr) : MetaM Bool := do
  return t.isAppOfArity ``ite 5 || t.isAppOfArity ``dite 5 || (← isMatcherApp t)

/-- One step on the main goal: take apart the first chain hypothesis
(`sw_c…`) that can be. Answers whether there was one. -/
def swOne (lems : Array (Term × Option Name)) (n : Nat) (dbg : Bool := false) : TacticM Bool := withMainContext do
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    unless d.userName.eraseMacroScopes.toString.startsWith "sw_c" do continue
    let some lhs ← swLhs? d.type | continue
    let g ← getMainGoal
    let c := Name.mkSimple s!"sw_c{n}"
    replaceMainGoal [← g.rename d.fvarId c]
    let h := mkIdent c
    if dbg then
      let br ← swBranch lhs
      let k := if (swBind? lhs).isSome then "bind" else if br then "branch"
        else if lhs.isAppOfArity ``Aeneas.Std.Result.ok 2 then "ok" else if lhs.isLet then "let"
        else s!"call {lhs.getAppFn.constName?}"
      let txt := (toString (← ppExpr lhs)).take 400
      IO.eprintln s!"sw step {n} goals {(← getGoals).length} {k} hb {← IO.getNumHeartbeats} name {d.userName}: {txt}"
    if let some (m, α) := swBind? lhs then
      let part := mkIdent (Name.mkSimple s!"sw_c{n}p")
      let v := mkIdent (Name.mkSimple s!"sw_v{n}")
      let rest := mkIdent (Name.mkSimple s!"sw_c{n}r")
      evalTactic (← `(tactic| obtain ⟨$v:ident, $part:ident, $rest:ident⟩ :=
        Library.bind_ok_inv $h:ident))
      evalTactic (← `(tactic| clear $h:ident))
      unless ← swRelevant α do
        -- A `match` on a TCP state giving the state first: what it gives
        -- first is the state.
        if let some discr ← swStateDiscr? m α then
          let st := mkIdent (Name.mkSimple s!"sw_s{n}")
          let dS ← Term.exprToSyntax discr
          let s ← saveState
          try
            evalTactic (← `(tactic| have $st:ident : Prod.fst $v:ident = $dS := by
              split at $part:ident <;>
                (have sw_e := Library.ok_inj $part:ident; subst sw_e; exact Eq.symm ‹_›)))
          catch _ => s.restore
        evalTactic (← `(tactic| clear $part:ident))
      return true
    -- An `if`: by its condition, the branch put in place at the head only
    -- (`split` would rewrite the condition all through the rest of the run).
    if lhs.isAppOfArity ``ite 5 || lhs.isAppOfArity ``dite 5 then
      let cS ← Term.exprToSyntax (lhs.getArg! 1)
      let hc := mkIdent (Name.mkSimple s!"sw_i{n}")
      if lhs.isAppOfArity ``ite 5 then
        evalTactic (← `(tactic| (by_cases $hc:ident : $cS) <;>
          first | rw [ite_eq_left $hc:ident] at $h:ident | rw [ite_eq_right $hc:ident] at $h:ident))
      else
        evalTactic (← `(tactic| (by_cases $hc:ident : $cS) <;>
          first | rw [dite_eq_left $hc:ident] at $h:ident | rw [dite_eq_right $hc:ident] at $h:ident))
      return true
    if ← swBranch lhs then
      evalTactic (← `(tactic| split at $h:ident))
      return true
    -- A pattern `let (a, b) ← …` of the translation: the rest applied to the
    -- two parts of what the first part gave (`uncurry f p` is `f p.1 p.2`).
    if lhs.isAppOfArity ``Aeneas.Std.uncurry 5 then
      let f := lhs.getArg! 3
      let p := lhs.getArg! 4
      let (a, b) ← if p.isAppOfArity ``Prod.mk 4 then pure (p.getArg! 2, p.getArg! 3)
        else pure (← mkAppM ``Prod.fst #[p], ← mkAppM ``Prod.snd #[p])
      let some (_, _, rhs) := (← instantiateMVars d.type).cleanupAnnotations.eq? | return false
      let newTy ← mkEq (f.beta #[a, b]) rhs
      let g ← getMainGoal
      replaceMainGoal [← g.replaceLocalDeclDefEq d.fvarId newTy]
      return true
    if lhs.isAppOfArity ``Aeneas.Std.Result.ok 2 then
      let e := mkIdent (Name.mkSimple s!"sw_e{n}")
      evalTactic (← `(tactic| have $e:ident := Library.ok_inj $h:ident))
      evalTactic (← `(tactic| clear $h:ident))
      try evalTactic (← `(tactic| subst $e:ident)) catch _ => pure ()
      return true
    if lhs.isLet || lhs.isAppOf ``letFun then
      evalTactic (← `(tactic| dsimp only at $h:ident))
      return true
    -- A call: read by the first lemma that takes it, else kept for later
    -- readers under a name the walk passes over.
    let f := mkIdent (Name.mkSimple s!"sw_f{n}")
    let head := lhs.getAppFn.constName?
    for (l, lh) in lems do
      unless head.isSome && head == lh do continue
      let s ← saveState
      try
        evalTactic (← `(tactic| have $f:ident := $l $h:ident))
        evalTactic (← `(tactic| clear $h:ident))
        return true
      catch _ => s.restore
    withMainContext do
      let some d' := (← getLCtx).findFromUserName? c | return
      let g ← getMainGoal
      replaceMainGoal [← g.rename d'.fvarId (Name.mkSimple s!"sw_k{n}")]
    return true
  return false

/-- Take apart the chain hypotheses of every goal, as far as they go. -/
def swWalk (lems : Array (Term × Option Name)) (dbg : Bool := false) : TacticM Unit := do
  let mut fuel := 20000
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
      if ← swOne lems n dbg then
        todo := (← getGoals) ++ rest
      else
        done := done ++ [g]
        todo := rest
  setGoals (done ++ todo)

syntax "shrink_walk " ident " [" term,* "]" : tactic
syntax "shrink_walk_dbg " ident " [" term,* "]" : tactic

def swElab (h : Ident) (lems : Array Term) (dbg : Bool) : TacticM Unit := do
    let g ← getMainGoal
    let some d := (← g.getDecl).lctx.findFromUserName? h.getId |
      throwError "shrink_walk: no hypothesis {h}"
    replaceMainGoal [← g.rename d.fvarId `sw_c0]
    let heads : Array (Term × Option Name) ← lems.mapM fun (l : Term) => withMainContext do
      try
        withoutModifyingState do
          let e ← Term.elabTerm l none
          Term.synthesizeSyntheticMVarsNoPostponing
          let (args, _, _) ← forallMetaTelescopeReducing (← inferType e)
          let some last := args.back? | return (l, none)
          let some lhs ← swLhs? (← inferType last) | return (l, none)
          return (l, lhs.getAppFn.constName?)
      catch _ => return (l, none)
    if dbg then IO.eprintln s!"sw heads {heads.map (·.2)}"
    swWalk heads dbg

elab_rules : tactic
  | `(tactic| shrink_walk $h:ident [$lems,*]) => swElab h lems.getElems false
  | `(tactic| shrink_walk_dbg $h:ident [$lems,*]) => swElab h lems.getElems true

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

end Counted
