import TcpWork.Explore.Rows
import TcpWork.Explore.KeepWalk

/-! # Closing `RowWork` of a row read in the middle of a walk

`row_work_close hRows hT hk` closes `RowWork R E F S X` for a row `X` that
shrinks from a row read (`row_mut`) from a table that keeps the table `hT`
gives `TableWork` of (`table_chain`), or for the row a plan answers
(`hk : ∀ …, RowWork … row → (plan run) → RowWork … p.2.1`) from a row with
`RowWork`. -/

open Lean Meta Elab Tactic

namespace Counted

/-- The facts `row_mut t i = ok x` of the goal, with `x`. -/
def rowMutReads : MetaM (Array (FVarId × Expr)) := do
  let mut out := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).cleanupAnnotations
    let some (_, lhs, rhs) := ty.eq? | continue
    unless lhs.isAppOf `fictionet_core.layer.Rows.row_mut do continue
    unless rhs.isAppOfArity ``Aeneas.Std.Result.ok 2 do continue
    out := out.push (d.fvarId, rhs.getArg! 1)
  return out

partial def rowWorkCloseCore (hr hT : Ident) (hk? : Option Ident) (depth : Nat) :
    TacticM Unit := do
  let reads ← withMainContext rowMutReads
  -- A row read, by a hypothesis `p.1 = some row` when the read is a pair.
  for (hm, x) in reads do
    let hmS ← withMainContext (Term.exprToSyntax (mkFVar hm))
    let mut tries : Array (TSyntax `tactic) := #[]
    if x.isAppOfArity ``Prod.mk 4 then
      tries := tries.push (← `(tactic| refine fictionet_layer_tcp.Counted.TableWork.read $hr
        (fictionet_layer_tcp.Counted.TableWork.keeps $hT ?_) $hmS ?_))
    else
      let hos ← withMainContext do
        let mut hos := #[]
        for d in (← getLCtx) do
          if d.isImplementationDetail then continue
          let ty := (← instantiateMVars d.type).cleanupAnnotations
          let some (_, l, _) := ty.eq? | continue
          if l.isAppOfArity ``Prod.fst 3 && l.getArg! 2 == x then
            hos := hos.push (← Term.exprToSyntax (mkFVar d.fvarId))
        return hos
      for ho in hos do
        tries := tries.push (← `(tactic| refine fictionet_layer_tcp.Counted.TableWork.read_pair $hr
          (fictionet_layer_tcp.Counted.TableWork.keeps $hT ?_) $hmS $ho ?_))
    for t in tries do
      let s ← saveState
      try
        evalTactic (← `(tactic| focus
          $t:tactic
          table_chain $hr
          all_goals keep_unfold
          all_goals omega))
        return
      catch _ => s.restore
  -- The row a plan answers.
  if let some hk := hk? then
    if depth > 0 then
      let runs ← withMainContext do
        let mut runs := #[]
        for d in (← getLCtx) do
          if d.isImplementationDetail then continue
          if let some t ← keepRunOf? d.type then
            if t.getAppFn.isFVar then runs := runs.push (← Term.exprToSyntax (mkFVar d.fvarId))
        return runs
      for hrun in runs do
        let s ← saveState
        try
          evalTactic (← `(tactic| refine $hk _ _ _ _ _ _ _ ?_ $hrun))
          rowWorkCloseCore hr hT hk? (depth - 1)
          return
        catch _ => s.restore
  throwError "row_work_close: no read gives it"

syntax "row_work_close " ident ident (ident)? : tactic

elab_rules : tactic
  | `(tactic| row_work_close $hr:ident $hT:ident $[$hk:ident]?) =>
    rowWorkCloseCore hr hT hk 2

end Counted
