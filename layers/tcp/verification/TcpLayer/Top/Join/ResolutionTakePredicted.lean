import TcpLayer.Top.Join.RowsKeptHost
import TcpLayer.Effect.Arrive.AckWaiter
import TcpLayer.Effect.Ring.StartKept
import TcpLayer.Effect.Tcp.TakePredicted
import TcpLayer.Effect.Tcp.TakePredictedStateAck
import TcpLayer.Effect.Tcp.TakePredictedStateAckDeclined
import TcpLayer.Effect.Tcp.TakePredictedDeclined
import TcpLayer.Lemmas.Walk

/-! Successful header prediction writes only its selected row, through
the ACK and text operations that preserve its resolution waiter. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpEffect

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {origin : Tcp M Bf Rn Rw Ow}

/-- The ring that text was copied into starts where it did: `predict_step` has the fact in the context. -/
local macro_rules
  | `(tactic| keeps_front) => `(tactic| assumption)

open Lean Elab Tactic Meta in
/-- Follow the already successful operation at the head of the equation.
Use the smaller row-effect proof at each native row update. -/
local elab "predict_step " h:ident " from " source:ident " using " mark:ident
    " with " save:ident " at " read:ident : tactic => withMainContext do
  let arg : Term := ⟨h.raw⟩
  let decl ← getLocalDeclFromUserName h.getId
  let some (_, lhs, _) := decl.type.eq? | throwError "missing successful prediction equation"
  let head := lhs.consumeMData.getAppFn
  let markTerm : Term := ⟨mark.raw⟩
  let saveTerm : Term := ⟨save.raw⟩
  let readTerm : Term := ⟨read.raw⟩
  let sourceTerm : Term := ⟨source.raw⟩
  let .const headName _ := head | throwError "prediction equation has no constant head"
  discard <| do
    if headName == ``Aeneas.Std.Result.ok then
      evalTactic (← `(tactic| first
        | (have result := Library.ok_pair_inj $arg
           have answer := result.1
           contradiction)
        | (have result := Library.ok_pair_inj $arg
           rw [← result.2]
           refine RowsKept.of_row_write $saveTerm $markTerm $readTerm rfl (.of_waiter ?_)
           first | keeps_row | assumption |
             (apply Keeps.of_text $(mkIdent `live) (front := ?_); assumption; rfl; rfl; rfl; rfl; exact le_rfl) |
             (exact Keeps.of_text $(mkIdent `live) (.refl _) rfl rfl rfl rfl) |
             (refine HolderKept.trans ?_ (by assumption)
              exact Keeps.of_same rfl rfl (by assumption) id fun _ => id))))
    else if headName == ``Bind.bind || headName == ``Aeneas.Std.bind then
      let operation := lhs.getArg! (lhs.getAppNumArgs - 2)
      let keep := match operation.getAppFn with
        | .const ``fictionet_layer_tcp.arrive.Conn.ack_of_syn _ => some ``ack_of_syn_waiter
        | .const ``fictionet_layer_tcp.arrive.Conn.advance_una _ => some ``advance_una_waiter
        | .const ``fictionet_layer_tcp.arrive.Conn.take_window _ => some ``take_window_waiter
        | .const ``fictionet_layer_tcp.output.Conn.start_wait _ => some ``start_wait_run_waiter
        | .const ``fictionet_layer_tcp.arrive.Conn.after_ack _ => some ``after_ack_waiter
        | .const ``fictionet_layer_tcp.arrive.Conn.update_window_scaled _ => some ``update_window_scaled_waiter
        | .const ``fictionet_layer_tcp.arrive.Conn.text_taken _ => some ``text_taken_waiter
        | _ => none
      if let some frameName := keep then
        evalTactic (← `(tactic| (
          obtain ⟨_, step, $h:ident⟩ := Library.bind_ok_inv $arg
          split_pairs
          have kept := $(mkIdent frameName) step
          have frame : Keeps _ $sourceTerm := kept.trans (by first | assumption | keeps_row |
            (apply Keeps.of_text $(mkIdent `live) (front := ?_); assumption; rfl; rfl; rfl; rfl; exact le_rfl) |
            exact Keeps.of_text $(mkIdent `live) (.refl _) rfl rfl rfl rfl))))
      else
        let opType ← inferType operation
        if operation.isAppOf ``ite && (opType.find? (·.isConstOf ``fictionet_layer_tcp.conn.Sending)).isSome then
          -- The answer to the ACK: the send side it writes back has the FIN it read.
          let context ← getLCtx
          let reads := (collectFVars {} operation).fvarIds.filterMap context.find?
          let some read := reads.find? (·.type.isAppOf ``fictionet_layer_tcp.conn.Conn)
            | throwError "the answer reads no row"
          let readTerm ← Term.exprToSyntax read.toExpr
          evalTactic (← `(tactic| (
            obtain ⟨⟨_, _, _, _, sending, _, _, _⟩, chosen, $h:ident⟩ := Library.bind_ok_inv $arg
            have sentFin : sending.fin = ($readTerm).incarnation.send.fin := by
              clear $h:ident
              rcases TcpLayerWalk.ite_cases chosen with ⟨_, chosen⟩ | ⟨_, chosen⟩
              · obtain ⟨⟨_, _⟩, _, chosen⟩ := Library.bind_ok_inv chosen
                obtain ⟨⟨_, _, _⟩, _, chosen⟩ := Library.bind_ok_inv chosen
                obtain ⟨_, _, chosen⟩ := Library.bind_ok_inv chosen
                obtain ⟨⟨_, _⟩, finRead, chosen⟩ := Library.bind_ok_inv chosen
                obtain ⟨⟨_, _⟩, _, chosen⟩ := Library.bind_ok_inv chosen
                obtain ⟨⟨_, _⟩, _, chosen⟩ := Library.bind_ok_inv chosen
                obtain ⟨_, _, chosen⟩ := Library.bind_ok_inv chosen
                have same := congrArg (·.2.2.2.2.1.fin) (Library.ok_inj chosen)
                refine same.symm.trans ?_
                cases found : ($readTerm).incarnation.send.fin <;> simp only [found] at finRead <;>
                  exact (Library.ok_pair_inj finRead).1.symm
              · obtain ⟨_, _, chosen⟩ := Library.bind_ok_inv chosen
                exact (congrArg (·.2.2.2.2.1.fin) (Library.ok_inj chosen)).symm)))
        else if operation.isAppOf ``ite && opType.getAppArgs.any (·.isAppOf ``fictionet_layer_tcp.conn.Conn) then
          evalTactic (← `(tactic| (
            obtain ⟨started, opened, $h:ident⟩ := Library.bind_ok_inv $arg
            have frame : Keeps started $sourceTerm := by
              split at opened
              · have kept := ack_of_syn_waiter opened
                exact kept
              · rw [← Library.ok_inj opened]
                keeps_row)))
        else if operation.isAppOf ``fictionet_layer_tcp.ring.Ring.copy_into_free then
          evalTactic (← `(tactic| (
            obtain ⟨_, copied, $h:ident⟩ := Library.bind_ok_inv $arg
            split_pairs
            have front := (copy_into_free_start copied).le)))
        else
          evalTactic (← `(tactic| (
            obtain ⟨_, _, $h:ident⟩ := Library.bind_ok_inv $arg
            split_pairs)))
    else if headName == ``ite then
      evalTactic (← `(tactic| (
        have splitRun := TcpLayerWalk.ite_cases $arg
        rcases splitRun with ⟨_, $h:ident⟩ | ⟨_, $h:ident⟩)))
    else if ← isMatcher headName then
      evalTactic (← `(tactic| split at $h:ident))
    else
      throwError "unrecognized prediction step {headName}"
  setGoals (← (← getGoals).mapM fun goal => goal.withContext do
    if (← getLCtx).contains decl.fvarId then goal.tryClear decl.fvarId else pure goal)

private theorem RowsKept.of_same_reads {before after : Tcp M Bf Rn Rw Ow}
    (held : RowsKept mem origin before)
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count after.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows)
    (reads : ∀ i, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows i =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row before.rows i) :
    RowsKept mem origin after :=
  held.trans (.of_reads count fun i => .inl (reads i))

include laws in
theorem RowsKept.of_take_predicted_state_ack
    {before after : Tcp M Bf Rn Rw Ow} {i : Usize} {bytes : Slice U8} {now : U64}
    {out : Option Arrived} (held : RowsKept mem origin before)
    (run : Tcp.take_predicted_state_ack mem before i bytes now = ok (out, after)) :
    RowsKept mem origin after := by
  cases out with
  | none =>
    rcases TcpLayerTakePredictedStateAckDeclined.take_predicted_state_ack_declined
        mem before i bytes now after run with same | ⟨entry, back, read, shape⟩
    · exact held.of_same_rows (congrArg Tcp.rows same)
    · rw [shape]
      cases entry with
      | none => exact held.of_same_rows (laws.keep_vacant_row before.rows i back read)
      | some row => exact held.of_row_write laws read rfl (.of_waiter (.refl _))
  | some answer =>
    have written : ∀ {row X : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw},
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut before.rows i =
          ok (some row, back) → Keeps X row → RowsKept mem origin (predictedHost before back X) := by
      intro row X back read keeps
      unfold predictedHost
      split <;> exact held.of_row_write laws read rfl (.of_waiter keeps)
    have opened : ∀ {rowNow row1 : conn.Conn Bf Rn} {seqWire : U32} {window : U16} {ack : U64},
        PredictedOpened mem rowNow seqWire window ack row1 → Keeps row1 rowNow := by
      intro _ _ _ _ _ o
      cases o with
      | ackOfSyn _ _ step => exact ack_of_syn_waiter step
      | kept _ => exact .refl _
    cases (Tcp.take_predicted_state_ack_effect mem before i bytes now _).mp run with
    | bad_sum _ _ read => exact held.of_row_write laws read rfl (.of_waiter (.refl _))
    | taken_go _ _ read _ _ _ _ _ _ _ _ _ _ o _ advance_ok window_ok after_ok =>
      refine written read (HolderKept.trans ?_ ((after_ack_waiter after_ok).trans
        ((take_window_waiter window_ok).trans ((advance_una_waiter advance_ok :).trans (opened o :)))))
      unfold TcpLayerTopDataGeneralPredictedAckState.owedAfter
        TcpLayerTopDataGeneralPredictedSpec.tsAfter
      split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> exact .refl _
    | taken_other _ _ read _ _ _ _ _ _ _ _ _ _ o _ advance_ok window_ok after_ok =>
      exact written read ((after_ack_waiter after_ok).trans
        ((take_window_waiter window_ok).trans ((advance_una_waiter advance_ok :).trans (opened o :))))

include laws in
theorem RowsKept.of_take_predicted
    {before after : Tcp M Bf Rn Rw Ow} {i : Usize} {bytes : Slice U8} {seq ack w3 w4 : U32}
    {offset header : Usize} {flags : U8} {window : U16} {now : U64} {out : Option Arrived}
    (held : RowsKept mem origin before)
    (run : Tcp.take_predicted mem before i bytes seq ack w3 w4 offset header flags window now =
      ok (out, after)) : RowsKept mem origin after := by
  cases out with
  | none =>
    obtain ⟨_, count, reads⟩ := TcpLayerTakePredictedDeclined.take_predicted_declined_rows
      mem laws.rows before i bytes seq ack w3 w4 offset header flags window now after run
    exact held.of_same_reads count reads
  | some answer =>
    rw [TcpEffect.Tcp.take_predicted_eq] at run
    obtain ⟨⟨entry, back⟩, read, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    cases entry with
    | none =>
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      exact held.of_same_rows (laws.keep_vacant_row before.rows i back read)
    | some row =>
      dsimp only at run
      obtain ⟨⟨state, takes⟩, chosen, run⟩ := Library.bind_ok_inv run
      have sameState : row.incarnation.state = state := by
        cases found : row.incarnation.state <;> simp only [found] at chosen <;>
          exact (Library.ok_pair_inj chosen).1
      subst state
      have live (fast : takes = true) : row.incarnation.state ≠ .Closed := by
        intro closed
        rw [closed, fast] at chosen
        cases (Library.ok_pair_inj chosen).2
      simp only [uncurry_apply_pair] at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨fin, _⟩, finChosen, run⟩ := Library.bind_ok_inv run
      have sameFin : row.incarnation.send.fin = fin := by
        cases found : row.incarnation.send.fin <;> simp only [found] at finChosen <;>
          exact (Library.ok_pair_inj finChosen).1
      subst fin
      simp only [uncurry_apply_pair] at run
      obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      rcases TcpLayerWalk.ite_cases run with ⟨fast, run⟩ | ⟨_, run⟩
      -- Only an ESTABLISHED row is predicted.
      · replace live := live (by simp only [Bool.and_eq_true] at fast; exact fast.1.1.1.1.1.1.1.1.2)
        clear chosen fast
        repeat' first
        | predict_step run from row using held with laws at read
        | simp only [uncurry_apply_pair] at run
      · repeat' first
        | predict_step run from row using held with laws at read
        | apply RowsKept.of_take_predicted_state_ack (laws := laws) (run := run)
          exact held.of_row_write laws read rfl (.of_waiter (.refl _))

#print axioms RowsKept.of_take_predicted_state_ack
#print axioms RowsKept.of_take_predicted

end TcpLayerTopJoin
