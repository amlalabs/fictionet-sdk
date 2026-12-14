import TcpLayer.Top.Join.ResolutionTrace
import TcpLayer.Effect.Arrive.AckWaiter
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
  {laws : TcpStorageLaws mem} {waits : Nat → Option Nat}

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
           refine WaitersAccounted.of_row_write (laws := $saveTerm) $markTerm $readTerm rfl (Or.inr ?_)
           first | rfl | assumption)))
    else if headName == ``Bind.bind || headName == ``Aeneas.Std.bind then
      let operation := lhs.getArg! (lhs.getAppNumArgs - 2)
      let keep := match operation.getAppFn with
        | .const ``fictionet_layer_tcp.arrive.Conn.ack_of_syn _ => some ``ack_of_syn_waiter
        | .const ``fictionet_layer_tcp.arrive.Conn.advance_una _ => some ``advance_una_waiter
        | .const ``fictionet_layer_tcp.arrive.Conn.take_window _ => some ``take_window_waiter
        | .const ``fictionet_layer_tcp.arrive.Conn.after_ack _ => some ``after_ack_waiter
        | .const ``fictionet_layer_tcp.arrive.Conn.update_window_scaled _ => some ``update_window_scaled_waiter
        | .const ``fictionet_layer_tcp.arrive.Conn.text_taken _ => some ``text_taken_waiter
        | _ => none
      if let some frameName := keep then
        evalTactic (← `(tactic| (
          obtain ⟨_, step, $h:ident⟩ := Library.bind_ok_inv $arg
          split_pairs
          have kept := $(mkIdent frameName) step
          have frame : waiter _ = waiter $sourceTerm := kept.trans (by first | assumption | rfl))))
      else
        let opType ← inferType operation
        if operation.isAppOf ``ite && opType.getAppArgs.any (·.isAppOf ``fictionet_layer_tcp.conn.Conn) then
          evalTactic (← `(tactic| (
            obtain ⟨started, opened, $h:ident⟩ := Library.bind_ok_inv $arg
            have frame : waiter started = waiter $sourceTerm := by
              split at opened
              · have kept := ack_of_syn_waiter opened
                exact kept
              · rw [← Library.ok_inj opened]
                rfl)))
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

private theorem WaitersAccounted.of_same_reads {before after : Tcp M Bf Rn Rw Ow}
    (accounted : WaitersAccounted (mem := mem) before waits)
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count after.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows)
    (reads : ∀ i, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows i =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row before.rows i) :
    WaitersAccounted (mem := mem) after waits := by
  intro i row present marked
  apply accounted i row _ marked
  simpa only [SlotSome, count, reads] using present

include laws in
theorem WaitersAccounted.of_take_predicted_state_ack
    {before after : Tcp M Bf Rn Rw Ow} {i : Usize} {bytes : Slice U8} {now : U64}
    {out : Option Arrived} (accounted : WaitersAccounted (mem := mem) before waits)
    (run : Tcp.take_predicted_state_ack mem before i bytes now = ok (out, after)) :
    WaitersAccounted (mem := mem) after waits := by
  cases out with
  | none =>
    rcases TcpLayerTakePredictedStateAckDeclined.take_predicted_state_ack_declined
        mem before i bytes now after run with same | ⟨entry, back, read, shape⟩
    · exact accounted.of_same_rows (congrArg Tcp.rows same)
    · rw [shape]
      cases entry with
      | none => exact accounted.of_same_rows (laws.keep_vacant_row before.rows i back read)
      | some row => exact accounted.of_row_write (laws := laws) read rfl (Or.inr rfl)
  | some answer =>
    rw [TcpEffect.Tcp.take_predicted_state_ack_eq] at run
    by_cases short : bytes.len < fictionet_proto_tcp.segment.FIXED_LEN
    · rw [ite_eq_left short] at run
      have different := (Library.ok_pair_inj run).1
      cases different
    rw [ite_eq_right short] at run
    simp only [lift, bind_ok] at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨entry, back⟩, read, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    cases entry with
    | none =>
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      exact accounted.of_same_rows (laws.keep_vacant_row before.rows i back read)
    | some row =>
      dsimp only at run
      repeat' first
      | predict_step run from row using accounted with laws at read
      | simp only [uncurry_apply_pair] at run

include laws in
theorem WaitersAccounted.of_take_predicted
    {before after : Tcp M Bf Rn Rw Ow} {i : Usize} {bytes : Slice U8} {seq ack w3 w4 : U32}
    {offset header : Usize} {flags : U8} {window : U16} {now : U64} {out : Option Arrived}
    (accounted : WaitersAccounted (mem := mem) before waits)
    (run : Tcp.take_predicted mem before i bytes seq ack w3 w4 offset header flags window now =
      ok (out, after)) : WaitersAccounted (mem := mem) after waits := by
  cases out with
  | none =>
    obtain ⟨_, count, reads⟩ := TcpLayerTakePredictedDeclined.take_predicted_declined_rows
      mem laws.rows before i bytes seq ack w3 w4 offset header flags window now after run
    exact accounted.of_same_reads count reads
  | some answer =>
    rw [TcpEffect.Tcp.take_predicted_eq] at run
    obtain ⟨⟨entry, back⟩, read, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    cases entry with
    | none =>
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      exact accounted.of_same_rows (laws.keep_vacant_row before.rows i back read)
    | some row =>
      dsimp only at run
      repeat' first
      | predict_step run from row using accounted with laws at read
      | apply WaitersAccounted.of_take_predicted_state_ack (laws := laws) (run := run)
        exact accounted.of_row_write (laws := laws) read rfl (Or.inr rfl)
      | simp only [uncurry_apply_pair] at run

#print axioms WaitersAccounted.of_take_predicted_state_ack
#print axioms WaitersAccounted.of_take_predicted

end TcpLayerTopJoin
