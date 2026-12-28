import StackProofs.Top.Glue.PollPublicTcpLoopbackFinServerClose
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinSecondReached
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Native.ArriveFinCloseWait
import TcpLayer.Lemmas.Data.General.Predicted.LiftAt
import TcpLayer.Effect.Arrive.ArriveFin
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskEval

/-! # The native empty reverse FIN on a FinWait2 loopback client -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp TcpEffect
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

/-- Exact fields retained through the native empty FIN receive. The refresh
sets COLD_TX from the actual TX conditions of the row with empty early data. -/
structure LoopbackReverseFinRowFrame (before after : LoopbackTcpRow) : Prop where
  ends : after.incarnation.ends = before.incarnation.ends
  txSum : after.incarnation.tx_base_sum = before.incarnation.tx_base_sum
  txMax : after.incarnation.tx_max_len = before.incarnation.tx_max_len
  retry : after.flight = before.flight
  idle : after.incarnation.idle = before.incarnation.idle
  resend : after.incarnation.resend = before.incarnation.resend
  keepAlive : after.incarnation.keep_alive_owed = before.incarnation.keep_alive_owed
  now : after.now = before.now
  cold : TcpLayerTopInv.coldTx before = false → after.incarnation.cold_mask &&& conn.COLD_TX = 0#u8

private theorem refresh_cold_tx_clear (row : LoopbackTcpRow)
    (warm : TcpLayerTopInv.coldTx row = false) :
    ∃ refreshed, conn.Conn.refresh_cold_mask bRef bMut eRef eMut row = ok refreshed ∧
      refreshed = { row with incarnation.cold_mask := refreshed.incarnation.cold_mask } ∧
      refreshed.incarnation.cold_mask &&& conn.COLD_TX = 0#u8 := by
  obtain ⟨rx, shifted, run, _, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_eval bRef bMut eRef eMut row
  refine ⟨_, run, rfl, ?_⟩
  rw [warm]
  cases known : TcpLayerTopInv.coldRx row <;> rw [known] at shifted
  · have zero : rx = 0#u8 := (Result.ok_injective shifted).symm
    rw [zero]
    apply UScalar.eq_of_val_eq
    simp only [UScalar.val_and, UScalar.val_or]
    rw [conn.COLD_TX_val, conn.COLD_DEFERRED_val, conn.COLD_IW_val, conn.COLD_LIMITED_val]
    change ((0 ||| 0 ||| (row.incarnation.cold_mask.val &&& ((4 ||| 8) ||| 16))) &&& 1) = 0
    rw [Nat.zero_or, Nat.zero_or, Nat.and_assoc]
    change row.incarnation.cold_mask.val &&& 0 = 0
    exact Nat.and_zero _
  · have two : rx = 2#u8 := (Result.ok_injective shifted).symm
    rw [two]
    apply UScalar.eq_of_val_eq
    simp only [UScalar.val_and, UScalar.val_or]
    rw [conn.COLD_TX_val, conn.COLD_DEFERRED_val, conn.COLD_IW_val, conn.COLD_LIMITED_val]
    change ((0 ||| 2 ||| (row.incarnation.cold_mask.val &&& ((4 ||| 8) ||| 16))) &&& 1) = 0
    rw [Nat.zero_or, Nat.and_or_distrib_right, Nat.and_assoc]
    change 0 ||| (row.incarnation.cold_mask.val &&& 0) = 0
    rw [Nat.and_zero, Nat.zero_or]

private theorem reverse_fin_refresh (row : LoopbackTcpRow) (next : U64) :
    let ready : LoopbackTcpRow := { row with
      incarnation.recv := { row.incarnation.recv with next, fin := true }
      early := { row.early with len := 0#usize, dropped := 0#u64 } }
    ∃ refreshed, conn.Conn.refresh_cold_mask bRef bMut eRef eMut ready = ok refreshed ∧
      refreshed = { ready with incarnation.cold_mask := refreshed.incarnation.cold_mask } ∧
      (TcpLayerTopInv.coldTx row = false → refreshed.incarnation.cold_mask &&& conn.COLD_TX = 0#u8) := by
  intro ready
  obtain ⟨mask, run, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec bRef bMut eRef eMut ready
  refine ⟨_, run, rfl, ?_⟩
  intro warm
  have warmReady : TcpLayerTopInv.coldTx ready = false := by
    simp only [TcpLayerTopInv.coldTx, conn.Conn.tos, conn.Conn.hop_limit, conn.Conn.ecn, conn.Conn.agreed,
      conn.Conn.send_cold, conn.Conn.congestion, conn.Conn.state, conn.Conn.send, Bool.or_eq_false_iff] at warm ⊢
    exact ⟨⟨warm.1.1, rfl⟩, warm.2⟩
  obtain ⟨refreshed, coldRun, _, clear⟩ := refresh_cold_tx_clear ready warmReady
  exact (Result.ok_injective (run.symm.trans coldRun)).symm ▸ clear

/-- Run native arrive_text on the empty in-window reverse FIN. It consumes
one receive sequence number and enters TimeWait with the native 2MSL timer. -/
theorem loopback_native_receive_reverse_fin_at_next_with_frame
    (row : LoopbackTcpRow) (segment : arrive.Seg) (bytes : Slice U8)
    (waiting : row.incarnation.state = .FinWait2)
    (fresh : row.incarnation.recv.fin = false)
    (inside : row.incarnation.recv.next < row.incarnation.recv.edge)
    (space : 2 ^ 32 ≤ row.incarnation.recv.next.val)
    (nextBound : row.incarnation.recv.next.val + 1 < seq.LIMIT.val)
    (wireSequence : seq.wire row.incarnation.recv.next = ok segment.seq)
    (flags : segment.flags = arrive.ACK ||| arrive.FIN)
    (empty : segment.text = 0#usize) :
    ∃ after,
      arrive.Conn.arrive_text bRef bMut eRef eMut row segment bytes = ok after ∧
      after.incarnation.state = .TimeWait ∧
      after.incarnation.recv.next.val = row.incarnation.recv.next.val + 1 ∧
      after.incarnation.recv.fin = true ∧ after.incarnation.ack_owed = true ∧
      after.incarnation.recv.edge = row.incarnation.recv.edge ∧
      after.recv_buffer = row.recv_buffer ∧ after.send_buffer = row.send_buffer ∧
      after.incarnation.send = row.incarnation.send ∧
      after.incarnation.agreed = row.incarnation.agreed ∧
      after.generation = row.generation ∧ after.orphaned = row.orphaned ∧
      after.reports = row.reports ∧ after.reset = row.reset ∧
      after.incarnation.timers.retransmit = seq.FAR ∧ after.incarnation.timers.ack = seq.FAR ∧
      after.incarnation.timers.persist = seq.FAR ∧ after.incarnation.timers.idle = seq.FAR ∧
      after.incarnation.timers.time_wait.val = min (row.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
      after.incarnation.timers.wake = after.incarnation.timers.time_wait ∧
      LoopbackReverseFinRowFrame row after := by
  have hLimit := seq.LIMIT_val
  obtain ⟨lifted, liftRun, liftValue⟩ :=
    TcpLayerAcceptable.ok_of_spec (TcpLayerAcceptable.lift_seq_spec row.incarnation.recv.next segment.seq
      (by omega))
  have exactLift : lifted = row.incarnation.recv.next := by
    apply UScalar.eq_of_val_eq
    rw [liftValue, TcpLayerTopDataGeneralPredicted.lifted_self _ _ space wireSequence]
  rw [exactLift] at liftRun
  have sumBound : row.incarnation.recv.next.val + (1#u64).val ≤ U64.max := by
    rw [U64.max_eq]
    change row.incarnation.recv.next.val + 1 ≤ 18446744073709551615
    omega
  obtain ⟨next, nextRun, nextValue⟩ := Library.ok_of_spec (U64.add_spec (x := row.incarnation.recv.next) (y := 1#u64) sumBound)
  obtain ⟨refreshed, refresh, refreshShape, cold⟩ := reverse_fin_refresh row next
  let entered : LoopbackTcpRow := { refreshed with incarnation.ack_owed := true, changed := true }
  obtain ⟨timers, enter, retrans, ackTimer, persist, idle, deadline, wake⟩ :=
    TcpLayerTimeWait.enter_time_wait_spec bRef bMut eRef eMut entered refreshed.now
  let after : LoopbackTcpRow := { entered with
    incarnation.state := .TimeWait
    changed := true
    incarnation.timers := timers
    incarnation.keep_alive_at := seq.FAR
    incarnation.user_timeout_at := seq.FAR
    incarnation.tw_at_far := decide (refreshed.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) }
  have finRun : arrive.Conn.arrive_fin bRef bMut eRef eMut row = ok after := by
    rw [TcpEffect.arrive_fin_eq, fresh]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [nextRun, Std.bind_ok, TcpEffect.runs_clear_eq, Std.bind_ok, refresh, Std.bind_ok]
    have wait : refreshed.incarnation.state = .FinWait2 := by rw [refreshShape]; exact waiting
    rw [wait]
    exact enter
  have syn : arrive.has segment.flags arrive.SYN = ok false := by
    rw [TcpLayerHas.has_eq, flags, arrive.SYN_eq, arrive.ACK_eq, arrive.FIN_eq]
    rfl
  have urg : arrive.has segment.flags arrive.URG = ok false := by
    rw [TcpLayerHas.has_eq, flags, arrive.URG_eq, arrive.ACK_eq, arrive.FIN_eq]
    rfl
  have fin : arrive.has segment.flags arrive.FIN = ok true := by
    rw [TcpLayerHas.has_eq, flags, arrive.ACK_eq, arrive.FIN_eq]
    rfl
  have samePosition : row.incarnation.recv.next + core.convert.num.FromU64Bool.from false =
      ok row.incarnation.recv.next := by
    change (row.incarnation.recv.next + 0#u64 : Result U64) = ok row.incarnation.recv.next
    obtain ⟨v, run, val⟩ := Library.ok_of_spec
      (U64.add_spec (x := row.incarnation.recv.next) (y := 0#u64) (by
        rw [U64.max_eq]
        change row.incarnation.recv.next.val + 0 ≤ 18446744073709551615
        omega))
    rwa [show v = row.incarnation.recv.next from UScalar.eq_of_val_eq (by rw [val]; rfl)] at run
  have advance : after.incarnation.recv.next.val = row.incarnation.recv.next.val + 1 := by
    dsimp only [after, entered]
    rw [refreshShape]
    exact nextValue
  have receive : arrive.Conn.arrive_text bRef bMut eRef eMut row segment bytes = ok after :=
    (TcpEffect.arrive_text_effect bRef bMut eRef eMut row segment bytes after).2
      (.run liftRun syn samePosition (.kept urg (Or.inl rfl)) (.atNext (by rw [waiting]; rfl) empty rfl)
        (.arrived fin rfl (Or.inr inside) finRun) (.below (by change after.incarnation.recv.next.val < _; omega)))
  have frame : LoopbackReverseFinRowFrame row after := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals dsimp only [after, entered]
    all_goals first | exact cold | (rw [refreshShape])
  refine ⟨after, receive, rfl, advance, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    retrans, ackTimer, persist, idle, ?_, wake, frame⟩
  all_goals dsimp only [after, entered]
  all_goals first | (rw [refreshShape]) | (rw [refreshShape] at deadline; exact deadline)

theorem loopback_native_receive_reverse_fin_at_next
    (row : LoopbackTcpRow) (segment : arrive.Seg) (bytes : Slice U8)
    (waiting : row.incarnation.state = .FinWait2)
    (fresh : row.incarnation.recv.fin = false)
    (inside : row.incarnation.recv.next < row.incarnation.recv.edge)
    (space : 2 ^ 32 ≤ row.incarnation.recv.next.val)
    (nextBound : row.incarnation.recv.next.val + 1 < seq.LIMIT.val)
    (wireSequence : seq.wire row.incarnation.recv.next = ok segment.seq)
    (flags : segment.flags = arrive.ACK ||| arrive.FIN)
    (empty : segment.text = 0#usize) :
    ∃ after,
      arrive.Conn.arrive_text bRef bMut eRef eMut row segment bytes = ok after ∧
      after.incarnation.state = .TimeWait ∧
      after.incarnation.recv.next.val = row.incarnation.recv.next.val + 1 ∧
      after.incarnation.recv.fin = true ∧ after.incarnation.ack_owed = true ∧
      after.incarnation.recv.edge = row.incarnation.recv.edge ∧
      after.recv_buffer = row.recv_buffer ∧ after.send_buffer = row.send_buffer ∧
      after.incarnation.send = row.incarnation.send ∧
      after.incarnation.agreed = row.incarnation.agreed ∧
      after.generation = row.generation ∧ after.orphaned = row.orphaned ∧
      after.reports = row.reports ∧ after.reset = row.reset ∧
      after.incarnation.timers.retransmit = seq.FAR ∧ after.incarnation.timers.ack = seq.FAR ∧
      after.incarnation.timers.persist = seq.FAR ∧ after.incarnation.timers.idle = seq.FAR ∧
      after.incarnation.timers.time_wait.val = min (row.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
      after.incarnation.timers.wake = after.incarnation.timers.time_wait := by
  obtain ⟨after, run, state, next, fin, ack, edge, recv, send, sending, agreed, generation, ownership,
    reports, reset, retrans, ackTimer, persist, idle, deadline, wake, _⟩ :=
    loopback_native_receive_reverse_fin_at_next_with_frame row segment bytes waiting fresh inside space nextBound
      wireSequence flags empty
  exact ⟨after, run, state, next, fin, ack, edge, recv, send, sending, agreed, generation, ownership,
    reports, reset, retrans, ackTimer, persist, idle, deadline, wake⟩

#print axioms loopback_native_receive_reverse_fin_at_next_with_frame
#print axioms loopback_native_receive_reverse_fin_at_next

end StackGlue.Poll
