import StackProofs.Top.Glue.PollPublicTcpLoopbackFinAdvancingAck
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaInnerTimerFrame
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Core.Steps
import TcpLayer.Lemmas.Data.Take.Predicted.Row.AckStateTail

/-! # The native advancing stages used by predicted acknowledgment of a FIN -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpEffect TcpLayerTopInv TcpLayerTopCloseArriveAckSyncSpec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

/-- Exactly the input of advance_una in the native predicted state ACK. -/
def loopbackPredictedFinAckInput (row : LoopbackTcpRow) (seg : arrive.Seg) (offered : U64) : LoopbackTcpRow :=
  { row with
    incarnation.has_rx_ack_window := true
    incarnation.last_rx_ack_window := seg.window
    incarnation.send.max_window := if offered > row.incarnation.send.max_window then offered
      else row.incarnation.send.max_window }

/-- Flight acknowledgment and exact sequence readback before window/timer
settlement in the real native predicted FIN ACK path. -/
private theorem predicted_fin_advance_with_row_frame
    (row : LoopbackTcpRow) (seg : arrive.Seg) (offered : U64) (ready : LoopbackFinAdvancingAckReady row)
    (empty : row.send_buffer.len = 0#usize) :
    let input := loopbackPredictedFinAckInput row seg offered
    let ack := row.incarnation.send.max
    ∃ z, arrive.Conn.advance_una bRef bMut eRef eMut input ack seg.stamps = ok z ∧
      z.incarnation.state = row.incarnation.state ∧
      z.incarnation.send.una = ack ∧ z.incarnation.send.next = ack ∧ z.incarnation.send.max = ack ∧
      z.incarnation.send.window = row.incarnation.send.window ∧
      z.incarnation.send.wl1 = row.incarnation.send.wl1 ∧ z.incarnation.send.wl2 = row.incarnation.send.wl2 ∧
      z.incarnation.send.fin = row.incarnation.send.fin ∧ z.incarnation.recv = row.incarnation.recv ∧
      z.incarnation.agreed = row.incarnation.agreed ∧ z.send_buffer.len = 0#usize ∧
      z.incarnation.has_rx_ack_window = true ∧ z.incarnation.last_rx_ack_window = seg.window ∧
      z.incarnation.idle = row.incarnation.idle ∧ z.now = row.now ∧
      TcpLayerArrive.AdvanceUnaFlightPost bRef bMut eRef eMut { input with recovery_exit := none } z ack ∧
      z.reports = row.reports ∧ z.reset = row.reset ∧ z.generation = row.generation ∧
      RingWf (bufLaw vecTcpStorageLaws) z.send_buffer ∧ z.recv_buffer = row.recv_buffer ∧ z.orphaned = row.orphaned := by
  let raw := loopbackPredictedFinAckInput row seg offered
  let input : LoopbackTcpRow := { raw with recovery_exit := none }
  let ack := row.incarnation.send.max
  have advanced : row.incarnation.send.una.val < ack.val := by
    change row.incarnation.send.una.val < row.incarnation.send.max.val
    rw [ready.unitFlight]
    omega
  have issBound : row.incarnation.send.iss.val < seq.LIMIT.val :=
    Nat.lt_of_lt_of_le (Nat.lt_trans ready.pastIss advanced) ready.maxBound
  have textBound :
      min ack.val (match input.incarnation.send.fin with
        | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
        max input.incarnation.send.una.val (input.incarnation.send.iss.val + 1) <
      2 ^ UScalarTy.Usize.numBits := by
    change min ack.val (match row.incarnation.send.fin with
        | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
      max row.incarnation.send.una.val (row.incarnation.send.iss.val + 1) < _
    rw [ready.fin, Nat.min_eq_right (Nat.le_of_lt advanced), Nat.sub_eq_zero_of_le (Nat.le_max_left ..)]
    exact Nat.two_pow_pos _
  obtain ⟨z, _, facts, _, _, _, _, _, _, _, _, _, _, _, owner⟩ :=
    TcpLayerTopCloseArriveUnaSpec.AdvanceUnaInnerInternal.advance_una_inner_total_with_timer bRef bMut eRef eMut
      (bufLaw vecTcpStorageLaws) (runsLaw vecTcpStorageLaws) input ack seg.stamps false
      ready.coldMask ready.sendRing ready.flight.bounds ready.sacked ready.issSpace issBound
      (Nat.le_of_lt ready.pastIss) advanced (Nat.le_refl _) ready.maxBound ready.congestion
      ready.rttConfig ready.rttBound textBound
  obtain ⟨run, state, flight, _, _, _, idle, _, _, _, _, hasWindow, window, clock, _,
    _, _, _, _, _, agreed, _, _, _, _, _, _, una, next, max, sendWindow, wl1, wl2, _,
    fin, ring, _, len, _, recv, _, _, _, _, _, _, _, _, reset, _,
    _, _, _, _, _, _, generation, _, _, _, _, _, _, _, reports, _⟩ := facts
  have received := (TcpLayerArrive.una_step_receive_storage bRef bMut eRef eMut input seg ack true
    (fun _ => false) false false z run).1
  have sendNext : z.incarnation.send.next = ack := by
    change z.incarnation.send.next = (if row.incarnation.send.next < ack then ack else row.incarnation.send.next) at next
    rw [next, ready.sendNext]
    split <;> rfl
  have emptyAfter : z.send_buffer.len = 0#usize := by
    apply UScalar.eq_of_val_eq
    change z.send_buffer.len.val = row.send_buffer.len.val - _ at len
    rw [len, empty]
    change 0 - _ = 0
    exact Nat.zero_sub _
  have call : arrive.Conn.advance_una bRef bMut eRef eMut raw ack seg.stamps = ok z := by
    rw [TcpEffect.advance_una_eq]
    exact run
  exact ⟨z, call, state, una, sendNext, max, sendWindow, wl1, wl2, fin, recv, agreed, emptyAfter,
    hasWindow, window, idle, clock, flight, reports, reset, generation, ring, received, owner⟩

theorem loopback_native_predicted_fin_advance
    (row : LoopbackTcpRow) (seg : arrive.Seg) (offered : U64) (ready : LoopbackFinAdvancingAckReady row)
    (empty : row.send_buffer.len = 0#usize) :
    let input := loopbackPredictedFinAckInput row seg offered
    let ack := row.incarnation.send.max
    ∃ z, arrive.Conn.advance_una bRef bMut eRef eMut input ack seg.stamps = ok z ∧
      z.incarnation.state = row.incarnation.state ∧
      z.incarnation.send.una = ack ∧ z.incarnation.send.next = ack ∧ z.incarnation.send.max = ack ∧
      z.incarnation.send.window = row.incarnation.send.window ∧
      z.incarnation.send.wl1 = row.incarnation.send.wl1 ∧ z.incarnation.send.wl2 = row.incarnation.send.wl2 ∧
      z.incarnation.send.fin = row.incarnation.send.fin ∧ z.incarnation.recv = row.incarnation.recv ∧
      z.incarnation.agreed = row.incarnation.agreed ∧ z.send_buffer.len = 0#usize ∧
      z.incarnation.has_rx_ack_window = true ∧ z.incarnation.last_rx_ack_window = seg.window ∧
      z.incarnation.idle = row.incarnation.idle ∧ z.now = row.now ∧
      TcpLayerArrive.AdvanceUnaFlightPost bRef bMut eRef eMut { input with recovery_exit := none } z ack := by
  obtain ⟨z, call, state, una, next, max, window, wl1, wl2, fin, recv, agreed, emptyAfter,
    hasWindow, advertised, idle, clock, flight, _⟩ :=
    predicted_fin_advance_with_row_frame row seg offered ready empty
  exact ⟨z, call, state, una, next, max, window, wl1, wl2, fin, recv, agreed, emptyAfter,
    hasWindow, advertised, idle, clock, flight⟩

/-- Exact row data retained by the native final ACK before draining. -/
structure LoopbackLastAckRowReadback (before after : LoopbackTcpRow) : Prop where
  reports : after.reports = { before.reports with close := .Normal, pending := true }
  reset : after.reset = before.reset
  generation : after.generation = before.generation
  timers : after.incarnation.timers = conn.Timers.NONE
  owes : after.owes = TcpLayerTopCloseSpec.resetOwes before.reset
  now : after.now = before.now
  recvFin : after.incarnation.recv.fin = before.incarnation.recv.fin
  recvRing : after.recv_buffer = before.recv_buffer
  ownership : after.orphaned = before.orphaned
  sendEmpty : after.send_buffer.len = 0#usize
  sendRing : RingWf (bufLaw vecTcpStorageLaws) after.send_buffer

private theorem predicted_fin_window
    (row z : LoopbackTcpRow) (seg : arrive.Seg) (offered : U64)
    (recv : z.incarnation.recv = row.incarnation.recv)
    (max : z.incarnation.send.max = row.incarnation.send.max)
    (window : z.incarnation.send.window = row.incarnation.send.window)
    (wl1 : z.incarnation.send.wl1 = row.incarnation.send.wl1)
    (wl2 : z.incarnation.send.wl2 = row.incarnation.send.wl2)
    (hasWindow : z.incarnation.has_rx_ack_window = true)
    (advertised : z.incarnation.last_rx_ack_window = seg.window)
    (lo : row.incarnation.send.una ≤ row.incarnation.send.max)
    (bound : row.incarnation.recv.next.val < seq.LIMIT.val)
    (offeredValue : offered.val = seg.window.val * 2 ^ row.incarnation.agreed.send_shift.val)
    (sequence : seq.lift_seq row.incarnation.recv.next seg.seq = ok row.incarnation.recv.next) :
    ∃ w, arrive.Conn.take_window bRef bMut eRef eMut z z.incarnation.recv.next
        row.incarnation.send.una row.incarnation.send.max offered = ok w ∧
      w.incarnation.send = { z.incarnation.send with
        window := w.incarnation.send.window
        wl1 := w.incarnation.send.wl1
        wl2 := w.incarnation.send.wl2 } ∧
      w.incarnation.state = z.incarnation.state ∧ w.incarnation.idle = z.incarnation.idle ∧
      w.send_buffer = z.send_buffer ∧ w.incarnation.agreed = z.incarnation.agreed ∧ w.now = z.now ∧
      w.reports = z.reports ∧ w.reset = z.reset ∧ w.generation = z.generation ∧
      w.incarnation.recv = z.incarnation.recv ∧ w.recv_buffer = z.recv_buffer ∧ w.orphaned = z.orphaned := by
  obtain ⟨win, l1, l2, mask, answered, outstanding, retrans, owes, call, _⟩ :=
    accept_ack_step4_take_window bRef bMut eRef eMut row row z seg row.incarnation.send.max offered
      (Nat.le_refl _) bound offeredValue rfl recv max window wl1 wl2
  let chosen : LoopbackTcpRow := { z with
    incarnation.has_rx_ack_window := true
    incarnation.last_rx_ack_window := seg.window
    owes
    incarnation.send.window := win
    incarnation.send.wl1 := l1
    incarnation.send.wl2 := l2
    incarnation.cold_mask := mask
    incarnation.probe_answered := answered
    incarnation.outstanding_since := outstanding
    incarnation.retrans := retrans }
  have h : ({ z with incarnation.has_rx_ack_window := true, incarnation.last_rx_ack_window := seg.window }
      : LoopbackTcpRow) = z := by rw [← hasWindow, ← advertised]
  have condition : ((row.incarnation.send.una ≤ row.incarnation.send.max) &&
      (row.incarnation.send.max ≤ z.incarnation.send.max)) = true := by rw [max]; simp [lo]
  have step : seq.lift_seq z.incarnation.recv.next seg.seq = ok z.incarnation.recv.next := by rw [recv]; exact sequence
  simp only [condition, ↓reduceIte, step, Std.bind_ok, h] at call
  exact ⟨chosen, call, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The advancing prediction's exact native calls through the FIN state
transition, with no synthetic post-ACK row. -/
theorem loopback_native_predicted_fin_ack_steps_with_row_frame
    (row : LoopbackTcpRow) (seg : arrive.Seg) (ready : LoopbackFinAdvancingAckReady row)
    (empty : row.send_buffer.len = 0#usize)
    (sequence : seq.lift_seq row.incarnation.recv.next seg.seq = ok row.incarnation.recv.next)
    (offered : U64)
    (offeredValue : offered.val = seg.window.val * 2 ^ row.incarnation.agreed.send_shift.val) :
    let ack := row.incarnation.send.max
    ∃ z y step after,
      arrive.Conn.advance_una bRef bMut eRef eMut (loopbackPredictedFinAckInput row seg offered) ack seg.stamps = ok z ∧
      arrive.Conn.take_window bRef bMut eRef eMut z z.incarnation.recv.next row.incarnation.send.una ack offered = ok y ∧
      arrive.Conn.after_ack bRef bMut eRef eMut y = ok (step, after) ∧
      (row.incarnation.state = .FinWait1 → step = .Go ∧ after.incarnation.state = .FinWait2 ∧
        after.incarnation.send.una = ack ∧ after.incarnation.send.next = ack ∧
        after.incarnation.send.fin = row.incarnation.send.fin ∧ after.send_buffer.len = 0#usize ∧
        after.incarnation.agreed = row.incarnation.agreed) ∧
      (row.incarnation.state = .LastAck → step = .Drop ∧ after.incarnation.state = .Closed ∧
        after.incarnation.send.fin = .None ∧ after.reports.pending = true ∧ after.reports.close = .Normal ∧
        after.incarnation.ack_owed = false ∧ LoopbackLastAckRowReadback row after) := by
  let ack := row.incarnation.send.max
  obtain ⟨z, advance, state, una, next, max, window, wl1, wl2, fin, recv, zAgreed, zEmpty, hasWindow, advertised,
    _, zNow, _, zReports, zReset, zGeneration, zRing, zReceived, zOwner⟩ := predicted_fin_advance_with_row_frame row seg offered ready empty
  have advanced : row.incarnation.send.una.val < ack.val := by
    change row.incarnation.send.una.val < row.incarnation.send.max.val
    rw [ready.unitFlight]
    omega
  obtain ⟨y, windowRun, send, yState, _, yRing, yAgreed, yNow, yReports, yReset, yGeneration, yRecv, yReceived, yOwner⟩ := predicted_fin_window row z seg offered
    recv max window wl1 wl2 hasWindow advertised (Nat.le_of_lt advanced) ready.recvBound offeredValue sequence
  have yUna : y.incarnation.send.una = ack := by rw [send]; exact una
  have yNext : y.incarnation.send.next = ack := by rw [send]; exact next
  have yFin : y.incarnation.send.fin = row.incarnation.send.fin := by rw [send]; exact fin
  have acked : (match y.incarnation.send.fin with
      | .Sent at' => y.incarnation.send.una.val > at'.val
      | _ => false = true) := by rw [yFin, ready.fin, yUna]; exact advanced
  obtain ⟨step, after, afterRun, _, transition⟩ :=
    TcpLayerTopCloseArriveSpec.after_ack_spec bRef bMut eRef eMut y
  refine ⟨z, y, step, after, advance, windowRun, afterRun, ?_, ?_⟩
  · intro beforeState
    have yWait : y.incarnation.state = .FinWait1 := yState.trans (state.trans beforeState)
    have moved := (transition acked).1 yWait
    obtain ⟨go, off, on⟩ := moved
    refine ⟨go, ?_⟩
    let armed := TcpEffect.armedFinWait2 (TcpEffect.afterAckFinWait2 y)
    obtain ⟨timers, marker, arm⟩ := TcpEffect.armedFinWait2_row_shape (TcpEffect.afterAckFinWait2 y)
    cases hi : y.incarnation.idle with
    | Off =>
      have shape : after = { armed with changed := true } := off hi
      rw [shape, show armed = _ from arm]
      exact ⟨rfl, yUna, yNext, yFin, (congrArg (fun r => r.len) yRing).trans zEmpty, yAgreed.trans zAgreed⟩
    | On =>
      obtain ⟨_, _, shape, _, _⟩ := on hi
      rw [shape, arm]
      exact ⟨rfl, yUna, yNext, yFin, (congrArg (fun r => r.len) yRing).trans zEmpty, yAgreed.trans zAgreed⟩
  · intro beforeState
    obtain ⟨drop, shape⟩ := (transition acked).2.2.1 (yState.trans (state.trans beforeState))
    rw [shape]
    refine ⟨drop, rfl, rfl, rfl, rfl, rfl, ?_, yReset.trans zReset,
      yGeneration.trans zGeneration, rfl, ?_, yNow.trans zNow, congrArg conn.Receiving.fin (yRecv.trans recv),
      yReceived.trans zReceived, yOwner.trans zOwner, (congrArg (fun r => r.len) yRing).trans zEmpty,
      by rw [show _ = z.send_buffer from yRing]; exact zRing⟩
    · rw [yReports, zReports]
    · rw [yReset, zReset]

theorem loopback_native_predicted_fin_ack_steps_with_report
    (row : LoopbackTcpRow) (seg : arrive.Seg) (ready : LoopbackFinAdvancingAckReady row)
    (empty : row.send_buffer.len = 0#usize)
    (sequence : seq.lift_seq row.incarnation.recv.next seg.seq = ok row.incarnation.recv.next)
    (offered : U64)
    (offeredValue : offered.val = seg.window.val * 2 ^ row.incarnation.agreed.send_shift.val) :
    let ack := row.incarnation.send.max
    ∃ z y step after,
      arrive.Conn.advance_una bRef bMut eRef eMut (loopbackPredictedFinAckInput row seg offered) ack seg.stamps = ok z ∧
      arrive.Conn.take_window bRef bMut eRef eMut z z.incarnation.recv.next row.incarnation.send.una ack offered = ok y ∧
      arrive.Conn.after_ack bRef bMut eRef eMut y = ok (step, after) ∧
      (row.incarnation.state = .FinWait1 → step = .Go ∧ after.incarnation.state = .FinWait2 ∧
        after.incarnation.send.una = ack ∧ after.incarnation.send.next = ack ∧
        after.incarnation.send.fin = row.incarnation.send.fin ∧ after.send_buffer.len = 0#usize ∧
        after.incarnation.agreed = row.incarnation.agreed) ∧
      (row.incarnation.state = .LastAck → step = .Drop ∧ after.incarnation.state = .Closed ∧
        after.incarnation.send.fin = .None ∧ after.reports.pending = true ∧ after.reports.close = .Normal ∧
        after.incarnation.ack_owed = false) := by
  obtain ⟨z, y, step, after, advance, window, run, first, last⟩ :=
    loopback_native_predicted_fin_ack_steps_with_row_frame row seg ready empty sequence offered offeredValue
  refine ⟨z, y, step, after, advance, window, run, first, ?_⟩
  intro state
  obtain ⟨drop, closed, fin, pending, normal, ack, _⟩ := last state
  exact ⟨drop, closed, fin, pending, normal, ack⟩

/-- The advancing prediction's exact native calls through the FIN state
transition, with no synthetic post-ACK row. -/
theorem loopback_native_predicted_fin_ack_steps
    (row : LoopbackTcpRow) (seg : arrive.Seg) (ready : LoopbackFinAdvancingAckReady row)
    (empty : row.send_buffer.len = 0#usize)
    (sequence : seq.lift_seq row.incarnation.recv.next seg.seq = ok row.incarnation.recv.next)
    (offered : U64)
    (offeredValue : offered.val = seg.window.val * 2 ^ row.incarnation.agreed.send_shift.val) :
    let ack := row.incarnation.send.max
    ∃ z y step after,
      arrive.Conn.advance_una bRef bMut eRef eMut (loopbackPredictedFinAckInput row seg offered) ack seg.stamps = ok z ∧
      arrive.Conn.take_window bRef bMut eRef eMut z z.incarnation.recv.next row.incarnation.send.una ack offered = ok y ∧
      arrive.Conn.after_ack bRef bMut eRef eMut y = ok (step, after) ∧
      (row.incarnation.state = .FinWait1 → step = .Go ∧ after.incarnation.state = .FinWait2 ∧
        after.incarnation.send.una = ack ∧ after.incarnation.send.next = ack ∧
        after.incarnation.send.fin = row.incarnation.send.fin ∧ after.send_buffer.len = 0#usize ∧
        after.incarnation.agreed = row.incarnation.agreed) ∧
      (row.incarnation.state = .LastAck → step = .Drop ∧ after.incarnation.state = .Closed ∧
        after.incarnation.send.fin = .None ∧ after.reports.pending = true) := by
  obtain ⟨z, y, step, after, advance, window, moved, first, last⟩ :=
    loopback_native_predicted_fin_ack_steps_with_report row seg ready empty sequence offered offeredValue
  refine ⟨z, y, step, after, advance, window, moved, first, ?_⟩
  intro state
  obtain ⟨drop, closed, noFin, pending, _⟩ := last state
  exact ⟨drop, closed, noFin, pending⟩

#print axioms loopback_native_predicted_fin_advance
#print axioms loopback_native_predicted_fin_ack_steps_with_row_frame
#print axioms loopback_native_predicted_fin_ack_steps_with_report
#print axioms loopback_native_predicted_fin_ack_steps

end StackGlue.Poll
