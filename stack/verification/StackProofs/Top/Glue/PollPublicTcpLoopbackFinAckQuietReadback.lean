import StackProofs.Top.Glue.PollPublicTcpLoopbackFinAckPredictedSteps
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinAckQuiet
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoClientAckResend
import TcpLayer.Lemmas.Arrive.AdvanceUnaHotFields

/-! Native FIN ACK timing, control and window readbacks at FinWait2. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpEffect TcpLayerTopInv

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

/-- Retained native control fields before acknowledging the single sent FIN. -/
structure LoopbackFinQuietAckInput (row : LoopbackTcpRow) : Prop where
  window : row.incarnation.send.window = 8186#u64
  warm : row.incarnation.cold_mask &&& planNewColdMask = 0#u8
  hotRx : row.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED) = 0#u8
  nonFast : row.incarnation.congestion.recovery ≠ .Fast
  owned : row.orphaned = false
  noReports : row.reports.pending = false
  reset : row.reset = .None
  resend : row.incarnation.resend = .No
  keepAlive : row.incarnation.keep_alive_owed = .No
  retry : row.flight.retry_end = 0#u64
  noHold : row.incarnation.ecn.timer_hold = false
  ackOwed : row.incarnation.ack_owed = false
  ackTimer : row.incarnation.timers.ack = seq.FAR
  persist : row.incarnation.timers.persist = seq.FAR
  timeWait : row.incarnation.timers.time_wait = seq.FAR
  idleTimer : row.incarnation.timers.idle = seq.FAR
  wake : 0#u64 < row.incarnation.timers.wake
  idle : row.incarnation.idle = .Off

/-- Exact successor readbacks from the native FinWait1 acknowledgment,
before the scheduler clears the newly set owed bit. -/
structure LoopbackFinWaitTwoAckReadback (before after : LoopbackTcpRow) : Prop where
  quiet : LoopbackFinWaitTwoQuietFields after
  sendUna : after.incarnation.send.una = before.incarnation.send.max
  sendNext : after.incarnation.send.next = before.incarnation.send.max
  sendMax : after.incarnation.send.max = before.incarnation.send.max
  sendWindow : after.incarnation.send.window = 8185#u64
  wl2 : after.incarnation.send.wl2 = before.incarnation.send.wl2 ∨
    after.incarnation.send.wl2 = before.incarnation.send.max
  fin : after.incarnation.send.fin = before.incarnation.send.fin
  recv : after.incarnation.recv = before.incarnation.recv
  recvRing : after.recv_buffer = before.recv_buffer
  agreed : after.incarnation.agreed = before.incarnation.agreed
  ends : after.incarnation.ends = before.incarnation.ends
  txSum : after.incarnation.tx_base_sum = before.incarnation.tx_base_sum
  txMax : after.incarnation.tx_max_len = before.incarnation.tx_max_len
  coldTxFalse : coldTx after = false
  now : after.now = before.now
  idle : after.incarnation.idle = .Off
  lastKeepAlive : after.incarnation.last_keep_alive = before.incarnation.last_keep_alive
  reports : after.reports = before.reports
  noReports : after.reports.pending = false
  owned : after.orphaned = false
  generation : after.generation = before.generation
  ackTimer : after.incarnation.timers.ack = seq.FAR
  persist : after.incarnation.timers.persist = seq.FAR
  timeWait : after.incarnation.timers.time_wait = seq.FAR
  idleTimer : after.incarnation.timers.idle = seq.FAR

private theorem take_fin_ack_window (row : LoopbackTcpRow) (position una ack : U64)
    (window : row.incarnation.send.window = 8186#u64) (step : ack.val = una.val + 1) :
    ∃ wl1 wl2 : U64,
      arrive.Conn.take_window bRef bMut eRef eMut row position una ack 8185#u64 =
        ok { row with incarnation.send := { row.incarnation.send with window := 8185#u64, wl1 := wl1, wl2 := wl2 } } ∧
      (wl2 = row.incarnation.send.wl2 ∨ wl2 = ack) := by
  have diff : ack - una = ok 1#u64 := by
    obtain ⟨n, run, value⟩ := Library.ok_of_spec (U64.sub_spec (x := ack) (y := una) (by omega))
    have exactValue : n = 1#u64 := UScalar.eq_of_val_eq (by
      change n.val = 1
      rw [value.1, step]
      omega)
    rwa [exactValue] at run
  have shrink : seq.sub0 row.incarnation.send.window 1#u64 = ok 8185#u64 := by
    rw [TcpEffect.sub0_eq, window]
    rfl
  by_cases newer : updateWindowNewer row position ack = true
  · refine ⟨position, ack, ?_, Or.inr rfl⟩
    have update := update_window_scaled_eq bRef bMut eRef eMut row position ack 8185#u64
    unfold updateWindowScaled at update
    simp only [newer, ↓reduceIte] at update
    have noWiden : ¬ (8185#u64 : U64) > row.incarnation.send.window := by rw [window]; decide
    simp only [noWiden, ↓reduceIte] at update
    exact (take_window_effect bRef bMut eRef eMut _ _ _ _ _ _).2 (.matched update rfl rfl)
  · refine ⟨row.incarnation.send.wl1, row.incarnation.send.wl2, ?_, Or.inl rfl⟩
    have update := update_window_scaled_eq bRef bMut eRef eMut row position ack 8185#u64
    unfold updateWindowScaled at update
    simp only [newer, Bool.false_eq_true, ↓reduceIte] at update
    have stale : row.incarnation.send.wl1 ≠ position ∨ row.incarnation.send.wl2 ≠ ack := by
      by_contra both
      simp only [not_or, not_not, ne_eq] at both
      apply newer
      rw [updateWindowNewer_iff, both.1, both.2]
      left
      exact ⟨rfl, by omega⟩
    exact (take_window_effect bRef bMut eRef eMut _ _ _ _ _ _).2
      (.shrunk_nonzero update stale diff shrink (by decide))

private theorem fin_advance_retains_warm {row after : LoopbackTcpRow} {ack : U64}
    {stamps : Option (U32 × U32)}
    (run : arrive.Conn.advance_una_inner bRef bMut eRef eMut row ack stamps false = ok after)
    (warm : row.incarnation.cold_mask &&& planNewColdMask = 0#u8)
    (hotRx : row.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED) = 0#u8)
    (nonFast : row.incarnation.congestion.recovery ≠ .Fast)
    (past : row.incarnation.send.iss.val + 1 < ack.val) :
    after.incarnation.cold_mask &&& planNewColdMask = 0#u8 := by
  have base := congrArg UScalar.val warm
  rw [UScalar.val_and, planNewColdMask_eq] at base
  change row.incarnation.cold_mask.val &&& 25 = 0 at base
  have projection (bits : Nat) (inside : (25 : Nat) &&& bits = bits) :
      row.incarnation.cold_mask.val &&& bits = 0 := by
    have subset : row.incarnation.cold_mask.val &&& 25 &&& bits = row.incarnation.cold_mask.val &&& bits := by
      rw [Nat.and_assoc, inside]
    rw [← subset, base, Nat.zero_and]
  have other := (advance_una_inner_hot_fields bRef bMut eRef eMut run hotRx nonFast).1 17
    (by rw [conn.COLD_IW_val]; decide)
  have initial := advance_una_inner_hot_iw_stays_clear bRef bMut eRef eMut run hotRx nonFast past
    (projection conn.COLD_IW.val (by rw [conn.COLD_IW_val]; decide))
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_and, planNewColdMask_eq]
  change after.incarnation.cold_mask.val &&& (17 ||| 8) = 0
  rw [Nat.and_or_distrib_left, other, projection 17 (by decide), ← conn.COLD_IW_val, initial]
  rfl

private structure ClientFinAdvanceReadback (before out : LoopbackTcpRow) : Prop where
  state : out.incarnation.state = before.incarnation.state
  sendUna : out.incarnation.send.una = before.incarnation.send.max
  sendNext : out.incarnation.send.next = before.incarnation.send.max
  sendMax : out.incarnation.send.max = before.incarnation.send.max
  sendWindow : out.incarnation.send.window = 8186#u64
  wl2 : out.incarnation.send.wl2 = before.incarnation.send.wl2
  fin : out.incarnation.send.fin = before.incarnation.send.fin
  iss : out.incarnation.send.iss = before.incarnation.send.iss
  recv : out.incarnation.recv = before.incarnation.recv
  recvRing : out.recv_buffer = before.recv_buffer
  agreed : out.incarnation.agreed = before.incarnation.agreed
  ends : out.incarnation.ends = before.incarnation.ends
  txSum : out.incarnation.tx_base_sum = before.incarnation.tx_base_sum
  txMax : out.incarnation.tx_max_len = before.incarnation.tx_max_len
  coldTxFalse : coldTx out = false
  now : out.now = before.now
  idle : out.incarnation.idle = .Off
  lastKeepAlive : out.incarnation.last_keep_alive = before.incarnation.last_keep_alive
  reports : out.reports = before.reports
  reset : out.reset = .None
  owned : out.orphaned = false
  generation : out.generation = before.generation
  wake : 0#u64 < out.incarnation.timers.wake
  ackOwed : out.incarnation.ack_owed = false
  ackTimer : out.incarnation.timers.ack = seq.FAR
  persist : out.incarnation.timers.persist = seq.FAR
  timeWait : out.incarnation.timers.time_wait = seq.FAR
  idleTimer : out.incarnation.timers.idle = seq.FAR
  keepAlive : out.incarnation.keep_alive_owed = .No
  resend : out.incarnation.resend = .No
  warm : out.incarnation.cold_mask &&& planNewColdMask = 0#u8
  retry : out.flight.retry_end = 0#u64

private theorem client_fin_advance_readback (row out : LoopbackTcpRow) (seg : arrive.Seg)
    (ready : LoopbackFinAdvancingAckReady row) (before : LoopbackFinQuietAckInput row)
    (advance : arrive.Conn.advance_una bRef bMut eRef eMut (loopbackPredictedFinAckInput row seg 8185#u64)
      row.incarnation.send.max seg.stamps = ok out) :
    ClientFinAdvanceReadback row out := by
  let input : LoopbackTcpRow := { loopbackPredictedFinAckInput row seg 8185#u64 with recovery_exit := none }
  let ack := row.incarnation.send.max
  have step := ready.unitFlight
  have past := ready.pastIss
  have advanced : row.incarnation.send.una.val < ack.val := by change _ < row.incarnation.send.max.val; omega
  have maxBound := ready.maxBound
  have issBound : row.incarnation.send.iss.val < seq.LIMIT.val := by omega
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
  obtain ⟨actual, _, facts, _, _, _, _, _, _, _, _, disarm, _, _, owner⟩ :=
    TcpLayerTopCloseArriveUnaSpec.AdvanceUnaInnerInternal.advance_una_inner_total_with_timer
      bRef bMut eRef eMut (bufLaw vecTcpStorageLaws) (runsLaw vecTcpStorageLaws) input ack seg.stamps false
      ready.coldMask ready.sendRing ready.flight.bounds ready.sacked ready.issSpace issBound
      (Nat.le_of_lt past) advanced (Nat.le_refl _) maxBound ready.congestion ready.rttConfig ready.rttBound textBound
  have inner : arrive.Conn.advance_una_inner bRef bMut eRef eMut input ack seg.stamps false = ok out :=
    (advance_una_eq bRef bMut eRef eMut (loopbackPredictedFinAckInput row seg 8185#u64) ack seg.stamps).symm.trans advance
  have exactRow := Result.ok_injective (facts.1.symm.trans inner)
  subst actual
  rcases facts with ⟨_, state, flightPost, ackOwed, _, _, idle, keepAlive, _, _, cold, _, _, now, _, _, _,
    ends, txSum, txMax, agreed, ackTimer, timeWait, persist, idleTimer, wake, iss, una, next, max, window, _, wl2,
    _, fin, _, _, _, _, recv, _, _, _, _, _, _, _, _, reset, _, _, _, _, _, _, _, gen, _, _, _, _, _, _, _, reports, _⟩
  have ackClock := ackTimer.trans before.ackTimer
  have twClock := timeWait.trans before.timeWait
  have persistClock := persist.trans before.persist
  have idleClock := idleTimer.trans before.idleTimer
  have positive : 0#u64 < out.incarnation.timers.wake := by
    rcases wake with byMinimum | same
    · have retransmit := disarm rfl before.noHold
      rw [retransmit, ackClock, twClock, persistClock, idleClock,
        Nat.min_self, Nat.min_self, Nat.min_self, Nat.min_self] at byMinimum
      change 0 < out.incarnation.timers.wake.val
      rw [byMinimum, seq.FAR_val]
      decide
    · rw [same]
      exact before.wake
  have retry : out.flight.retry_end = 0#u64 := by
    obtain ⟨_, pending, _, _, acknowledged, _⟩ := flightPost.updates
    have sameFlight : flight.Flight.acknowledge eRef eMut input.flight ack = ok (false, input.flight) := by
      unfold flight.Flight.acknowledge flight.Flight.has_retry
      have zero : input.flight.retry_end = 0#u64 := before.retry
      simp only [zero, bne_self_eq_false, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
    rw [sameFlight] at acknowledged
    have same := (Prod.mk.inj (Result.ok_injective acknowledged)).2
    rw [← same]
    exact before.retry
  have rings := TcpLayerArrive.una_step_receive_storage bRef bMut eRef eMut input seg ack true
    (fun _ => false) false false out inner
  have last := TcpLayerTopDataGeneralPredictedRxw.advance_una_keeps_keep_alive bRef bMut eRef eMut _ _ _ _ advance
  have warm := fin_advance_retains_warm inner before.warm before.hotRx before.nonFast
    (by change row.incarnation.send.iss.val + 1 < row.incarnation.send.max.val; omega)
  have resend := TcpEffect.advance_una_inner_hot_resend bRef bMut eRef eMut inner before.hotRx before.nonFast
  have sendNext : out.incarnation.send.next = ack := by
    change out.incarnation.send.next = (if row.incarnation.send.next < ack then ack else row.incarnation.send.next) at next
    rw [next, ready.sendNext]
    split <;> rfl
  have coldTxFalse : coldTx out = false := by
    apply Bool.eq_false_of_not_eq_true
    intro tx
    have projected := congrArg UScalar.val warm
    rw [UScalar.val_and] at projected
    apply cold.1 tx
    have keep : out.incarnation.cold_mask.val &&& planNewColdMask.val &&& conn.COLD_TX.val =
        out.incarnation.cold_mask.val &&& conn.COLD_TX.val := by
      rw [Nat.and_assoc, show planNewColdMask.val &&& conn.COLD_TX.val = conn.COLD_TX.val by rw [planNewColdMask_eq, conn.COLD_TX_val]; decide]
    rw [← keep, projected, show (0#u8 : U8).val = 0 by rfl, Nat.zero_and]
  exact ⟨state, una, sendNext, max, window.trans before.window, wl2, fin, iss, recv, rings.1, agreed, ends, txSum, txMax, coldTxFalse,
    now, idle.trans before.idle, last, reports, reset.trans before.reset, owner.trans before.owned, gen,
    positive, ackOwed.trans before.ackOwed, ackClock, persistClock, twClock, idleClock,
    keepAlive.trans before.keepAlive, resend.trans before.resend, warm, retry⟩

/-- The checked native advancing/window/after-ACK calls recover the quiet
FinWait2 input, exact 8185 send window and inactive reports of the actual row. -/
theorem loopback_native_first_fin_ack_quiet (row : LoopbackTcpRow) (seg : arrive.Seg)
    (state : row.incarnation.state = .FinWait1) (ready : LoopbackFinAdvancingAckReady row)
    (before : LoopbackFinQuietAckInput row) (empty : row.send_buffer.len = 0#usize)
    (sequence : seq.lift_seq row.incarnation.recv.next seg.seq = ok row.incarnation.recv.next)
    (offeredValue : (8185#u64 : U64).val = seg.window.val * 2 ^ row.incarnation.agreed.send_shift.val) :
    ∃ z y after,
      arrive.Conn.advance_una bRef bMut eRef eMut (loopbackPredictedFinAckInput row seg 8185#u64)
        row.incarnation.send.max seg.stamps = ok z ∧
      arrive.Conn.take_window bRef bMut eRef eMut z z.incarnation.recv.next
        row.incarnation.send.una row.incarnation.send.max 8185#u64 = ok y ∧
      arrive.Conn.after_ack bRef bMut eRef eMut y = ok (.Go, after) ∧
      LoopbackFinWaitTwoAckReadback row after := by
  obtain ⟨z, y, result, after, advance, window, move, finWait, _⟩ :=
    loopback_native_predicted_fin_ack_steps_with_row_frame row seg ready empty sequence 8185#u64 offeredValue
  obtain ⟨go, afterState, afterUna, afterNext, afterFin, afterEmpty, _⟩ := finWait state
  subst result
  have actual := client_fin_advance_readback row z seg ready before advance
  obtain ⟨line1, line2, setWindow, line⟩ := take_fin_ack_window z z.incarnation.recv.next
    row.incarnation.send.una row.incarnation.send.max actual.sendWindow ready.unitFlight
  let adjusted : LoopbackTcpRow := { z with
    incarnation.send := { z.incarnation.send with window := 8185#u64, wl1 := line1, wl2 := line2 } }
  have same : y = adjusted := Result.ok_injective (window.symm.trans setWindow)
  subst y
  have acknowledged : (match adjusted.incarnation.send.fin with
      | .Sent position => adjusted.incarnation.send.una.val > position.val
      | _ => false = true) := by
    have fin : adjusted.incarnation.send.fin = row.incarnation.send.fin := actual.fin
    have una : adjusted.incarnation.send.una = row.incarnation.send.max := actual.sendUna
    rw [fin, ready.fin, una, ready.unitFlight]
    omega
  have wait : adjusted.incarnation.state = .FinWait1 := actual.state.trans state
  obtain ⟨step, moved, native, _, outcome⟩ :=
    TcpLayerTopCloseArriveSpec.after_ack_spec bRef bMut eRef eMut adjusted
  obtain ⟨_, off, _⟩ := (outcome acknowledged).1 wait
  have exactAfter := (Prod.mk.inj (Result.ok_injective (move.symm.trans native))).2
  subst moved
  have raw := off actual.idle
  have shape : after = { afterAckFinWait2 adjusted with changed := true } := by
    rw [raw]
    unfold armedFinWait2
    have owned : (afterAckFinWait2 adjusted).orphaned = false := actual.owned
    rw [owned]
    rfl
  refine ⟨z, adjusted, after, advance, window, move, ?_⟩
  have sentPos : row.incarnation.send.una < after.incarnation.send.next := by
    change row.incarnation.send.una.val < after.incarnation.send.next.val
    rw [afterNext, ready.unitFlight]
    omega
  have past : after.incarnation.send.next ≠ after.incarnation.send.iss := by
    intro same
    have old := ready.pastIss
    have issuer : after.incarnation.send.iss = row.incarnation.send.iss := by rw [shape]; exact actual.iss
    rw [issuer, afterNext] at same
    have values := congrArg UScalar.val same
    rw [ready.unitFlight] at values
    omega
  have coldKept : coldTx after = coldTx z := by
    rw [shape]
    unfold coldTx conn.Conn.tos conn.Conn.hop_limit conn.Conn.ecn conn.Conn.agreed conn.Conn.send_cold
      conn.Conn.congestion conn.Conn.state conn.Conn.send
    dsimp only [afterAckFinWait2, adjusted]
    rw [wait, actual.sendWindow]
    rfl
  exact {
    quiet := {
      state := afterState
      sent := ⟨row.incarnation.send.una, afterFin.trans ready.fin, sentPos⟩
      empty := afterEmpty
      drained := afterNext.trans afterUna.symm
      past
      ack := by rw [shape]; exact actual.ackOwed
      resend := by rw [shape]; exact actual.resend
      keepAlive := by rw [shape]; exact actual.keepAlive
      noPathRetry := by rw [shape]; exact actual.retry
      warm := by rw [shape]; exact actual.warm
      reset := by rw [shape]; exact actual.reset
      wake := by rw [shape]; exact actual.wake }
    sendUna := afterUna
    sendNext := afterNext
    sendMax := by rw [shape]; exact actual.sendMax
    sendWindow := by rw [shape]
    wl2 := by rw [shape]; exact line.imp (fun h => h.trans actual.wl2) id
    fin := afterFin
    recv := by rw [shape]; exact actual.recv
    recvRing := by rw [shape]; exact actual.recvRing
    agreed := by rw [shape]; exact actual.agreed
    ends := by rw [shape]; exact actual.ends
    txSum := by rw [shape]; exact actual.txSum
    txMax := by rw [shape]; exact actual.txMax
    coldTxFalse := coldKept.trans actual.coldTxFalse
    now := by rw [shape]; exact actual.now
    idle := by rw [shape]; exact actual.idle
    lastKeepAlive := by rw [shape]; exact actual.lastKeepAlive
    reports := by rw [shape]; exact actual.reports
    noReports := by rw [shape, actual.reports]; exact before.noReports
    owned := by rw [shape]; exact actual.owned
    generation := by rw [shape]; exact actual.generation
    ackTimer := by rw [shape]; exact actual.ackTimer
    persist := by rw [shape]; exact actual.persist
    timeWait := by rw [shape]; exact actual.timeWait
    idleTimer := by rw [shape]; exact actual.idleTimer }

#print axioms loopback_native_first_fin_ack_quiet

end StackGlue.Poll
