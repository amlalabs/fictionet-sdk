import TcpLayer.Lemmas.Flight.NoText
import StackProofs.Top.Glue.PollTcpUnsentEmpty
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinWire
import TcpLayer.Effect.Output.Sent
import TcpLayer.Effect.Output.AfterFinSent
import TcpLayer.Effect.Conn.TimersSettle
import TcpLayer.Lemmas.Flight.FinHistory
import TcpLayer.Inv.TopInv.RowDefs.PlanningFlightWf

/-! # Native FIN send commit for a drained loopback row -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp TcpEffect
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

private theorem fin_record_native (f : flight.Flight (alloc.vec.Vec assemble.Run)) :
    ∃ after, flight.Flight.record_fin eRef eMut f 20#u64 false false = ok after ∧
      after.retry_end = f.retry_end ∧
      (after.capacity ≠ 0#usize → after.fin_packet_len = 20#u64 ∧ after.retry_fin = false) := by
  have cap : ∃ ready, EnsureCapacity eRef eMut f ready := by
    by_cases marker : f.capacity = core.num.Usize.MAX
    · cases h : f.arena with
      | none =>
        exact ⟨f, .init marker ((flight_initialize_capacity_effect eRef eMut f f).2 (.no_arena h))⟩
      | some arena =>
        obtain ⟨half, div, _⟩ := UScalar.div_spec (x := arena.slice.len) (y := 2#usize) (by decide)
        exact ⟨{ f with capacity := half }, .init marker ((flight_initialize_capacity_effect eRef eMut f _).2
          (.with_arena h (rfl : eRef.as_ref arena = ok arena.slice) div))⟩
    · exact ⟨f, .ready marker⟩
  obtain ⟨ready, run⟩ := cap
  refine ⟨flightRecordedFin ready 20#u64 false false, (flight_record_fin_effect eRef eMut _ _ _ _ _).2
    (.mk run), ?_, ?_⟩
  · by_cases zero : ready.capacity = 0#usize
    · rw [flight_recorded_fin_without_capacity _ _ _ _ zero]
      exact run.retry_fields.upper
    · rw [flight_recorded_fin_with_capacity _ _ _ zero]
      exact run.retry_fields.upper
  · intro configured
    by_cases zero : ready.capacity = 0#usize
    · rw [flight_recorded_fin_without_capacity _ _ _ _ zero] at configured
      exact (configured zero).elim
    · rw [flight_recorded_fin_with_capacity _ _ _ zero]
      exact ⟨rfl, rfl⟩

private theorem empty_unsent (row : LoopbackTcpRow) (empty : row.send_buffer.len = 0#usize) :
    conn.Conn.unsent bRef bMut eRef eMut row = ok 0#u64 := by
  exact tcp_unsent_empty _ _ _ _ empty

private theorem fin_offer_unchanged (row : LoopbackTcpRow) (window : U16)
    (shiftZero : row.incarnation.agreed.receive_shift = 0#u8)
    (edge : row.incarnation.recv.edge.val = row.incarnation.recv.next.val + window.val) :
    arrive.Conn.offered bRef bMut eRef eMut row window = ok row := by
  let advertised := UScalar.cast .U64 window
  have advertisedVal : advertised.val = window.val := by
    unfold advertised
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (lt_trans window.hBounds (by decide))
  have shift : core.convert.num.FromU64U16.from window <<< row.incarnation.agreed.receive_shift =
      ok advertised := by
    rw [shiftZero, show core.convert.num.FromU64U16.from window = advertised from rfl]
    obtain ⟨v, run, val, _⟩ := Library.ok_of_spec
      (UScalar.ShiftLeft_spec advertised 0#u8 (UScalar.size .U64) (by decide) rfl)
    rwa [show v = advertised from UScalar.eq_of_val_eq (by
      have zero : (0#u8 : U8).val = 0 := rfl
      rw [val, zero, Nat.shiftLeft_zero]
      have size : UScalar.size .U64 = 2 ^ 64 := by simp only [UScalar.size, UScalarTy.numBits]
      rw [size]
      exact Nat.mod_eq_of_lt advertised.hBounds)] at run
  have receiveEdge : row.incarnation.recv.next + advertised = ok row.incarnation.recv.edge := by
    have max := row.incarnation.recv.edge.hBounds
    obtain ⟨v, run, val⟩ := Library.ok_of_spec
      (U64.add_spec (x := row.incarnation.recv.next) (y := advertised) (by
        change row.incarnation.recv.edge.val < 2 ^ 64 at max
        rw [U64.max_eq, advertisedVal]
        omega))
    rwa [show v = row.incarnation.recv.edge from UScalar.eq_of_val_eq (by rw [val, edge, advertisedVal])] at run
  have sameMax : seq.max64 row.incarnation.recv.edge row.incarnation.recv.edge =
      ok row.incarnation.recv.edge := by rw [max64_eq]; simp [greater]
  have receiveSame : { row.incarnation.recv with edge := row.incarnation.recv.edge } =
      row.incarnation.recv := by cases row.incarnation.recv; rfl
  have native := (offered_effect bRef bMut eRef eMut row window _).2 (.offered shift receiveEdge sameMax)
  rwa [receiveSame] at native

/-- The control-only FIN send records one sequence number and its packet
history. This frame names the fields native output can change. -/
structure LoopbackFinSentReadback (before after : LoopbackTcpRow) : Prop where
  row : after = { before with
    incarnation := { before.incarnation with
      wait_v6 := 0#u128
      state := after.incarnation.state
      ack_owed := false
      last_ack_sent := before.incarnation.recv.next
      send := { before.incarnation.send with
        next := after.incarnation.send.next
        max := after.incarnation.send.max
        fin := after.incarnation.send.fin }
      recv := { before.incarnation.recv with unacknowledged := 0#u8 }
      timers := after.incarnation.timers
      retrans := after.incarnation.retrans
      karn := after.incarnation.karn }
    flight := after.flight
    owes := false }
  state : after.incarnation.state =
    (match before.incarnation.state with | .CloseWait => conn.State.LastAck | _ => conn.State.FinWait1)
  step : after.incarnation.send.max.val = before.incarnation.send.next.val + 1
  nextMax : after.incarnation.send.next = after.incarnation.send.max
  una : after.incarnation.send.una = before.incarnation.send.una
  fin : after.incarnation.send.fin = .Sent before.incarnation.send.next
  flightCall : flight.Flight.record_fin eRef eMut before.flight 20#u64 false false = ok after.flight
  retry : after.flight.retry_end = before.flight.retry_end
  r1 : after.incarnation.retrans.r1_advised = before.incarnation.retrans.r1_advised ∨
    after.incarnation.retrans.r1_advised = false
  ackTimer : after.incarnation.timers.ack = seq.FAR
  persist : after.incarnation.timers.persist = seq.FAR
  timeWait : after.incarnation.timers.time_wait = before.incarnation.timers.time_wait
  idleTimer : after.incarnation.timers.idle = before.incarnation.timers.idle

/-- The FIN a drained row sends leaves its packet table well formed. -/
theorem LoopbackFinSentReadback.flight_wf {before after : LoopbackTcpRow}
    (frame : LoopbackFinSentReadback before after)
    (table : TcpLayerTopInv.RowFlightWf (TcpLayerTopInv.runsLaw vecTcpStorageLaws) before)
    (drained : before.incarnation.send.max = before.incarnation.send.next) :
    TcpLayerTopInv.RowFlightWf (TcpLayerTopInv.runsLaw vecTcpStorageLaws) after := by
  have iss : after.send.iss = before.send.iss := by rw [frame.row]
  have una : after.send.una = before.send.una := frame.una
  have len : after.send_buffer.len = before.send_buffer.len := by rw [frame.row]
  have max : before.send.max.val ≤ after.send.max.val := by
    have step := frame.step
    rw [← drained] at step
    exact Nat.le_of_lt (Nat.lt_of_succ_le step.ge)
  obtain ⟨_, record, valid⟩ := TcpLayerFlight.flight_record_fin_total 20#u64 false false
    (table.mono max (Nat.le_refl _) id)
  rw [Result.ok_injective (record.symm.trans frame.flightCall)] at valid
  unfold TcpLayerTopInv.RowFlightWf TcpLayerTopInv.textStart
  rw [iss, una, len]
  exact valid

/-- Commit a native FIN transmission at time zero. The FIN occupies one
sequence number even though its transmitted text is empty. -/
theorem loopback_native_fin_sent_with_frame (row : LoopbackTcpRow) (window : U16)
    (state : row.incarnation.state = .FinWait1 ∨ row.incarnation.state = .CloseWait)
    (empty : row.send_buffer.len = 0#usize)
    (drainedUna : row.incarnation.send.una = row.incarnation.send.next)
    (drainedMax : row.incarnation.send.max = row.incarnation.send.next)
    (seqBound : row.incarnation.send.next.val + 1 ≤ U64.max)
    (pastIss : row.incarnation.send.iss < row.incarnation.send.next)
    (resend : row.incarnation.resend = .No)
    (noPathRetry : row.flight.retry_end = 0#u64)
    (keepAlive : row.incarnation.keep_alive_owed = .No)
    (reset : row.reset = .None)
    (idle : row.incarnation.idle = .Off)
    (warm : row.incarnation.cold_mask &&& conn.COLD_TX = 0#u8)
    (receiveShift : row.incarnation.agreed.receive_shift = 0#u8)
    (recvEdge : row.incarnation.recv.edge.val = row.incarnation.recv.next.val + window.val) :
    let built : output.Built := { plan := loopbackFinPlan row, header := 20#usize, window }
    ∃ endSeq sent,
      output.Conn.sent bRef bMut eRef eMut row built 0#u64 = ok sent ∧
      endSeq.val = row.incarnation.send.next.val + 1 ∧
      sent.incarnation.send.next = endSeq ∧ sent.incarnation.send.max = endSeq ∧
      sent.incarnation.send.una = row.incarnation.send.una ∧
      sent.incarnation.send.fin = .Sent row.incarnation.send.next ∧
      sent.incarnation.state =
        (match row.incarnation.state with | .CloseWait => conn.State.LastAck | _ => conn.State.FinWait1) ∧
      sent.owes = false ∧
      sent.incarnation.ack_owed = false ∧ sent.incarnation.timers.ack = seq.FAR ∧
      sent.incarnation.recv.next = row.incarnation.recv.next ∧
      sent.incarnation.recv.edge = row.incarnation.recv.edge ∧
      sent.send_buffer = row.send_buffer ∧ sent.recv_buffer = row.recv_buffer ∧
      sent.generation = row.generation ∧ sent.orphaned = row.orphaned ∧
      (sent.flight.capacity ≠ 0#usize →
        sent.flight.fin_packet_len = 20#u64 ∧ sent.flight.retry_fin = false) ∧
      (row.incarnation.timers.retransmit = seq.FAR →
        0#u64 < row.incarnation.timers.time_wait → 0#u64 < row.incarnation.timers.idle →
        0#u64 < row.incarnation.timers.wake → 0#u64 < rtoMs row →
        0#u64 < sent.incarnation.timers.wake) ∧
      LoopbackFinSentReadback row sent := by
  let plan := loopbackFinPlan row
  let seqNo := row.incarnation.send.next
  let built : output.Built := { plan, header := 20#usize, window }
  obtain ⟨endSeq, endRun, endVal⟩ := Library.ok_of_spec
    (U64.add_spec (x := seqNo) (y := 1#u64) seqBound)
  have endValue : endSeq.val = seqNo.val + 1 := endVal
  have endGt : seqNo < endSeq := by
    change seqNo.val < endSeq.val
    rw [endValue]
    omega
  have endNe : endSeq ≠ seqNo := ne_of_gt endGt
  have finFlags : sentSynFin plan ≠ 0#u8 := by
    change ((arrive.ACK ||| arrive.FIN) &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8
    rw [arrive.ACK_eq, arrive.FIN_eq, arrive.SYN_eq]
    decide
  have hasFin : sentHasFin plan = 1#u64 := by
    dsimp only [sentHasFin, sentSynFin, plan, loopbackFinPlan]
    rw [arrive.SYN_eq, arrive.ACK_eq, arrive.FIN_eq]
    decide
  have noSyn : sentHasSyn plan = 0#u64 := by
    dsimp only [sentHasSyn, sentSynFin, plan, loopbackFinPlan]
    rw [arrive.SYN_eq, arrive.ACK_eq, arrive.FIN_eq]
    decide
  have noSynFlag : (sentSynFin plan &&& arrive.SYN) = 0#u8 := by
    dsimp only [sentSynFin, plan, loopbackFinPlan]
    rw [arrive.SYN_eq, arrive.ACK_eq, arrive.FIN_eq]
    decide
  have hasAck : (plan.flags &&& arrive.ACK) ≠ 0#u8 := by
    change (((arrive.ACK ||| arrive.FIN) &&& arrive.ACK) : U8) ≠ 0#u8
    rw [arrive.ACK_eq, arrive.FIN_eq]
    decide
  have addZero : seqNo + 0#u64 = ok seqNo := by
    obtain ⟨v, run, val⟩ := Library.ok_of_spec (U64.add_spec (x := seqNo) (y := 0#u64) (by scalar_tac))
    rwa [show v = seqNo from UScalar.eq_of_val_eq (by rw [val]; rfl)] at run
  have noRepair : sentRepairsFin row plan = false := by
    simp [sentRepairsFin, plan, loopbackFinPlan, drainedMax]
  obtain ⟨flightOut, flightRun, retryEnd, flightFin⟩ := fin_record_native row.flight
  let cleared : LoopbackTcpRow := { row with incarnation.wait_v6 := 0#u128 }
  let flagRow : LoopbackTcpRow := { cleared with incarnation.send.fin := .Sent seqNo, flight := flightOut }
  let nextState := match row.incarnation.state with
    | .CloseWait => conn.State.LastAck
    | _ => conn.State.FinWait1
  let stateRow : LoopbackTcpRow := { flagRow with incarnation.state := nextState }
  have advanceState : output.Conn.after_fin_sent bRef bMut eRef eMut flagRow = ok stateRow := by
    rw [after_fin_sent_spec]
    rcases state with h | h <;> simp [cleared, flagRow, stateRow, nextState, h]
  have endStage : SentEndRun bRef bMut eRef eMut cleared plan built.header (sentRepairsFin row plan)
      (decide (plan.seq < row.incarnation.send.max)) stateRow seqNo endSeq := by
    have packet : plan.text + UScalar.cast .U64 built.header = ok 20#u64 := by
      have castLen : UScalar.cast .U64 (20#usize : Usize) = 20#u64 :=
        UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; decide)
      change (0#u64 : U64) + UScalar.cast .U64 (20#usize : Usize) = ok 20#u64
      rw [castLen]
      obtain ⟨v, run, val⟩ := Library.ok_of_spec (U64.add_spec (x := 0#u64) (y := 20#u64) (by scalar_tac))
      rwa [show v = 20#u64 from UScalar.eq_of_val_eq (by rw [val]; rfl)] at run
    refine .with_fin (synEnd := seqNo) finFlags (by rw [hasFin]; decide) addZero packet ?_ advanceState ?_ ?_
    · rw [noRepair, drainedMax, show decide (plan.seq < row.incarnation.send.next) = false from
        decide_eq_false (lt_irrefl seqNo.val)]
      exact flightRun
    · rwa [noSyn]
    · rwa [hasFin]
  let karn := sentKarnValue stateRow plan.seq endSeq row.incarnation.send.max 0#u64
  have karnShape : karn = stateRow ∨ karn =
      { stateRow with incarnation.karn := { stateRow.incarnation.karn with
          seq := endSeq, sent_at := 0#u64, active := true } } := by
    unfold karn sentKarnValue
    rw [drainedMax, show plan.seq = seqNo from rfl, ite_eq_right (lt_irrefl _)]
    split <;> simp
  have karnInc : karn.incarnation = { stateRow.incarnation with karn := karn.incarnation.karn } := by
    rcases karnShape with h | h <;> rw [h]
  have karnMax : karn.incarnation.send.max = seqNo := by rw [karnInc]; exact drainedMax
  have karnFlight : karn.flight = flightOut := by rcases karnShape with h | h <;> rw [h]
  let pre := sentPreOffered karn plan endSeq karn.flight
  have preNext : pre.incarnation.send.next = endSeq := by
    change sentNextSeq karn plan endSeq = _
    unfold sentNextSeq
    have karnNext : karn.incarnation.send.next = seqNo := by rw [karnInc]
    simp [show plan.seq = seqNo from rfl, karnNext, endGt, endNe]
  have preMax : pre.incarnation.send.max = endSeq := by
    change sentMaxSeq karn endSeq = _
    unfold sentMaxSeq
    rw [karnMax, ite_eq_left endGt]
  have preUna : pre.incarnation.send.una = row.incarnation.send.una := by
    change karn.incarnation.send.una = _
    rw [karnInc]
  have offered : arrive.Conn.offered bRef bMut eRef eMut pre window = ok pre := by
    apply fin_offer_unchanged
    · change karn.incarnation.agreed.receive_shift = _
      rw [karnInc]; exact receiveShift
    · change karn.incarnation.recv.edge.val = karn.incarnation.recv.next.val + window.val
      rw [karnInc]; exact recvEdge
  have ackStage : SentAckRun bRef bMut eRef eMut karn plan window endSeq
      row.incarnation.send.max karn.flight false pre (sentAckTimerChanged karn false) :=
    .ack hasAck noSynFlag offered
  let timer1 := sentAckTimerChanged karn false
  let rto := rtoMs pre
  let sent6 := sentArmRow row pre pre plan endSeq 0#u64 rto timer1
  let timer2 := (sentArmFields row pre pre plan endSeq 0#u64 rto timer1).timerChanged
  have needsRetrans : sentNeedsRetrans row pre plan endSeq = true := by
    unfold sentNeedsRetrans
    rw [preUna, drainedUna, drainedMax]
    simp [show plan.seq = seqNo from rfl, endNe]
  have retrans : SentRetransRun bRef bMut eRef eMut row pre plan endSeq 0#u64 timer1 sent6 timer2 :=
    .empty needsRetrans (by change ¬ ((0#u64 : U64) > 0#u64); decide) (rto_ms_eq bRef bMut eRef eMut pre)
  have warm6 : (sent6.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8 := by
    change (karn.incarnation.cold_mask &&& conn.COLD_TX) = _
    rw [karnInc]; exact warm
  have noUnsent : conn.Conn.unsent bRef bMut eRef eMut sent6 = ok 0#u64 := by
    apply empty_unsent
    change karn.send_buffer.len = _
    rcases karnShape with h | h <;> rw [h] <;> exact empty
  have unacknowledged : (sent6.incarnation.send.max != sent6.incarnation.send.una) = true := by
    change (pre.incarnation.send.max != pre.incarnation.send.una) = true
    rw [preMax, preUna, drainedUna]
    exact bne_iff_ne.mpr endNe
  have noPersist : sentNeedsPersistArm sent6 0#u64 = false := by
    rw [sentNeedsPersistArm, unacknowledged, Bool.or_true]
    rfl
  let sent8 := { sent6 with incarnation.timers.persist := sentPersistNoArm sent6 0#u64 }
  let changed := sentPersistNoArmChanged sent6 0#u64 timer2
  let settled := { sent8 with incarnation.timers.wake := wakeOf sent8.incarnation.timers }
  let sent9 := if changed then settled else sent8
  have settleRun : SentSettleRun sent8 changed sent9 := by
    by_cases h : changed = true
    · have eq : sent9 = settled := ite_eq_left h
      rw [eq]
      exact .settle h (settle_eq _)
    · have eq : sent9 = sent8 := ite_eq_right h
      rw [eq]
      exact .unchanged (Bool.eq_false_of_not_eq_true h)
  have tailRun : SentTailRun bRef bMut eRef eMut sent6 0#u64 false timer2 (sentFinalRow sent9 false) :=
    .mk noUnsent (.no_arm noPersist) (.off rfl) settleRun (.no_unsent (by decide))
  have sendRun : output.Conn.sent bRef bMut eRef eMut row built 0#u64 = ok (sentFinalRow sent9 false) := by
    apply (sent_effect bRef bMut eRef eMut row built 0#u64 _).2
    refine .mk (f0 := row.flight) (f1 := karn.flight) (self1 := cleared) (self2 := cleared)
      (self3 := stateRow) (self4 := karn) (self5 := pre) (self6 := sent6) (self7 := sent6)
      (dataEnd := seqNo) (endSeq := endSeq) (idle := false)
      (.skip (fun h => (by decide : ¬ ((0#u64 : U64) > 0#u64)) h.2))
      (.no_resend resend) (.off (by unfold alive.Conn.idle_on; rw [idle])) endStage
      (.karn endNe (sent_karn_eq bRef bMut eRef eMut stateRow plan.seq endSeq row.incarnation.send.max 0#u64))
      .no_text ackStage retrans
      (.skip (Or.inr (Or.inr warm6))) tailRun
  have preserve9 :
      sent9.incarnation.send = pre.incarnation.send ∧
      sent9.incarnation.state = karn.incarnation.state ∧
      sent9.incarnation.ack_owed = false ∧
      sent9.incarnation.timers.ack = seq.FAR ∧
      sent9.incarnation.recv.next = karn.incarnation.recv.next ∧
      sent9.incarnation.recv.edge = karn.incarnation.recv.edge ∧
      sent9.incarnation.resend = karn.incarnation.resend ∧
      sent9.incarnation.keep_alive_owed = karn.incarnation.keep_alive_owed ∧
      sent9.reset = karn.reset ∧ sent9.flight = karn.flight ∧
      sent9.send_buffer = karn.send_buffer ∧ sent9.recv_buffer = karn.recv_buffer ∧
      sent9.generation = karn.generation ∧ sent9.orphaned = karn.orphaned := by
    dsimp only [sent9]
    split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨send9, state9, ack9, ackTimer9, recvNext9, recvEdge9, resend9, keep9, reset9, flight9,
    sendBuffer9, recvBuffer9, generation9, orphaned9⟩ := preserve9
  have iss9 : sent9.incarnation.send.iss = row.incarnation.send.iss := by
    rw [send9]
    change karn.incarnation.send.iss = _
    rw [karnInc]
  have next9 : sent9.incarnation.send.next = endSeq := by rw [send9]; exact preNext
  have fin9 : sent9.incarnation.send.fin = .Sent seqNo := by
    rw [send9]
    change karn.incarnation.send.fin = _
    rw [karnInc]
  have reset9 : sent9.reset = .None := by
    rw [reset9]
    rcases karnShape with h | h <;> rw [h] <;> exact reset
  have resendRow : karn.incarnation.resend = .No := by rw [karnInc]; exact resend
  have keepRow : karn.incarnation.keep_alive_owed = .No := by rw [karnInc]; exact keepAlive
  have clear : sentClearsOwes sent9 false = true := by
    unfold sentClearsOwes finUnsent
    rw [ack9, flight9, karnFlight, retryEnd, noPathRetry, resend9, resendRow, keep9, keepRow,
      reset9, next9, iss9, fin9]
    have noIss : endSeq ≠ row.incarnation.send.iss := ne_of_gt (lt_trans pastIss endGt)
    exact by simp [noIss, not_le_of_gt endGt]
  have finalEq : sentFinalRow sent9 false = { sent9 with owes := false } := by
    simp [sentFinalRow, clear]
  refine ⟨endSeq, sentFinalRow sent9 false, sendRun, endValue, ?_⟩
  rw [finalEq]
  refine ⟨next9, by rw [send9]; exact preMax, by rw [send9]; exact preUna,
    fin9, ?_, rfl, ack9, ackTimer9, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change sent9.incarnation.state = nextState
    rw [state9, karnInc]
  · rw [recvNext9, karnInc]
  · rw [recvEdge9, karnInc]
  · rw [sendBuffer9]
    rcases karnShape with h | h <;> rw [h]
  · rw [recvBuffer9]
    rcases karnShape with h | h <;> rw [h]
  · rw [generation9]
    rcases karnShape with h | h <;> rw [h]
  · rw [orphaned9]
    rcases karnShape with h | h <;> rw [h]
  · change sent9.flight.capacity ≠ 0#usize → _
    rw [flight9, karnFlight]
    exact flightFin

  · intro beforeRetransmit beforeTimeWait beforeIdle beforeWake rtoPositive
    have retransAt : pre.incarnation.timers.retransmit = seq.FAR := by
      change karn.incarnation.timers.retransmit = _
      rw [karnInc]
      exact beforeRetransmit
    have hold : pre.incarnation.ecn.timer_hold = row.incarnation.ecn.timer_hold := by
      change karn.incarnation.ecn.timer_hold = _
      rw [karnInc]
    have handoff : pre.incarnation.retrans.first_handoff = row.incarnation.retrans.first_handoff := by
      change karn.incarnation.retrans.first_handoff = _
      rw [karnInc]
    have rtoSame : rto = rtoMs row := by
      unfold rto rtoMs
      change rtoMs karn = _
      unfold rtoMs
      rw [karnInc]
    have rtoLe : ¬ rto > seq.FAR := by
      intro above
      have h := rtoMs_val pre
      change seq.FAR.val < (rtoMs pre).val at above
      rw [h] at above
      exact not_lt_of_ge (Nat.min_le_right _ _) above
    have afterZero : core.num.U64.saturating_add 0#u64 rto = rto := by
      apply UScalar.eq_of_val_eq
      rw [Library.u64_saturating_add_val]
      change min U64.max (0 + rto.val) = rto.val
      have bound := rto.hBounds
      change rto.val < 2 ^ 64 at bound
      rw [Nat.zero_add, Nat.min_eq_right (by rw [U64.max_eq]; omega)]
    have afterRetransmit : sent6.incarnation.timers.retransmit =
        (if row.incarnation.ecn.timer_hold then seq.FAR else rto) := by
      change (sentArmFields row pre pre plan endSeq 0#u64 rto timer1).retransAt = _
      unfold sentArmFields
      dsimp only
      rw [retransAt, preUna, drainedUna, drainedMax, handoff, hold]
      cases row.incarnation.retrans.first_handoff <;>
        cases row.incarnation.ecn.timer_hold <;>
        simp [show plan.seq = seqNo from rfl, endNe, afterZero, rtoLe]
    have positiveRetrans : 0#u64 < sent8.incarnation.timers.retransmit := by
      change 0#u64 < sent6.incarnation.timers.retransmit
      rw [afterRetransmit]
      split
      · change 0 < seq.FAR.val
        rw [seq.FAR_val]
        decide
      · rwa [rtoSame]
    have timeWait8 : sent8.incarnation.timers.time_wait = row.incarnation.timers.time_wait := by
      change karn.incarnation.timers.time_wait = _
      rw [karnInc]
    have idle8 : sent8.incarnation.timers.idle = row.incarnation.timers.idle := by
      change karn.incarnation.timers.idle = _
      rw [karnInc]
    have wake8 : sent8.incarnation.timers.wake = row.incarnation.timers.wake := by
      change karn.incarnation.timers.wake = _
      rw [karnInc]
    have ack8 : sent8.incarnation.timers.ack = seq.FAR := rfl
    have persist8 : 0#u64 < sent8.incarnation.timers.persist := by
      change 0#u64 < sentPersistNoArm sent6 0#u64
      unfold sentPersistNoArm
      have far : 0#u64 < seq.FAR := by
        change 0 < seq.FAR.val
        rw [seq.FAR_val]
        decide
      by_cases h : sent6.incarnation.timers.persist = seq.FAR <;> simp [h, far, unacknowledged]
    have settledWake : 0#u64 < settled.incarnation.timers.wake := by
      change 0 < (wakeOf sent8.incarnation.timers).val
      rw [wakeOf_val, timeWait8, idle8, ack8]
      have far : 0 < seq.FAR.val := by rw [seq.FAR_val]; decide
      change 0 < sent8.incarnation.timers.retransmit.val at positiveRetrans
      change 0 < sent8.incarnation.timers.persist.val at persist8
      change 0 < row.incarnation.timers.time_wait.val at beforeTimeWait
      change 0 < row.incarnation.timers.idle.val at beforeIdle
      omega
    change 0#u64 < sent9.incarnation.timers.wake
    dsimp only [sent9]
    split
    · exact settledWake
    · rwa [wake8]

  · refine {
      row := ?_
      state := by change sent9.incarnation.state = nextState; rw [state9, karnInc]
      step := by rw [show sent9.incarnation.send.max = endSeq by rw [send9]; exact preMax]; exact endValue
      nextMax := by rw [send9, preNext, preMax]
      una := by rw [send9]; exact preUna
      fin := fin9
      flightCall := by
        change flight.Flight.record_fin eRef eMut row.flight 20#u64 false false = ok sent9.flight
        rw [flight9, karnFlight]
        exact flightRun
      retry := by
        change sent9.flight.retry_end = row.flight.retry_end
        rw [flight9, karnFlight]
        exact retryEnd
      r1 := ?_
      ackTimer := ackTimer9
      persist := ?_
      timeWait := ?_
      idleTimer := ?_ }
    · dsimp only [sent9]
      split <;> rcases karnShape with h | h <;>
        simp only [settled, sent8, sent6, pre, h, stateRow, flagRow, cleared]
    · have arm : (sentArmFields row pre pre plan endSeq 0#u64 rto timer1).retrans.r1_advised =
          pre.incarnation.retrans.r1_advised ∨
        (sentArmFields row pre pre plan endSeq 0#u64 rto timer1).retrans.r1_advised = false := by
        unfold sentArmFields
        dsimp only
        split
        · cases pre.incarnation.retrans.first_handoff with
          | None =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            split
            · exact Or.inr rfl
            · exact Or.inl rfl
          | Deferred =>
            simp only [↓reduceIte]
            exact Or.inl True.intro
        · split
          · split <;> exact Or.inl rfl
          · exact Or.inl rfl
      have keep : pre.incarnation.retrans.r1_advised = row.incarnation.retrans.r1_advised := by
        change karn.incarnation.retrans.r1_advised = _
        rw [karnInc]
      rw [keep] at arm
      dsimp only [sent9]
      split <;> exact arm
    · have persist : sentPersistNoArm sent6 0#u64 = seq.FAR := by
        unfold sentPersistNoArm
        by_cases h : sent6.incarnation.timers.persist = seq.FAR <;> simp [h, unacknowledged]
      dsimp only [sent9]
      split <;> exact persist
    · have keep : karn.incarnation.timers.time_wait = row.incarnation.timers.time_wait := by rw [karnInc]
      dsimp only [sent9]
      split <;> exact keep
    · have keep : karn.incarnation.timers.idle = row.incarnation.timers.idle := by rw [karnInc]
      dsimp only [sent9]
      split <;> exact keep

/-- Native FIN output with the original wake and sequence receipt. -/
theorem loopback_native_fin_sent_with_wake (row : LoopbackTcpRow) (window : U16)
    (state : row.incarnation.state = .FinWait1 ∨ row.incarnation.state = .CloseWait)
    (empty : row.send_buffer.len = 0#usize)
    (drainedUna : row.incarnation.send.una = row.incarnation.send.next)
    (drainedMax : row.incarnation.send.max = row.incarnation.send.next)
    (seqBound : row.incarnation.send.next.val + 1 ≤ U64.max)
    (pastIss : row.incarnation.send.iss < row.incarnation.send.next)
    (resend : row.incarnation.resend = .No)
    (noPathRetry : row.flight.retry_end = 0#u64)
    (keepAlive : row.incarnation.keep_alive_owed = .No)
    (reset : row.reset = .None)
    (idle : row.incarnation.idle = .Off)
    (warm : row.incarnation.cold_mask &&& conn.COLD_TX = 0#u8)
    (receiveShift : row.incarnation.agreed.receive_shift = 0#u8)
    (recvEdge : row.incarnation.recv.edge.val = row.incarnation.recv.next.val + window.val) :
    let built : output.Built := { plan := loopbackFinPlan row, header := 20#usize, window }
    ∃ endSeq sent,
      output.Conn.sent bRef bMut eRef eMut row built 0#u64 = ok sent ∧
      endSeq.val = row.incarnation.send.next.val + 1 ∧
      sent.incarnation.send.next = endSeq ∧ sent.incarnation.send.max = endSeq ∧
      sent.incarnation.send.una = row.incarnation.send.una ∧
      sent.incarnation.send.fin = .Sent row.incarnation.send.next ∧
      sent.incarnation.state =
        (match row.incarnation.state with | .CloseWait => conn.State.LastAck | _ => conn.State.FinWait1) ∧
      sent.owes = false ∧
      sent.incarnation.ack_owed = false ∧ sent.incarnation.timers.ack = seq.FAR ∧
      sent.incarnation.recv.next = row.incarnation.recv.next ∧
      sent.incarnation.recv.edge = row.incarnation.recv.edge ∧
      sent.send_buffer = row.send_buffer ∧ sent.recv_buffer = row.recv_buffer ∧
      sent.generation = row.generation ∧ sent.orphaned = row.orphaned ∧
      (sent.flight.capacity ≠ 0#usize →
        sent.flight.fin_packet_len = 20#u64 ∧ sent.flight.retry_fin = false) ∧
      (row.incarnation.timers.retransmit = seq.FAR →
        0#u64 < row.incarnation.timers.time_wait → 0#u64 < row.incarnation.timers.idle →
        0#u64 < row.incarnation.timers.wake → 0#u64 < rtoMs row →
        0#u64 < sent.incarnation.timers.wake) := by
  obtain ⟨endSeq, sent, run, endVal, next, max, una, fin, sentState, owes, ack, ackTimer,
    recvNext, recvEdge, sendRing, recvRing, gen, owned, flight, wake, _⟩ :=
    loopback_native_fin_sent_with_frame row window state empty drainedUna drainedMax seqBound pastIss resend
      noPathRetry keepAlive reset idle warm receiveShift recvEdge
  exact ⟨endSeq, sent, run, endVal, next, max, una, fin, sentState, owes, ack, ackTimer,
    recvNext, recvEdge, sendRing, recvRing, gen, owned, flight, wake⟩

/-- Native FIN send and exact sequence and storage readback. -/
theorem loopback_native_fin_sent (row : LoopbackTcpRow) (window : U16)
    (state : row.incarnation.state = .FinWait1 ∨ row.incarnation.state = .CloseWait)
    (empty : row.send_buffer.len = 0#usize)
    (drainedUna : row.incarnation.send.una = row.incarnation.send.next)
    (drainedMax : row.incarnation.send.max = row.incarnation.send.next)
    (seqBound : row.incarnation.send.next.val + 1 ≤ U64.max)
    (pastIss : row.incarnation.send.iss < row.incarnation.send.next)
    (resend : row.incarnation.resend = .No)
    (noPathRetry : row.flight.retry_end = 0#u64)
    (keepAlive : row.incarnation.keep_alive_owed = .No)
    (reset : row.reset = .None)
    (idle : row.incarnation.idle = .Off)
    (warm : row.incarnation.cold_mask &&& conn.COLD_TX = 0#u8)
    (receiveShift : row.incarnation.agreed.receive_shift = 0#u8)
    (recvEdge : row.incarnation.recv.edge.val = row.incarnation.recv.next.val + window.val) :
    let built : output.Built := { plan := loopbackFinPlan row, header := 20#usize, window }
    ∃ endSeq sent,
      output.Conn.sent bRef bMut eRef eMut row built 0#u64 = ok sent ∧
      endSeq.val = row.incarnation.send.next.val + 1 ∧
      sent.incarnation.send.next = endSeq ∧ sent.incarnation.send.max = endSeq ∧
      sent.incarnation.send.una = row.incarnation.send.una ∧
      sent.incarnation.send.fin = .Sent row.incarnation.send.next ∧
      sent.incarnation.state =
        (match row.incarnation.state with | .CloseWait => conn.State.LastAck | _ => conn.State.FinWait1) ∧
      sent.owes = false ∧
      sent.incarnation.ack_owed = false ∧ sent.incarnation.timers.ack = seq.FAR ∧
      sent.incarnation.recv.next = row.incarnation.recv.next ∧
      sent.incarnation.recv.edge = row.incarnation.recv.edge ∧
      sent.send_buffer = row.send_buffer ∧ sent.recv_buffer = row.recv_buffer ∧
      sent.generation = row.generation ∧ sent.orphaned = row.orphaned ∧
      (sent.flight.capacity ≠ 0#usize →
        sent.flight.fin_packet_len = 20#u64 ∧ sent.flight.retry_fin = false) := by
  obtain ⟨endSeq, sent, run, endValue, next, max, una, fin, state', owes, ack, timer, recvNext,
    recvEdge', sendBuffer, recvBuffer, generation, orphaned, flight, _⟩ :=
    loopback_native_fin_sent_with_wake row window state empty drainedUna drainedMax seqBound pastIss
      resend noPathRetry keepAlive reset idle warm receiveShift recvEdge
  exact ⟨endSeq, sent, run, endValue, next, max, una, fin, state', owes, ack, timer, recvNext,
    recvEdge', sendBuffer, recvBuffer, generation, orphaned, flight⟩

#print axioms loopback_native_fin_sent_with_frame
#print axioms loopback_native_fin_sent_with_wake
#print axioms loopback_native_fin_sent

end StackGlue.Poll
