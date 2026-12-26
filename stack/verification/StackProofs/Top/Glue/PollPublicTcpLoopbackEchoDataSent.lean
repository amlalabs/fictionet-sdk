import TcpLayer.Inv.TopInv.RowDefs.ColdMask
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoDataPlan
import TcpLayer.Effect.Output.Sent
import TcpLayer.Effect.Output.SentCold
import TcpLayer.Effect.Output.SentKarn
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Effect.Conn.TimersSettle
import TcpLayer.Effect.Arrive.Offered
import TcpLayer.Effect.Seq.Constants
import StackProofs.Top.Glue.PollPublicTcpLoopbackSendOpen

/-! # Native sent bookkeeping for the six-byte loopback data segment -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpEffect

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

/-- The established row fields consumed by the native send bookkeeping. -/
structure LoopbackTcpEchoSentFields (row : LoopbackTcpRow) (sendSeq recvNext : U64)
    (window : U16 := 8192#u16) : Prop where
  seqBound : sendSeq.val + 8192 + 4 + seq.CYCLE.val < seq.LIMIT.val
  sendNext : row.incarnation.send.next = sendSeq
  sendMax : row.incarnation.send.max = sendSeq
  sendUna : row.incarnation.send.una = sendSeq
  recvNextEq : row.incarnation.recv.next = recvNext
  recvEdge : row.incarnation.recv.edge.val = recvNext.val + window.val
  receiveShift : row.incarnation.agreed.receive_shift = 0#u8
  resend : row.incarnation.resend = .No
  idle : row.incarnation.idle = .Off
  persistFar : row.incarnation.timers.persist = seq.FAR
  retransFar : row.incarnation.timers.retransmit = seq.FAR
  state : row.incarnation.state = .Established
  keepAliveOwed : row.incarnation.keep_alive_owed = .No
  reset : row.reset = .None
  sendFin : row.incarnation.send.fin = .None
  noPathRetry : row.flight.retry_end = 0#u64

/-- Native row fields carried unchanged by a six-byte data send. -/
structure LoopbackTcpEchoSentPreserved (before after : LoopbackTcpRow) : Prop where
  ends : after.incarnation.ends = before.incarnation.ends
  agreed : after.incarnation.agreed = before.incarnation.agreed
  txBase : after.incarnation.tx_base_sum = before.incarnation.tx_base_sum
  txMax : after.incarnation.tx_max_len = before.incarnation.tx_max_len
  settings : after.settings = before.settings
  now : after.now = before.now
  rowGeneration : after.generation = before.generation
  orphaned : after.orphaned = before.orphaned
  receiveNext : after.incarnation.recv.next = before.incarnation.recv.next
  receiveEdge : after.incarnation.recv.edge = before.incarnation.recv.edge
  receiveFin : after.incarnation.recv.fin = before.incarnation.recv.fin
  receiveRing : after.recv_buffer = before.recv_buffer
  early : after.early = before.early
  sacked : after.sacked = before.sacked
  sendIss : after.incarnation.send.iss = before.incarnation.send.iss
  sendWindow : after.incarnation.send.window = before.incarnation.send.window ∧
    after.incarnation.send.taken = before.incarnation.send.taken ∧
    after.incarnation.send.edge = before.incarnation.send.edge
  lastKeepAlive : after.incarnation.last_keep_alive = before.incarnation.last_keep_alive
  idle : after.incarnation.idle = before.incarnation.idle
  resend : after.incarnation.resend = before.incarnation.resend
  reset : after.reset = before.reset
  keepAliveOwed : after.incarnation.keep_alive_owed = before.incarnation.keep_alive_owed
  sendFin : after.incarnation.send.fin = before.incarnation.send.fin
  rtt : after.incarnation.rtt = before.incarnation.rtt
  congestion : after.incarnation.congestion = before.incarnation.congestion
  rttConfig : after.incarnation.rtt_config = before.incarnation.rtt_config
  timerHold : after.incarnation.ecn.timer_hold = before.incarnation.ecn.timer_hold
  timeWait : after.incarnation.timers.time_wait = before.incarnation.timers.time_wait
  idleTimer : after.incarnation.timers.idle = before.incarnation.timers.idle
  reports : after.reports = before.reports
  coldMask : after.incarnation.cold_mask = before.incarnation.cold_mask
  twAtFar : after.incarnation.tw_at_far = before.incarnation.tw_at_far
  postColdSound : TcpLayerTopInv.ColdMaskSound before → TcpLayerTopInv.ColdMaskSound after

private theorem echo_sent_arm_r1 (before planned mid : LoopbackTcpRow)
    (plan : output.Plan) (next now rto : U64) (changed : Bool) :
    (sentArmFields before planned mid plan next now rto changed).retrans.r1_advised =
      mid.incarnation.retrans.r1_advised ∨
    (sentArmFields before planned mid plan next now rto changed).retrans.r1_advised = false := by
  unfold sentArmFields
  dsimp only
  split
  · cases mid.incarnation.retrans.first_handoff with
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

theorem loopback_sent_cold_sound (before after : LoopbackTcpRow)
    (mask : after.incarnation.cold_mask = before.incarnation.cold_mask)
    (tx : TcpLayerTopInv.coldTx after = TcpLayerTopInv.coldTx before)
    (rx : TcpLayerTopInv.coldRx after =
      TcpLayerTopInv.coldRx { before with incarnation.retrans.r1_advised :=
        after.incarnation.retrans.r1_advised })
    (arm : after.incarnation.retrans.r1_advised = before.incarnation.retrans.r1_advised ∨
      after.incarnation.retrans.r1_advised = false)
    (sound : TcpLayerTopInv.ColdMaskSound before) :
    TcpLayerTopInv.ColdMaskSound after := by
  constructor
  · intro active
    change after.incarnation.cold_mask.val &&& conn.COLD_TX.val ≠ 0
    rw [mask]
    exact sound.1 (tx ▸ active)
  · intro active
    change after.incarnation.cold_mask.val &&& conn.COLD_RX.val ≠ 0
    rw [mask]
    apply sound.2
    rw [rx] at active
    rcases arm with same | off
    · rw [same] at active
      exact active
    · rw [off] at active
      unfold TcpLayerTopInv.coldRx at active ⊢
      change ((((((((((before.incarnation.send_cold.urgent_active ||
        (before.incarnation.send_cold.prev_loss_end != 0#u64)) ||
        (match before.incarnation.congestion.recovery with | .Fast => true | _ => false)) ||
        (0 < before.sacked.len.val)) ||
        (0 < before.incarnation.send_cold.sack_dups.val)) || before.reopen.from_tw) || before.incarnation.retrans.r1_advised) ||
        before.incarnation.ecn.timer_hold) ||
        (match before.incarnation.agreed.ecn with | .On => true | .Off => false)) ||
        (match before.settings.algorithm with | .Reno => false | .Cubic => true)) ||
        before.incarnation.recv_cold.urgent_signaled) = true
      cases before.incarnation.retrans.r1_advised
      · exact active
      · simp only [Bool.or_true, Bool.true_or]

private theorem echo_sent_preserved_after (row queued karn : LoopbackTcpRow)
    (plan : output.Plan) (endSeq : U64) (limSent : U64) (limCredit : U8)
    (karnPreserved : LoopbackTcpEchoSentPreserved row karn) :
    let pre := sentPreOffered karn plan endSeq queued.flight
    let largest := greater pre.incarnation.send_cold.largest_flight_segment 6#u64
    let rto := rtoMs pre
    let largestRow := sentWithLargest pre largest
    let iwSent := if (pre.incarnation.cold_mask &&& sentColdPayloadMask) = 0#u8 then
        pre.incarnation.send_cold.iw_sent
      else core.num.U64.saturating_add pre.incarnation.send_cold.iw_sent 1#u64
    let payloadRow := sentColdBaseRow largestRow limSent limCredit iwSent
    let mid := sentTextRow payloadRow 0#u64
    let midChanged := sentTextTimerChanged payloadRow (sentAckTimerChanged karn false)
    let sent6 := sentArmRow queued pre mid plan endSeq 0#u64 rto midChanged
    let changed := (sentArmFields queued pre mid plan endSeq 0#u64 rto midChanged).timerChanged
    let sent8 := { sent6 with incarnation := { sent6.incarnation with
      timers := { sent6.incarnation.timers with persist := sentPersistNoArm sent6 0#u64 } } }
    let changed3 := sentPersistNoArmChanged sent6 0#u64 changed
    let settled := { sent8 with incarnation := { sent8.incarnation with
      timers := { sent8.incarnation.timers with wake := wakeOf sent8.incarnation.timers } } }
    let sent9 := if changed3 then settled else sent8
    LoopbackTcpEchoSentPreserved row (sentFinalRow sent9 false) := by
  intro pre largest rto largestRow iwSent payloadRow mid midChanged sent6 changed sent8 changed3 settled sent9
  have cold6 : TcpLayerTopInv.ColdMaskSound row → TcpLayerTopInv.ColdMaskSound sent6 := by
    intro initialSound
    exact loopback_sent_cold_sound karn sent6 rfl rfl rfl
      (echo_sent_arm_r1 queued pre mid plan endSeq 0#u64 rto midChanged)
      (karnPreserved.postColdSound initialSound)
  unfold sentFinalRow
  split <;> (dsimp only [sent9]; split) <;>
    exact ⟨karnPreserved.ends, karnPreserved.agreed, karnPreserved.txBase, karnPreserved.txMax,
      karnPreserved.settings, karnPreserved.now, karnPreserved.rowGeneration, karnPreserved.orphaned,
      karnPreserved.receiveNext, karnPreserved.receiveEdge, karnPreserved.receiveFin, karnPreserved.receiveRing,
      karnPreserved.early, karnPreserved.sacked, karnPreserved.sendIss, karnPreserved.sendWindow,
      karnPreserved.lastKeepAlive, karnPreserved.idle, karnPreserved.resend, karnPreserved.reset,
      karnPreserved.keepAliveOwed, karnPreserved.sendFin, karnPreserved.rtt, karnPreserved.congestion,
      karnPreserved.rttConfig, karnPreserved.timerHold, karnPreserved.timeWait,
      karnPreserved.idleTimer, karnPreserved.reports, karnPreserved.coldMask, karnPreserved.twAtFar, cold6⟩

/-- A fresh short send advances SND.NXT and SND.MAX by six. The native
small-text branch retains the flight table, and the payload stays queued until
acknowledgment. The reached row settles its post-send timers. -/
theorem loopback_echo_six_bytes_sent_window_readback
    {row : LoopbackTcpRow} {sendSeq recvNext : U64}
    (window : U16) (est : LoopbackTcpEchoSentFields row sendSeq recvNext window)
    (initial : (row.incarnation.cold_mask &&& sentColdPayloadMask) ≠ 0#u8 →
      (row.incarnation.cold_mask &&& conn.COLD_IW) ≠ 0#u8 ∧
      (row.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8 ∧
      row.incarnation.congestion.cwnd ≥ 1460#u64 ∧
      row.incarnation.send.iss.val < U64.max)
    (tx : ring.Ring (alloc.vec.Vec U8)) (len : tx.len = 6#usize) :
    let queued := { row with owes := true, send_buffer := tx }
    let plan : output.Plan := { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }
    let built : output.Built := { plan := plan, header := 20#usize, window := window }
    ∃ endSeq sent,
      output.Conn.sent bRef bMut eRef eMut queued built 0#u64 = ok sent ∧
      endSeq.val = sendSeq.val + 6 ∧ sent.incarnation.send.next = endSeq ∧
      sent.incarnation.send.max = endSeq ∧ sent.incarnation.send.una = sendSeq ∧
      sent.incarnation.state = .Established ∧ sent.flight = row.flight ∧ sent.send_buffer = tx ∧
      sent.incarnation.ack_owed = false ∧ sent.incarnation.last_send = 0#u64 ∧
      sent.incarnation.timers.ack = seq.FAR ∧ sent.incarnation.timers.persist = seq.FAR ∧
      conn.Conn.unsent bRef bMut eRef eMut sent = ok 0#u64 ∧
      sent.incarnation.timers.retransmit =
        (if row.incarnation.ecn.timer_hold then seq.FAR else rtoMs row) ∧
      sent.owes = decide (endSeq = row.incarnation.send.iss) ∧
      (0#u64 < row.incarnation.timers.time_wait → 0#u64 < row.incarnation.timers.idle →
        0#u64 < row.incarnation.timers.wake → 0#u64 < rtoMs row → 0#u64 < sent.incarnation.timers.wake) ∧
      LoopbackTcpEchoSentPreserved row sent := by
  let queued := { row with owes := true, send_buffer := tx }
  let cleared : LoopbackTcpRow := { queued with incarnation.wait_v6 := 0#u128 }
  let plan : output.Plan := { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }
  let built : output.Built := { plan := plan, header := 20#usize, window := window }
  have val6 : (6#u64).val = 6 := rfl
  have sendBound := est.seqBound
  obtain ⟨endSeq, endRun, endVal⟩ := Library.ok_of_spec
    (U64.add_spec (x := sendSeq) (y := 6#u64) (by rw [U64.max_eq, val6]; rw [seq.LIMIT_val] at sendBound; omega))
  have endVal : endSeq.val = sendSeq.val + 6 := endVal.trans (by rw [val6])
  have endGt : sendSeq < endSeq := by change sendSeq.val < endSeq.val; omega
  have endNe : endSeq ≠ sendSeq := ne_of_gt endGt
  have openNext : queued.incarnation.send.next = sendSeq := est.sendNext
  have openMax : queued.incarnation.send.max = sendSeq := est.sendMax
  have openUna : queued.incarnation.send.una = sendSeq := est.sendUna
  let karn := sentKarnValue cleared sendSeq endSeq queued.incarnation.send.max 0#u64
  have karnFields : karn = cleared ∨ karn =
      { cleared with incarnation := { cleared.incarnation with
        karn := { seq := endSeq, sent_at := 0#u64, active := true } } } := by
    unfold karn sentKarnValue
    rw [openMax, ite_eq_right (lt_irrefl _)]
    split <;> simp
  have karnInc : karn.incarnation = { cleared.incarnation with karn := karn.incarnation.karn } := by
    rcases karnFields with eq | eq <;> rw [eq]
  have karnFlight : karn.flight = row.flight := by rcases karnFields with eq | eq <;> rw [eq]
  have karnBuffer : karn.send_buffer = tx := by rcases karnFields with eq | eq <;> rw [eq]
  have karnMax : karn.incarnation.send.max = sendSeq := by rw [karnInc]; exact openMax
  have karnNext : karn.incarnation.send.next = sendSeq := by rw [karnInc]; exact openNext
  have karnUna : karn.incarnation.send.una = sendSeq := by rw [karnInc]; exact openUna
  have karnRecvNext : karn.incarnation.recv.next = recvNext := by rw [karnInc]; exact est.recvNextEq
  have karnRecvEdge : karn.incarnation.recv.edge = row.incarnation.recv.edge := by rw [karnInc]
  have nextSent : sentNextSeq karn plan endSeq = endSeq := by
    unfold sentNextSeq
    rw [karnNext]
    simp [plan, endGt, endNe]
  have maxSent : sentMaxSeq karn endSeq = endSeq := by
    unfold sentMaxSeq
    rw [karnMax, ite_eq_left endGt]
  let pre := sentPreOffered karn plan endSeq queued.flight
  have preNext : pre.incarnation.send.next = endSeq := nextSent
  have preMax : pre.incarnation.send.max = endSeq := maxSent
  have preUna : pre.incarnation.send.una = sendSeq := karnUna
  let advertised := UScalar.cast .U64 window
  have advertisedVal : advertised.val = window.val := by
    unfold advertised
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (lt_trans window.hBounds (by decide))
  have shift : core.convert.num.FromU64U16.from window <<< pre.incarnation.agreed.receive_shift =
      ok advertised := by
    have scale : pre.incarnation.agreed.receive_shift = 0#u8 := by
      change karn.incarnation.agreed.receive_shift = 0#u8
      rw [karnInc]
      exact est.receiveShift
    have cast : core.convert.num.FromU64U16.from window = advertised := rfl
    rw [cast, scale]
    obtain ⟨v, run, val, _⟩ := Library.ok_of_spec
      (UScalar.ShiftLeft_spec advertised 0#u8 (UScalar.size .U64) (by decide) rfl)
    rwa [show v = advertised from UScalar.eq_of_val_eq (by
      have zero : (0#u8 : U8).val = 0 := rfl
      rw [val, zero, Nat.shiftLeft_zero]
      have size : UScalar.size .U64 = 2 ^ 64 := by simp only [UScalar.size, UScalarTy.numBits]
      rw [size]
      exact Nat.mod_eq_of_lt advertised.hBounds)] at run
  have receiveEdge : pre.incarnation.recv.next + advertised = ok pre.incarnation.recv.edge := by
    change karn.incarnation.recv.next + advertised = ok karn.incarnation.recv.edge
    rw [karnRecvNext, karnRecvEdge]
    have edge := est.recvEdge
    have edgeMax := row.incarnation.recv.edge.hBounds
    obtain ⟨result, run, val⟩ := Library.ok_of_spec
      (U64.add_spec (x := recvNext) (y := advertised) (by
        change row.incarnation.recv.edge.val < 2 ^ UScalarTy.U64.numBits at edgeMax
        rw [U64.max_eq, advertisedVal]; simp only [UScalarTy.numBits] at edgeMax; omega))
    rwa [show result = row.incarnation.recv.edge from UScalar.eq_of_val_eq (by rw [val, edge, advertisedVal])] at run
  have offered : arrive.Conn.offered bRef bMut eRef eMut pre window = ok pre := by
    have maxEdge : seq.max64 pre.incarnation.recv.edge pre.incarnation.recv.edge =
        ok pre.incarnation.recv.edge := by rw [max64_eq]; simp [greater]
    have eq : { pre with incarnation := { pre.incarnation with
        recv := { pre.incarnation.recv with edge := pre.incarnation.recv.edge } } } = pre := by
      have recvEq : { pre.incarnation.recv with edge := pre.incarnation.recv.edge } =
          pre.incarnation.recv := by cases pre.incarnation.recv; rfl
      rw [recvEq]
    have native := (offered_effect bRef bMut eRef eMut pre window _).2
      (.offered shift receiveEdge maxEdge)
    rwa [eq] at native
  let largest := greater pre.incarnation.send_cold.largest_flight_segment 6#u64
  let rto := rtoMs pre
  let largestRow := sentWithLargest pre largest
  let iwSent := if (pre.incarnation.cold_mask &&& sentColdPayloadMask) = 0#u8 then
      pre.incarnation.send_cold.iw_sent
    else core.num.U64.saturating_add pre.incarnation.send_cold.iw_sent 1#u64
  have mask : pre.incarnation.cold_mask = row.incarnation.cold_mask := by
    change karn.incarnation.cold_mask = row.incarnation.cold_mask
    rw [karnInc]
  have positive : (6#u64 : U64) > 0#u64 := by decide
  have existsRtx : ∃ limSent limCredit,
      let payloadRow := sentColdBaseRow largestRow limSent limCredit iwSent
      let mid := sentTextRow payloadRow 0#u64
      let midChanged := sentTextTimerChanged payloadRow (sentAckTimerChanged karn false)
      let sent6 := sentArmRow queued pre mid plan endSeq 0#u64 rto midChanged
      let changed := (sentArmFields queued pre mid plan endSeq 0#u64 rto midChanged).timerChanged
      SentRetransRun bRef bMut eRef eMut queued pre plan endSeq 0#u64
        (sentAckTimerChanged karn false) sent6 changed := by
    by_cases warm : pre.incarnation.cold_mask &&& sentColdPayloadMask = 0#u8
    · refine ⟨largestRow.incarnation.send_cold.limited_sent,
        largestRow.incarnation.send_cold.limited_credit, ?_⟩
      dsimp only
      have same : sentColdBaseRow largestRow largestRow.incarnation.send_cold.limited_sent
          largestRow.incarnation.send_cold.limited_credit iwSent = largestRow := by
        unfold iwSent
        rw [ite_eq_left warm]
      rw [same]
      exact .text_hot positive (rto_ms_eq bRef bMut eRef eMut pre) (max64_eq _ _) warm
    · obtain ⟨iw, txClear, ready, issLt⟩ := initial (by rwa [mask] at warm)
      have issEq : largestRow.incarnation.send.iss = row.incarnation.send.iss := by
        change karn.incarnation.send.iss = row.incarnation.send.iss
        rw [karnInc]
      have credit : seq.sub0 queued.incarnation.send.max largestRow.incarnation.send.una = ok 0#u64 := by
        change seq.sub0 queued.incarnation.send.max pre.incarnation.send.una = ok 0#u64
        rw [openMax, preUna, TcpEffect.sub0_eq]
        apply congrArg Result.ok
        apply UScalar.eq_of_val_eq
        rw [Library.u64_saturating_sub_val, Nat.sub_self]
        rfl
      have countedEx : ∃ counted, sentColdCounted bRef bMut eRef eMut largestRow = ok counted := by
        unfold sentColdCounted
        by_cases hcred : largestRow.incarnation.send_cold.limited_credit > 0#u8
        · rw [ite_eq_left hcred, initial_segments_sent_eq]
          have segEx : ∃ segments,
              (if sendableSingleIwSeg largestRow then ok 1#u64 else
                congestion.initial_window_segments largestRow.incarnation.congestion.mss) = ok segments := by
            by_cases hsingle : sendableSingleIwSeg largestRow = true
            · exact ⟨1#u64, ite_eq_left hsingle⟩
            · rw [ite_eq_right hsingle]
              unfold congestion.initial_window_segments
              split
              · exact ⟨2#u64, rfl⟩
              · split
                · exact ⟨3#u64, rfl⟩
                · exact ⟨4#u64, rfl⟩
          obtain ⟨segments, segRun⟩ := segEx
          obtain ⟨iss1, issRun, _⟩ := Library.ok_of_spec
            (U64.add_spec (x := largestRow.incarnation.send.iss) (y := 1#u64) (by
              rw [issEq, U64.max_eq]; rw [U64.max_eq] at issLt
              have h1 : (1#u64).val = 1 := rfl
              omega))
          exact ⟨sendableIwCapGuard largestRow iss1 segments, by
            rw [segRun, Std.bind_ok, issRun, Std.bind_ok]⟩
        · exact ⟨false, ite_eq_right hcred⟩
      obtain ⟨counted, countedRun⟩ := countedEx
      have iwValue : sentColdIwSent largestRow plan queued.incarnation.send.max endSeq = iwSent := by
        unfold sentColdIwSent iwSent
        rw [openMax, ite_eq_right warm]
        simp [plan, positive, endGt]
        rfl
      have largestMask : largestRow.incarnation.cold_mask = row.incarnation.cold_mask := mask
      cases hguard : sentColdLimitedGuard largestRow plan queued.incarnation.send.max 0#u64 counted with
      | false =>
        refine ⟨largestRow.incarnation.send_cold.limited_sent,
          largestRow.incarnation.send_cold.limited_credit, ?_⟩
        dsimp only
        have limited : SentColdLimitedRun bRef bMut eRef eMut largestRow plan queued.incarnation.send.max
            (largestRow.incarnation.send_cold.limited_sent, largestRow.incarnation.send_cold.limited_credit) :=
          .kept countedRun credit hguard
        have updateRun : SentColdRun bRef bMut eRef eMut largestRow plan queued.incarnation.send.max endSeq 0#u64
            (sentColdBaseRow largestRow largestRow.incarnation.send_cold.limited_sent
              largestRow.incarnation.send_cold.limited_credit iwSent) := by
          rw [← iwValue]
          exact .iw_only limited (by rwa [largestMask]) (by rwa [largestMask])
        exact .text_cold positive (rto_ms_eq bRef bMut eRef eMut pre) (max64_eq _ _) warm
          ((sent_cold_effect bRef bMut eRef eMut _ _ _ _ _ _).2 updateRun)
      | true =>
        have guardPos : ∀ (r : LoopbackTcpRow) (p : output.Plan) (m f : U64) (c : Bool),
            sentColdLimitedGuard r p m f c = true → (0#u8 : U8) < r.incarnation.send_cold.limited_credit := by
          intro r p m f c hg
          unfold sentColdLimitedGuard at hg
          have h1 := (Bool.and_eq_true _ _).mp hg
          have h2 := (Bool.and_eq_true _ _).mp h1.1
          have h3 := (Bool.and_eq_true _ _).mp h2.1
          exact of_decide_eq_true h3.1
        have hposCredit := guardPos largestRow plan queued.incarnation.send.max 0#u64 counted hguard
        obtain ⟨nextCredit, subRun, _⟩ := Library.ok_of_spec
          (U8.sub_spec (x := largestRow.incarnation.send_cold.limited_credit) (y := 1#u8) (by
            change 0 < largestRow.incarnation.send_cold.limited_credit.val at hposCredit
            have h1 : (1#u8).val = 1 := rfl
            omega))
        refine ⟨core.num.U64.saturating_add largestRow.incarnation.send_cold.limited_sent plan.text,
          nextCredit, ?_⟩
        dsimp only
        have limited : SentColdLimitedRun bRef bMut eRef eMut largestRow plan queued.incarnation.send.max
            (core.num.U64.saturating_add largestRow.incarnation.send_cold.limited_sent plan.text,
              nextCredit) :=
          .taken countedRun credit hguard subRun
        have updateRun : SentColdRun bRef bMut eRef eMut largestRow plan queued.incarnation.send.max endSeq 0#u64
            (sentColdBaseRow largestRow
              (core.num.U64.saturating_add largestRow.incarnation.send_cold.limited_sent plan.text)
              nextCredit iwSent) := by
          rw [← iwValue]
          exact .iw_only limited (by rwa [largestMask]) (by rwa [largestMask])
        exact .text_cold positive (rto_ms_eq bRef bMut eRef eMut pre) (max64_eq _ _) warm
          ((sent_cold_effect bRef bMut eRef eMut _ _ _ _ _ _).2 updateRun)
  obtain ⟨limSent, limCredit, nativeRtx⟩ := existsRtx
  let payloadRow := sentColdBaseRow largestRow limSent limCredit iwSent
  let mid := sentTextRow payloadRow 0#u64
  let midChanged := sentTextTimerChanged payloadRow (sentAckTimerChanged karn false)
  let sent6 := sentArmRow queued pre mid plan endSeq 0#u64 rto midChanged
  let changed := (sentArmFields queued pre mid plan endSeq 0#u64 rto midChanged).timerChanged
  have unsentOf (reached : LoopbackTcpRow) (n : reached.incarnation.send.next = endSeq)
      (u : reached.incarnation.send.una = sendSeq) (b : reached.send_buffer.len = 6#usize) :
      conn.Conn.unsent bRef bMut eRef eMut reached = ok 0#u64 := by
    unfold conn.Conn.unsent
    have delta : core.num.U64.saturating_sub endSeq sendSeq = 6#u64 :=
      UScalar.eq_of_val_eq (by rw [Library.u64_saturating_sub_val, endVal, val6]; omega)
    have cast : UScalar.cast .U64 (6#usize : Usize) = 6#u64 :=
      UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; decide)
    have zero : core.num.U64.saturating_sub 6#u64 6#u64 = 0#u64 :=
      UScalar.eq_of_val_eq (by rw [Library.u64_saturating_sub_val, Nat.sub_self]; rfl)
    rw [n, u, b, TcpEffect.sub0_eq, Std.bind_ok, cast, lift, Std.bind_ok, TcpEffect.sub0_eq, delta, zero]
  have noUnsent : conn.Conn.unsent bRef bMut eRef eMut sent6 = ok 0#u64 :=
    unsentOf sent6 preNext preUna (by change karn.send_buffer.len = _; rw [karnBuffer, len])
  have noPersist : sentNeedsPersistArm sent6 0#u64 = false := by
    refine sentNeedsPersistArm_of_done (finUnsent_none _ ?_)
    change karn.incarnation.send.fin = _
    rw [karnInc]
    exact est.sendFin
  let sent8 := { sent6 with incarnation := { sent6.incarnation with
    timers := { sent6.incarnation.timers with persist := sentPersistNoArm sent6 0#u64 } } }
  let changed3 := sentPersistNoArmChanged sent6 0#u64 changed
  let settled := { sent8 with incarnation := { sent8.incarnation with
    timers := { sent8.incarnation.timers with wake := wakeOf sent8.incarnation.timers } } }
  let sent9 := if changed3 then settled else sent8
  have settleRun : SentSettleRun sent8 changed3 sent9 := by
    by_cases same : changed3 = true
    · have outcome : sent9 = settled := by change (if changed3 = true then settled else sent8) = _; rw [ite_eq_left same]
      rw [outcome]
      exact .settle same (settle_eq _)
    · have falseChanged : changed3 = false := Bool.eq_false_of_not_eq_true same
      have outcome : sent9 = sent8 := by change (if changed3 = true then settled else sent8) = _; rw [ite_eq_right same]
      rw [outcome]
      exact .unchanged falseChanged
  have nativeTail : SentTailRun bRef bMut eRef eMut sent6 0#u64 false changed (sentFinalRow sent9 false) :=
    .mk noUnsent (.no_arm noPersist) (.off rfl) settleRun (.no_unsent (by decide))
  have noSynFin : sentSynFin plan = 0#u8 := by unfold sentSynFin; dsimp only [plan]; unfold arrive.SYN arrive.FIN arrive.ACK arrive.PSH; decide
  have ackRun : SentAckRun bRef bMut eRef eMut karn plan window endSeq
      queued.incarnation.send.max queued.flight false pre (sentAckTimerChanged karn false) := by
    refine .ack ?_ ?_ offered
    · dsimp only [plan]
      unfold arrive.ACK arrive.PSH
      decide
    · rw [noSynFin]
      unfold arrive.SYN
      decide
  have repairRun : SentRepairRun eRef eMut queued plan queued.flight := by
    apply SentRepairRun.skip
    intro h
    have older : plan.seq < queued.incarnation.send.max := h.1
    rw [openMax] at older
    exact lt_irrefl sendSeq older
  have flightRun : SentFlightRecordRun eRef eMut queued karn plan endSeq endSeq queued.flight := by
    have same : karn.flight = queued.flight := karnFlight
    rw [← same]
    exact .small_text (by rw [karnMax]; exact endGt) (by change ¬ (6#u64 : U64) > 16#u64; decide)
  have sentRun : output.Conn.sent bRef bMut eRef eMut queued built 0#u64 =
      ok (sentFinalRow sent9 false) := by
    apply (sent_effect bRef bMut eRef eMut queued built 0#u64 _).2
    refine .mk (f0 := queued.flight) (f1 := queued.flight) (self1 := cleared) (self2 := cleared)
      (self3 := cleared) (self4 := karn) (self5 := pre) (self6 := sent6) (self7 := sent6)
      (dataEnd := endSeq) (endSeq := endSeq) (idle := false) (timerChanged1 := sentAckTimerChanged karn false)
      (timerChanged2 := changed)
      repairRun (.no_resend est.resend) ?_ (.plain noSynFin endRun)
      (.karn endNe (sent_karn_eq bRef bMut eRef eMut cleared sendSeq endSeq queued.incarnation.send.max 0#u64))
      flightRun ackRun nativeRtx (.skip (.inl noSynFin)) nativeTail
    refine .off ?_
    unfold alive.Conn.idle_on
    have h : queued.incarnation.idle = .Off := est.idle
    rw [h]
  refine ⟨endSeq, sentFinalRow sent9 false, sentRun, endVal, ?_⟩
  have ackFar : sent6.incarnation.timers.ack = seq.FAR := rfl
  have sent6Persist : sent6.incarnation.timers.persist = seq.FAR := by
    change sentTextPersist (sentWithLargest pre largest) = _
    have old : (sentWithLargest pre largest).incarnation.timers.persist = seq.FAR := by
      change karn.incarnation.timers.persist = _
      rw [karnInc]
      exact est.persistFar
    unfold sentTextPersist
    rw [old]
    simp
  have persistFar : sentPersistNoArm sent6 0#u64 = seq.FAR := by
    simp [sentPersistNoArm, sent6Persist]
  have fields : ∀ s : LoopbackTcpRow,
      s.incarnation.send = pre.incarnation.send →
      s.incarnation.state = pre.incarnation.state →
      s.incarnation.ack_owed = false → s.incarnation.last_send = 0#u64 →
      s.incarnation.timers.ack = seq.FAR → s.incarnation.timers.persist = seq.FAR →
      s.flight = row.flight → s.send_buffer = tx →
      s.incarnation.send.next = endSeq ∧ s.incarnation.send.max = endSeq ∧
      s.incarnation.send.una = sendSeq ∧ s.incarnation.state = .Established ∧
      s.flight = row.flight ∧ s.send_buffer = tx ∧ s.incarnation.ack_owed = false ∧
      s.incarnation.last_send = 0#u64 ∧ s.incarnation.timers.ack = seq.FAR ∧
      s.incarnation.timers.persist = seq.FAR ∧ conn.Conn.unsent bRef bMut eRef eMut s = ok 0#u64 := by
    intro s send state owes last ack persist flight buffer
    have eqState : pre.incarnation.state = .Established := by
      change karn.incarnation.state = _
      rw [karnInc]
      exact est.state
    refine ⟨by rw [send]; exact preNext, by rw [send]; exact preMax,
      by rw [send]; exact preUna, state.trans eqState, flight, buffer, owes, last, ack, persist, ?_⟩
    exact unsentOf s (by rw [send]; exact preNext) (by rw [send]; exact preUna)
      (by rw [buffer, len])
  have beforeRetransmit : pre.incarnation.timers.retransmit = seq.FAR := by
    change karn.incarnation.timers.retransmit = _
    rw [karnInc]
    exact est.retransFar
  have preHold : mid.incarnation.ecn.timer_hold = row.incarnation.ecn.timer_hold := by
    change karn.incarnation.ecn.timer_hold = _
    rw [karnInc]
  have firstHandoff : mid.incarnation.retrans.first_handoff = row.incarnation.retrans.first_handoff := by
    change karn.incarnation.retrans.first_handoff = _
    rw [karnInc]
  have rtoSame : rto = rtoMs row := by
    unfold rto rtoMs
    have old : pre.incarnation.rtt = row.incarnation.rtt := by
      change karn.incarnation.rtt = _
      rw [karnInc]
    rw [old]
  have rtoLe : ¬ rto > seq.FAR := by
    intro gt
    have val := rtoMs_val pre
    change seq.FAR.val < (rtoMs pre).val at gt
    rw [val] at gt
    exact not_lt_of_ge (Nat.min_le_right _ _) gt
  have sameTime : core.num.U64.saturating_add 0#u64 rto = rto := by
    apply UScalar.eq_of_val_eq
    rw [Library.u64_saturating_add_val]
    have zero : (0#u64).val = 0 := rfl
    rw [zero, Nat.zero_add, Nat.min_eq_right]
    have bound := rto.hBounds
    change rto.val < 2 ^ UScalarTy.U64.numBits at bound
    simp only [UScalarTy.numBits] at bound
    rw [U64.max_eq]
    omega
  have retransTimer : sent6.incarnation.timers.retransmit =
      (if row.incarnation.ecn.timer_hold then seq.FAR else rtoMs row) := by
    change (sentArmFields queued pre mid plan endSeq 0#u64 rto midChanged).retransAt = _
    have sameTimeRow : core.num.U64.saturating_add 0#u64 (rtoMs row) = rtoMs row := rtoSame ▸ sameTime
    have rtoLeRow : ¬ seq.FAR.val < (rtoMs row).val := rtoSame ▸ rtoLe
    unfold sentArmFields
    dsimp only [plan]
    rw [beforeRetransmit, openMax, preUna, firstHandoff, preHold]
    cases row.incarnation.retrans.first_handoff <;>
      cases row.incarnation.ecn.timer_hold <;>
      simp [endNe, sameTimeRow, rtoLeRow, rtoSame]
  have sent9Fields : sent9.incarnation.send = pre.incarnation.send ∧
      sent9.incarnation.state = pre.incarnation.state ∧ sent9.incarnation.ack_owed = false ∧
      sent9.incarnation.last_send = 0#u64 ∧ sent9.incarnation.timers.ack = seq.FAR ∧
      sent9.incarnation.timers.persist = seq.FAR ∧ sent9.flight = row.flight ∧ sent9.send_buffer = tx ∧
      sent9.incarnation.timers.retransmit = sent6.incarnation.timers.retransmit := by
    dsimp only [sent9]
    split <;> exact ⟨rfl, rfl, rfl, rfl, ackFar, persistFar, rfl, karnBuffer, rfl⟩
  obtain ⟨send9, state9, ackOwed9, last9, ack9, persist9, flight9, buffer9, retrans9⟩ := sent9Fields
  have controls : sent9.incarnation.resend = .No ∧ sent9.incarnation.keep_alive_owed = .No ∧
      sent9.reset = .None ∧ sent9.incarnation.send.fin = .None ∧
      sent9.incarnation.send.iss = row.incarnation.send.iss ∧ sent9.owes = true := by
    have karnControls : karn.incarnation.resend = .No ∧ karn.incarnation.keep_alive_owed = .No ∧
        karn.reset = .None ∧ karn.incarnation.send.fin = .None ∧
        karn.incarnation.send.iss = row.incarnation.send.iss ∧ karn.owes = true := by
      rcases karnFields with eq | eq <;> rw [eq] <;>
        exact ⟨est.resend, est.keepAliveOwed, est.reset, est.sendFin, rfl, rfl⟩
    dsimp only [sent9]
    split <;> exact karnControls
  obtain ⟨resend, keepAlive, reset, fin, iss, owesTrue⟩ := controls
  have retry : sent9.flight.retry_end = 0#u64 := by rw [flight9, est.noPathRetry]
  have next9 : sent9.incarnation.send.next = endSeq := by rw [send9]; exact preNext
  have clears : sentClearsOwes sent9 false = decide (endSeq ≠ row.incarnation.send.iss) := by
    unfold sentClearsOwes finUnsent
    by_cases hit : endSeq = row.incarnation.send.iss
    · simp [ackOwed9, retry, resend, keepAlive, reset, fin, iss, next9, hit]
    · simp [ackOwed9, retry, resend, keepAlive, reset, fin, iss, next9, hit]
  have owed : (sentFinalRow sent9 false).owes = decide (endSeq = row.incarnation.send.iss) := by
    unfold sentFinalRow
    rw [clears]
    by_cases endsAtIss : endSeq = row.incarnation.send.iss
    · simp [endsAtIss, owesTrue]
    · simp [endsAtIss]
  have common :
      (sentFinalRow sent9 false).incarnation.send.next = endSeq ∧
      (sentFinalRow sent9 false).incarnation.send.max = endSeq ∧
      (sentFinalRow sent9 false).incarnation.send.una = sendSeq ∧
      (sentFinalRow sent9 false).incarnation.state = .Established ∧
      (sentFinalRow sent9 false).flight = row.flight ∧ (sentFinalRow sent9 false).send_buffer = tx ∧
      (sentFinalRow sent9 false).incarnation.ack_owed = false ∧
      (sentFinalRow sent9 false).incarnation.last_send = 0#u64 ∧
      (sentFinalRow sent9 false).incarnation.timers.ack = seq.FAR ∧
      (sentFinalRow sent9 false).incarnation.timers.persist = seq.FAR ∧
      conn.Conn.unsent bRef bMut eRef eMut (sentFinalRow sent9 false) = ok 0#u64 := by
    unfold sentFinalRow
    split <;> exact fields _ send9 state9 ackOwed9 last9 ack9 persist9 flight9 buffer9
  have sentRetrans : (sentFinalRow sent9 false).incarnation.timers.retransmit =
      (if row.incarnation.ecn.timer_hold then seq.FAR else rtoMs row) := by
    unfold sentFinalRow
    split <;> exact retrans9.trans retransTimer
  obtain ⟨next, max, una, state, flight, buffer, ackOwed, last, ack, persist, unsent⟩ := common
  have reachedWake (timeWait : 0#u64 < row.incarnation.timers.time_wait)
      (idle : 0#u64 < row.incarnation.timers.idle)
      (wake : 0#u64 < row.incarnation.timers.wake) (rtoPositive : 0#u64 < rtoMs row) :
      0#u64 < (sentFinalRow sent9 false).incarnation.timers.wake := by
    have timeWait8 : sent8.incarnation.timers.time_wait = row.incarnation.timers.time_wait := by
      change karn.incarnation.timers.time_wait = _
      rw [karnInc]
    have idle8 : sent8.incarnation.timers.idle = row.incarnation.timers.idle := by
      change karn.incarnation.timers.idle = _
      rw [karnInc]
    have wake8 : sent8.incarnation.timers.wake = row.incarnation.timers.wake := by
      change karn.incarnation.timers.wake = _
      rw [karnInc]
    have farPositive : (0 : Nat) < seq.FAR.val := by rw [seq.FAR_val]; decide
    have retransmit8 : 0#u64 < sent8.incarnation.timers.retransmit := by
      change 0#u64 < sent6.incarnation.timers.retransmit
      rw [retransTimer]
      split
      · exact farPositive
      · exact rtoPositive
    have settledWake : 0#u64 < settled.incarnation.timers.wake := by
      change 0 < (wakeOf sent8.incarnation.timers).val
      rw [wakeOf_val, timeWait8, idle8]
      have ack8 : sent8.incarnation.timers.ack = seq.FAR := ackFar
      have persist8 : sent8.incarnation.timers.persist = seq.FAR := persistFar
      rw [ack8, persist8]
      change 0 < sent8.incarnation.timers.retransmit.val at retransmit8
      change 0 < row.incarnation.timers.time_wait.val at timeWait
      change 0 < row.incarnation.timers.idle.val at idle
      omega
    have wake9 : 0#u64 < sent9.incarnation.timers.wake := by
      dsimp only [sent9]
      split
      · exact settledWake
      · rwa [wake8]
    unfold sentFinalRow
    split <;> exact wake9
  have karnPreserved : LoopbackTcpEchoSentPreserved row karn := by
    rcases karnFields with eq | eq <;> rw [eq] <;>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun sound => sound⟩
  have preserved := echo_sent_preserved_after row queued karn plan endSeq limSent limCredit karnPreserved
  exact ⟨next, max, una, state, flight, buffer, ackOwed, last, ack, persist, unsent, sentRetrans, owed,
    reachedWake, preserved⟩

/-- Native sequence, timer and positive wake readbacks for the advertised window. -/
theorem loopback_echo_six_bytes_sent_window_and_wake
    {row : LoopbackTcpRow} {sendSeq recvNext : U64}
    (window : U16) (est : LoopbackTcpEchoSentFields row sendSeq recvNext window)
    (initial : (row.incarnation.cold_mask &&& sentColdPayloadMask) ≠ 0#u8 →
      (row.incarnation.cold_mask &&& conn.COLD_IW) ≠ 0#u8 ∧
      (row.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8 ∧
      row.incarnation.congestion.cwnd ≥ 1460#u64 ∧
      row.incarnation.send.iss.val < U64.max)
    (tx : ring.Ring (alloc.vec.Vec U8)) (len : tx.len = 6#usize) :
    let queued := { row with owes := true, send_buffer := tx }
    let plan : output.Plan := { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }
    let built : output.Built := { plan := plan, header := 20#usize, window := window }
    ∃ endSeq sent,
      output.Conn.sent bRef bMut eRef eMut queued built 0#u64 = ok sent ∧
      endSeq.val = sendSeq.val + 6 ∧ sent.incarnation.send.next = endSeq ∧
      sent.incarnation.send.max = endSeq ∧ sent.incarnation.send.una = sendSeq ∧
      sent.incarnation.state = .Established ∧ sent.flight = row.flight ∧ sent.send_buffer = tx ∧
      sent.incarnation.ack_owed = false ∧ sent.incarnation.last_send = 0#u64 ∧
      sent.incarnation.timers.ack = seq.FAR ∧ sent.incarnation.timers.persist = seq.FAR ∧
      conn.Conn.unsent bRef bMut eRef eMut sent = ok 0#u64 ∧
      sent.incarnation.timers.retransmit =
        (if row.incarnation.ecn.timer_hold then seq.FAR else rtoMs row) ∧
      sent.owes = decide (endSeq = row.incarnation.send.iss) ∧
      (0#u64 < row.incarnation.timers.time_wait → 0#u64 < row.incarnation.timers.idle →
        0#u64 < row.incarnation.timers.wake → 0#u64 < rtoMs row → 0#u64 < sent.incarnation.timers.wake) := by
  obtain ⟨endSeq, sent, run, endVal, next, max, una, state, table, ring, ackOwed, last,
    ack, persist, unsent, retrans, owes, wake, _⟩ :=
    loopback_echo_six_bytes_sent_window_readback window est initial tx len
  exact ⟨endSeq, sent, run, endVal, next, max, una, state, table, ring, ackOwed, last,
    ack, persist, unsent, retrans, owes, wake⟩

/-- Native sequence and timer readback for the advertised window. -/
theorem loopback_echo_six_bytes_sent_window
    {row : LoopbackTcpRow} {sendSeq recvNext : U64}
    (window : U16) (est : LoopbackTcpEchoSentFields row sendSeq recvNext window)
    (initial : (row.incarnation.cold_mask &&& sentColdPayloadMask) ≠ 0#u8 →
      (row.incarnation.cold_mask &&& conn.COLD_IW) ≠ 0#u8 ∧
      (row.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8 ∧
      row.incarnation.congestion.cwnd ≥ 1460#u64 ∧
      row.incarnation.send.iss.val < U64.max)
    (tx : ring.Ring (alloc.vec.Vec U8)) (len : tx.len = 6#usize) :
    let queued := { row with owes := true, send_buffer := tx }
    let plan : output.Plan := { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }
    let built : output.Built := { plan := plan, header := 20#usize, window := window }
    ∃ endSeq sent,
      output.Conn.sent bRef bMut eRef eMut queued built 0#u64 = ok sent ∧
      endSeq.val = sendSeq.val + 6 ∧ sent.incarnation.send.next = endSeq ∧
      sent.incarnation.send.max = endSeq ∧ sent.incarnation.send.una = sendSeq ∧
      sent.incarnation.state = .Established ∧ sent.flight = row.flight ∧ sent.send_buffer = tx ∧
      sent.incarnation.ack_owed = false ∧ sent.incarnation.last_send = 0#u64 ∧
      sent.incarnation.timers.ack = seq.FAR ∧ sent.incarnation.timers.persist = seq.FAR ∧
      conn.Conn.unsent bRef bMut eRef eMut sent = ok 0#u64 ∧
      sent.incarnation.timers.retransmit =
        (if row.incarnation.ecn.timer_hold then seq.FAR else rtoMs row) ∧
      sent.owes = decide (endSeq = row.incarnation.send.iss) := by
  obtain ⟨endSeq, sent, run, endVal, next, max, una, state, table, ring, ackOwed, last,
    ack, persist, unsent, retrans, owes, _⟩ :=
    loopback_echo_six_bytes_sent_window_and_wake window est initial tx len
  exact ⟨endSeq, sent, run, endVal, next, max, una, state, table, ring, ackOwed, last,
    ack, persist, unsent, retrans, owes⟩

/-- The original full receive-window specialization. -/
theorem loopback_echo_six_bytes_sent_exact
    {row : LoopbackTcpRow} {sendSeq recvNext : U64}
    (est : LoopbackTcpEchoSentFields row sendSeq recvNext)
    (initial : (row.incarnation.cold_mask &&& sentColdPayloadMask) ≠ 0#u8 →
      (row.incarnation.cold_mask &&& conn.COLD_IW) ≠ 0#u8 ∧
      (row.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8 ∧
      row.incarnation.congestion.cwnd ≥ 1460#u64 ∧
      row.incarnation.send.iss.val < U64.max)
    (tx : ring.Ring (alloc.vec.Vec U8)) (len : tx.len = 6#usize) :
    let queued := { row with owes := true, send_buffer := tx }
    let plan : output.Plan := { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }
    let built : output.Built := { plan := plan, header := 20#usize, window := 8192#u16 }
    ∃ endSeq sent,
      output.Conn.sent bRef bMut eRef eMut queued built 0#u64 = ok sent ∧
      endSeq.val = sendSeq.val + 6 ∧ sent.incarnation.send.next = endSeq ∧
      sent.incarnation.send.max = endSeq ∧ sent.incarnation.send.una = sendSeq ∧
      sent.incarnation.state = .Established ∧ sent.flight = row.flight ∧ sent.send_buffer = tx ∧
      sent.incarnation.ack_owed = false ∧ sent.incarnation.last_send = 0#u64 ∧
      sent.incarnation.timers.ack = seq.FAR ∧ sent.incarnation.timers.persist = seq.FAR ∧
      conn.Conn.unsent bRef bMut eRef eMut sent = ok 0#u64 ∧
      sent.incarnation.timers.retransmit =
        (if row.incarnation.ecn.timer_hold then seq.FAR else rtoMs row) ∧
      sent.owes = decide (endSeq = row.incarnation.send.iss) :=
  loopback_echo_six_bytes_sent_window 8192#u16 est initial tx len

/-- A fresh short send advances SND.NXT and SND.MAX by six. The native
small-text branch retains the flight table, and the payload stays queued until
acknowledgment. The reached row settles its post-send timers. -/
theorem loopback_echo_six_bytes_sent_with_timers
    {row : LoopbackTcpRow} {localPort remotePort : U16} {sendSeq recvNext : U64}
    (est : LoopbackTcpEstablishedRowFields row localPort remotePort sendSeq recvNext)
    (tx : ring.Ring (alloc.vec.Vec U8)) (len : tx.len = 6#usize) :
    let queued := { row with owes := true, send_buffer := tx }
    let plan : output.Plan := { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }
    let built : output.Built := { plan := plan, header := 20#usize, window := 8192#u16 }
    ∃ endSeq sent,
      output.Conn.sent bRef bMut eRef eMut queued built 0#u64 = ok sent ∧
      endSeq.val = sendSeq.val + 6 ∧ sent.incarnation.send.next = endSeq ∧
      sent.incarnation.send.max = endSeq ∧ sent.incarnation.send.una = sendSeq ∧
      sent.incarnation.state = .Established ∧ sent.flight = row.flight ∧ sent.send_buffer = tx ∧
      sent.incarnation.ack_owed = false ∧ sent.incarnation.last_send = 0#u64 ∧
      sent.incarnation.timers.ack = seq.FAR ∧ sent.incarnation.timers.persist = seq.FAR ∧
      conn.Conn.unsent bRef bMut eRef eMut sent = ok 0#u64 ∧
      sent.incarnation.timers.retransmit =
        (if row.incarnation.ecn.timer_hold then seq.FAR else rtoMs row) ∧
      sent.owes = decide (endSeq = row.incarnation.send.iss) := by
  apply loopback_echo_six_bytes_sent_exact
    ⟨est.seqBound, est.sendNext, est.sendMax, est.sendUna, est.recvNextEq, est.recvEdge,
      est.receiveShift, est.resend, est.idle, est.timersIdle.2.1, est.timersIdle.1,
      est.state, est.keepAliveOwed, est.reset, est.sendFin, est.noPathRetry⟩ ?_ tx len
  intro cold
  rw [est.coldMask] at cold
  apply False.elim
  apply cold
  unfold sentColdPayloadMask
  rw [conn.COLD_TX_eq, conn.COLD_IW_eq, conn.COLD_LIMITED_eq]
  decide

/-- A fresh short send advances SND.NXT and SND.MAX by six. The native
small-text branch retains the flight table, and the payload stays queued until
acknowledgment. The reached row settles its post-send timers. -/
theorem loopback_echo_six_bytes_sent
    {row : LoopbackTcpRow} {localPort remotePort : U16} {sendSeq recvNext : U64}
    (est : LoopbackTcpEstablishedRowFields row localPort remotePort sendSeq recvNext)
    (tx : ring.Ring (alloc.vec.Vec U8)) (len : tx.len = 6#usize) :
    let queued := { row with owes := true, send_buffer := tx }
    let plan : output.Plan := { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }
    let built : output.Built := { plan := plan, header := 20#usize, window := 8192#u16 }
    ∃ endSeq sent,
      output.Conn.sent bRef bMut eRef eMut queued built 0#u64 = ok sent ∧
      endSeq.val = sendSeq.val + 6 ∧ sent.incarnation.send.next = endSeq ∧
      sent.incarnation.send.max = endSeq ∧ sent.incarnation.send.una = sendSeq ∧
      sent.incarnation.state = .Established ∧ sent.flight = row.flight ∧ sent.send_buffer = tx ∧
      sent.incarnation.ack_owed = false ∧ sent.incarnation.last_send = 0#u64 ∧
      sent.incarnation.timers.ack = seq.FAR ∧ sent.incarnation.timers.persist = seq.FAR ∧
      conn.Conn.unsent bRef bMut eRef eMut sent = ok 0#u64 := by
  obtain ⟨endSeq, sent, native, endVal, next, max, una, state, flight, buffer,
    owed, last, ack, persist, unsent, _, _⟩ := loopback_echo_six_bytes_sent_with_timers est tx len
  exact ⟨endSeq, sent, native, endVal, next, max, una, state, flight, buffer, owed, last, ack, persist, unsent⟩

#print axioms loopback_echo_six_bytes_sent_window_readback
#print axioms loopback_echo_six_bytes_sent_window_and_wake
#print axioms loopback_echo_six_bytes_sent_window
#print axioms loopback_echo_six_bytes_sent_exact
#print axioms loopback_echo_six_bytes_sent_with_timers
#print axioms loopback_echo_six_bytes_sent

end StackGlue.Poll
