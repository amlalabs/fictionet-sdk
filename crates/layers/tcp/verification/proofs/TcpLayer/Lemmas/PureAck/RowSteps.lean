import TcpLayer.Lemmas.Timers.WindowTaken
import TcpLayer.Lemmas.PureAck.RowStepsParts
import TcpLayer.Lemmas.PureAck.WellFormedFrame
import TcpLayer.Effect.Alive.ZwpAcked
import TcpLayer.Effect.Arrive.TakeWindow
import TcpLayer.Effect.Arrive.RecordWindow
import TcpLayer.Effect.Conn.Unsent
import TcpLayer.Lemmas.Arrive.UnaStepReceiveStorage
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveFinSpec
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaInnerTimerFrame.TotalWithTimer
import TcpLayer.Lemmas.Data.General.Predicted.Rxw.Keeps
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.Frame.Outer.ArriveConnAdvanceUnaInner
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec

/-! # The steps run on a well formed row, and give the row the statement names -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopCloseSpec
open Library (bind_ok_inv ok_inj)

set_option autoImplicit false

open TcpLayerPureAck.RowStepsParts

namespace TcpLayerPureAck

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

local notation "bR" => mem.coreconvertAsRefSelf_BufferSliceU8Inst
local notation "bM" => mem.coreconvertAsMutSelf_BufferSliceU8Inst
local notation "eR" => mem.coreconvertAsRefSelf_RunsSliceRunInst
local notation "eM" => mem.coreconvertAsMutSelf_RunsSliceRunInst

/-! ## The row after `take_window` -/

private theorem mask_of_open_window {y : conn.Conn Bf Rn} {w wl1 wl2 tk ed : U64} (mask : ColdMaskSound y)
    (open_ : w ≠ 0#u64) (o : Bool) :
    ColdMaskSound { y with
      owes := o, incarnation.send := { y.incarnation.send with
        window := w, wl1 := wl1, wl2 := wl2, taken := tk, edge := ed } } := by
  refine ⟨fun tx => mask.1 ?_, mask.2⟩
  have closed : (w == 0#u64) = false := beq_eq_false_iff_ne.mpr open_
  unfold coldTx at tx ⊢
  dsimp only [conn.Conn.send] at tx
  rw [closed, Bool.and_false, Bool.or_false] at tx
  simp only [Bool.or_eq_true] at tx ⊢
  tauto

/-- The row `take_window` left. `newer` is the code's test of the segment's age. -/
private structure Windowed (y : conn.Conn Bf Rn) (una ack scaled : U64) (z : conn.Conn Bf Rn) :
    Prop where
  shape : ∃ o w wl1 wl2 tk ed mask answered retrans timers, z = { y with
    owes := o
    incarnation.send := { y.incarnation.send with
      window := w, wl1 := wl1, wl2 := wl2, taken := tk, edge := ed }
    incarnation.cold_mask := mask, incarnation.probe_answered := answered
    incarnation.retrans := retrans, incarnation.timers := timers }
  waited : TimersTaken y z
  mask : ColdMaskSound z
  owes : y.flight.retry_end = 0#u64 → z.owes = y.owes
  newer : TcpEffect.updateWindowNewer y y.recv.next ack = true →
    z.send.window = scaled ∧ z.send.wl1 = y.recv.next ∧ z.send.wl2 = ack
  older : TcpEffect.updateWindowNewer y y.recv.next ack = false →
    z.send.window.val = y.send.window.val - (ack.val - una.val) ∧
      z.send.wl1 = y.send.wl1 ∧ z.send.wl2 = y.send.wl2

/-- After the row `z` took the window, `take_window` notes the time it closed, and `start_wait` moves the persist timer
alone. -/
private theorem Windowed.of_taken {y z : conn.Conn Bf Rn} {una ack scaled : U64}
    (shape : ∃ o w wl1 wl2 tk ed mask answered retrans, z = { y with
      owes := o
      incarnation.send := { y.incarnation.send with
        window := w, wl1 := wl1, wl2 := wl2, taken := tk, edge := ed }
      incarnation.cold_mask := mask, incarnation.probe_answered := answered
      incarnation.retrans := retrans })
    (mask : ColdMaskSound z) (owes : y.flight.retry_end = 0#u64 → z.owes = y.owes)
    (newer : TcpEffect.updateWindowNewer y y.recv.next ack = true →
      z.send.window = scaled ∧ z.send.wl1 = y.recv.next ∧ z.send.wl2 = ack)
    (older : TcpEffect.updateWindowNewer y y.recv.next ack = false →
      z.send.window.val = y.send.window.val - (ack.val - una.val) ∧
        z.send.wl1 = y.send.wl1 ∧ z.send.wl2 = y.send.wl2) :
    Windowed y una ack scaled (TcpEffect.waitedRow (TcpEffect.closedSince una ack y z)) := by
  obtain ⟨o, w, wl1, wl2, tk, ed, m, answered, retrans, rfl⟩ := shape
  exact ⟨⟨o, w, wl1, wl2, tk, ed, m, answered, _, _, rfl⟩, .of_closed rfl,
    ⟨mask.1, mask.2⟩, owes, newer, older⟩

private theorem windowing {y : conn.Conn Bf Rn} {una ack scaled : U64} (mask : ColdMaskSound y)
    (open_ : scaled ≠ 0#u64) (le : una.val ≤ ack.val) :
    ∃ z, arrive.Conn.take_window bR bM eR eM y y.incarnation.recv.next una ack scaled = ok z ∧
      Windowed y una ack scaled z := by
  have update := TcpEffect.record_window_eq bR bM eR eM y y.recv.next ack scaled
  obtain ⟨takes, shrinks⟩ := TcpLayerTopCloseArriveAckSpec.take_window_spec bR bM eR eM y _
    y.recv.next una ack scaled le update
  cases newer : TcpEffect.updateWindowNewer y y.recv.next ack with
  | true =>
    simp only [TcpEffect.recordWindow, newer, ↓reduceIte] at takes
    refine ⟨_, takes ⟨trivial, trivial⟩, .of_taken ⟨_, _, _, _, _, _, _, _, _, rfl⟩
      (mask_of_open_window mask open_ _) (fun none_ => ?_) (fun _ => ⟨rfl, rfl, rfl⟩)
      (fun no => absurd (newer.symm.trans no) (by decide))⟩
    simp only [none_, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ite_self]
  | false =>
    let e : U64 := TcpEffect.offeredEdge y ack scaled
    simp only [TcpEffect.recordWindow, newer, Bool.false_eq_true, ↓reduceIte] at shrinks
    obtain ⟨w, value, nonzero, zero⟩ := shrinks (fun same => by
      have yes : TcpEffect.updateWindowNewer y y.recv.next ack = true := by
        rw [TcpEffect.updateWindowNewer_iff]
        dsimp only
        rw [same.1, same.2]
        left
        omega
      exact absurd (newer.symm.trans yes) (by decide))
    by_cases left : w.val = 0
    · have run := zero left
      obtain ⟨z, zwp⟩ : ∃ z, alive.Conn.zwp_acked bR bM eR eM
          { y with incarnation.send := { y.incarnation.send with window := w, edge := e } } = ok z := by
        by_cases acked : y.incarnation.send.una.val ≤ y.incarnation.send.iss.val
        · obtain ⟨m, refresh⟩ := TcpLayerTier1.refresh_cold_mask_eq bR bM eR eM
            (TcpEffect.zwpAckedBeforeSyn
              { y with incarnation.send := { y.incarnation.send with window := w, edge := e } })
          exact ⟨_, (TcpEffect.zwp_acked_effect bR bM eR eM _ _).mpr (.beforeSyn acked refresh)⟩
        · obtain ⟨m, refresh⟩ := TcpLayerTier1.refresh_cold_mask_eq bR bM eR eM
            (TcpEffect.zwpAckedAfterSyn
              { y with incarnation.send := { y.incarnation.send with window := w, edge := e } })
          exact ⟨_, (TcpEffect.zwp_acked_effect bR bM eR eM _ _).mpr
            (.afterSyn (Nat.lt_of_not_le acked) refresh)⟩
      refine ⟨_, run z zwp, ?_⟩
      obtain ⟨answered, retrans, refresh⟩ : ∃ answered retrans, conn.Conn.refresh_cold_mask bR bM eR eM
          { y with
            incarnation.send := { y.incarnation.send with window := w, edge := e }
            incarnation.probe_answered := answered, incarnation.retrans := retrans } = ok z := by
        cases (TcpEffect.zwp_acked_effect bR bM eR eM _ _).mp zwp with
        | beforeSyn _ refresh => exact ⟨_, _, refresh⟩
        | afterSyn _ refresh =>
          rw [TcpEffect.zwpAckedAfterSyn_shut (UScalar.eq_of_val_eq left)] at refresh
          exact ⟨_, _, refresh⟩
      obtain ⟨m, again⟩ := TcpLayerTier1.refresh_cold_mask_eq bR bM eR eM _
      obtain rfl := ok_inj (again.symm.trans refresh)
      exact .of_taken ⟨_, _, _, _, _, _, _, _, _, rfl⟩
        (TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_sound _ _ _ _ _ _ refresh) (fun _ => rfl)
        (fun yes => absurd (newer.symm.trans yes) (by decide)) (fun _ => ⟨value, rfl, rfl⟩)
    · exact ⟨_, nonzero left, .of_taken ⟨_, _, _, _, _, _, _, _, _, rfl⟩
        (mask_of_open_window mask (fun h => left (by rw [h]; rfl)) _) (fun _ => rfl)
        (fun yes => absurd (newer.symm.trans yes) (by decide)) (fun _ => ⟨value, rfl, rfl⟩)⟩

/-! ## The row after `advance_una` -/

/-- The row after SND.UNA moved, from the row `x` before it. -/
private structure Advanced (laws : TcpStorageLaws mem) (x : conn.Conn Bf Rn) (ack : U64) (acked : Nat)
    (y : conn.Conn Bf Rn) : Prop where
  state : y.state = x.state
  sent : y.send = { x.send with una := ack, next := if x.send.next < ack then ack else x.send.next }
  len : y.send_buffer.len.val = x.send_buffer.len.val - acked
  storage : y.send_buffer.storage = x.send_buffer.storage
  start : y.send_buffer.start.val = if x.send_buffer.len.val ≤ acked then 0
    else (x.send_buffer.start.val + acked) % ((bufLaw laws).view x.send_buffer.storage).length
  receiver : y.recv = x.recv ∧ y.recv_buffer = x.recv_buffer ∧ y.early = x.early
  connection : y.agreed = x.agreed ∧ y.ends = x.ends ∧ y.tx_base_sum = x.tx_base_sum ∧
    y.tx_max_len = x.tx_max_len
  settings : y.settings = x.settings ∧ y.rtt_config = x.rtt_config ∧ y.idle = x.idle ∧
    y.last_keep_alive = x.last_keep_alive
  owner : y.generation = x.generation ∧ y.orphaned = x.orphaned ∧ y.reset = x.reset ∧
    y.bound = x.bound ∧ y.listener_port = x.listener_port
  ecn : y.ecn = x.ecn
  initial : y.send_cold.iw_sent = x.send_cold.iw_sent
  now : y.now = x.now
  reports : y.reports = x.reports
  opened : y.ack_owed = x.ack_owed ∧ y.keep_alive_owed = x.keep_alive_owed
  owes : x.flight.retry_end = 0#u64 → y.owes = x.owes ∧ y.flight = x.flight
  timers : y.timers.persist = x.timers.persist ∧ y.timers.ack = x.timers.ack ∧
    y.timers.idle = x.timers.idle ∧ y.timers.time_wait = x.timers.time_wait ∧
    y.tw_at_far = x.tw_at_far
  retransmit : x.ecn.timer_hold = false →
    y.timers.retransmit = (if ack = x.send.max then seq.FAR
      else core.num.U64.saturating_add y.now (TcpEffect.rtoMs y)) ∧
    y.timers.wake = TcpEffect.wakeOf y.timers
  settled : ack = x.send.max → y.resend = .No
  ssthresh : y.congestion.ssthresh.val ≤ 1073725440
  wellFormed : WellFormedRow laws y

/-- The clauses of `WellFormedRow` that do not read the state, carried from `b` to a row `x`
that keeps the fields they read. -/
private theorem transported {laws : TcpStorageLaws mem} {b x : conn.Conn Bf Rn}
    (sound : WellFormedRow laws b)
    (issB : x.send.iss = b.send.iss) (unaB : x.send.una = b.send.una) (maxB : x.send.max = b.send.max)
    (nextB : x.send.next = b.send.next) (finB : x.send.fin = b.send.fin)
    (keptB : x.recv = b.recv ∧ x.recv_buffer = b.recv_buffer ∧ x.send_buffer = b.send_buffer ∧
      x.sacked = b.sacked ∧ x.flight = b.flight ∧ x.agreed = b.agreed ∧
      (x.congestion = b.congestion ∨ x.congestion = TcpEffect.initialThreshold b.congestion) ∧
      x.cc = b.cc ∧ x.rtt_config = b.rtt_config ∧ x.rtt = b.rtt) :
    RingWf (bufLaw laws) x.send_buffer ∧ PlanningFlightWf (runsLaw laws) x ∧
      TcpLayerSackInv.RunsInv (runsLaw laws) x.sacked (x.send.una.val + 1) x.send.max.val ∧
      seq.CYCLE.val ≤ x.send.iss.val ∧ x.send.iss.val ≤ x.send.una.val ∧
      x.send.max.val < seq.LIMIT.val ∧ x.recv.next.val < seq.LIMIT.val ∧
      x.agreed.send_shift.val ≤ 14 ∧ CongestionWf x.congestion x.cc.cubic ∧
      (x.congestion.cwnd.val ≤ 1073725440 ∧ x.congestion.ssthresh.val ≤ 1073725440) ∧
      x.send.max.val - x.send.una.val ≤ 1073741826 ∧ (RttProofs.config x.rtt_config).Valid ∧
      (RttProofs.tcp x.rtt).Bounded ∧ RingWf (bufLaw laws) x.recv_buffer ∧
      x.recv.edge.val < seq.LIMIT.val ∧ x.send.una.val ≤ x.send.next.val ∧
      ∀ at_, x.send.fin = .Sent at_ →
        (x.send.una.val ≤ at_.val → at_.val = textStart x + x.send_buffer.len.val) ∧
        (at_.val < x.send.una.val → x.send_buffer.len.val = 0) := by
  obtain ⟨recvB, recvBufB, sendBufB, sackedB, flightB, agreedB, congB, ccB, rttConfigB, rttB⟩ := keptB
  refine ⟨?_, sound.flight.frame flightB issB unaB maxB (by rw [sendBufB]), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sendBufB]; exact sound.sendRing
  · rw [sackedB, unaB, maxB]; exact sound.sacked
  · rw [issB]; exact sound.issMin
  · rw [issB, unaB]; exact sound.issUna
  · rw [maxB]; exact sound.maxLimit
  · rw [recvB]; exact sound.recvLimit
  · rw [agreedB]; exact sound.shift
  · rw [ccB]
    rcases congB with same | initial
    · rw [same]; exact sound.congestion
    · rw [initial]; exact sound.congestion
  · rcases congB with same | initial
    · rw [same]; exact sound.windowCap
    · rw [initial]; exact ⟨sound.windowCap.1, Nat.le_refl _⟩
  · rw [unaB, maxB]; exact sound.sendRoom
  · rw [rttConfigB]; exact sound.rttConfig
  · rw [rttB]; exact sound.rtt
  · rw [recvBufB]; exact sound.recvRing
  · rw [recvB]; exact sound.edgeLimit
  · rw [unaB, nextB]; exact sound.unaNext
  · unfold textStart; rw [finB, unaB, issB, sendBufB]; exact sound.finSent

private theorem advancing (laws : TcpStorageLaws mem) {b x : conn.Conn Bf Rn} {ack : U64}
    (sound : WellFormedRow laws b) (maskX : ColdMaskSound x)
    (issB : x.send.iss = b.send.iss) (unaB : x.send.una = b.send.una) (maxB : x.send.max = b.send.max)
    (nextB : x.send.next = b.send.next) (finB : x.send.fin = b.send.fin)
    (keptB : x.recv = b.recv ∧ x.recv_buffer = b.recv_buffer ∧ x.send_buffer = b.send_buffer ∧
      x.sacked = b.sacked ∧ x.flight = b.flight ∧ x.agreed = b.agreed ∧
      (x.congestion = b.congestion ∨ x.congestion = TcpEffect.initialThreshold b.congestion) ∧
      x.cc = b.cc ∧ x.rtt_config = b.rtt_config ∧ x.rtt = b.rtt)
    (finX : x.state = .Established → x.send.fin = .None)
    (freshX : (x.state = .SynReceived ∨ x.state = .Established ∨ x.state = .FinWait1 ∨
      x.state = .FinWait2) → x.recv.fin = false)
    (ackedX : (x.state = .FinWait2 ∨ x.state = .TimeWait) →
      ∃ at_, x.send.fin = .Sent at_ ∧ at_.val < x.send.una.val)
    (new : x.send.una.val < ack.val ∧ ack.val ≤ x.send.max.val)
    (fits : textAcked x ack < 2 ^ UScalarTy.Usize.numBits)
    (slow : x.congestion.ssthresh.val ≤ 1073725440) :
    ∃ y, arrive.Conn.advance_una bR bM eR eM x ack none = ok y ∧
      Advanced laws x ack (textAcked x ack) y := by
  have xMask := maskX
  obtain ⟨xSendRing, xFlight, xSacked, xIssMin, xIssUna, xMaxLimit, xRecvLimit, xShift, xCongestion,
    xWindowCap, xSendRoom, xRttConfig, xRtt, xRecvRing, xEdgeLimit, xUnaNext,
    xFinSent⟩ := transported sound issB unaB maxB nextB finB keptB
  let e : conn.Conn Bf Rn := { x with recovery_exit := none }
  have limit := xMaxLimit
  have issUna := xIssUna
  have total := TcpLayerTopCloseArriveUnaSpec.AdvanceUnaInnerInternal.advance_una_inner_total_with_timer
    bR bM eR eM (bufLaw laws) (runsLaw laws) e ack none false xMask xSendRing
    xFlight.bounds xSacked xIssMin (by change x.send.iss.val < _; omega) xIssUna
    new.1 new.2 xMaxLimit.le xCongestion xRttConfig xRtt fits
  obtain ⟨y, _, ⟨run, state, post, ackOwed, _, _, idle, keepOwed, _, _, mask, _, _, now, _, _, _,
    ends, baseSum, maxLen, agreed, tAck, tWait, tPersist, tIdle, _, iss, una, next, max, window, wl1,
    ⟨wl2, taken, edge⟩, maxWindow, fin, ring, _, len, _, recv, congestion, rtt, rttConfig, _, _, _, _, bound, reset,
    _, _, _, _, _, _, _, generation, settings, _, _, _, _, _, _, reports, _, ecn, _, _, _, _, atFar, _,
    sacked, _⟩, _, _, _, _, _, _, _, _, _, _, _, orphaned⟩ := total
  have outer : arrive.Conn.advance_una bR bM eR eM x ack none = ok y := by
    rw [TcpEffect.advance_una_eq]; exact run
  have storage := TcpLayerArrive.una_step_receive_storage bR bM eR eM e
    ⟨0#u32, 0#u32, 0#u8, 0#u16, 0#u16, 0#usize, 0#usize, none⟩ ack true false false false y run
  obtain ⟨sentKept, settled, tail⟩ := advance_tail bR bM eR eM run ecn max new.2
  have binding := TcpLayerOuter.Out.kept
    (TcpLayerOuter.arrive_Conn_advance_una_inner_out bR bM eR eM e ack none false) run
  obtain ⟨acked, pending, count, buffer, tracked, owes⟩ := post.updates
  have counted : (UScalar.cast .Usize acked).val = textAcked x ack := by
    have same : acked.val = textAcked x ack := count.trans (by
      unfold textAcked
      change min ack.val (TcpEffect.sendingFinAt x.send.fin).val - textStart x = _
      cases x.send.fin <;> rfl)
    rw [UScalar.cast_val_eq, same, Nat.mod_eq_of_lt fits]
  have placed : y.send_buffer.storage = x.send_buffer.storage ∧ y.send_buffer.start.val =
      if x.send_buffer.len.val ≤ textAcked x ack then 0 else
        (x.send_buffer.start.val + textAcked x ack) % ((bufLaw laws).view x.send_buffer.storage).length := by
    cases buffer with
    | clear all cleared =>
      have all : x.send_buffer.len.val ≤ (UScalar.cast .Usize acked).val := all
      rw [TcpEffect.ring_clear_eq] at cleared
      rw [← ok_inj cleared, ite_eq_left (by rw [← counted]; exact all)]
      exact ⟨rfl, rfl⟩
    | consume part consumed =>
      have part : (UScalar.cast .Usize acked).val < x.send_buffer.len.val := part
      obtain ⟨r, again, storage, _, _, start, _⟩ := TcpLayerTopDataRing.ring_consume_spec
        (bufLaw laws) x.send_buffer (UScalar.cast .Usize acked) xSendRing
      obtain rfl := ok_inj (again.symm.trans consumed)
      have room := xSendRing.2.1
      refine ⟨storage, (start (by omega)).trans ?_⟩
      rw [Nat.min_eq_left part.le, counted, ite_eq_right (by rw [← counted]; omega)]
  refine ⟨y, outer, ⟨state, ?_, len, placed.1, placed.2, ⟨recv, storage⟩, ⟨agreed, ends, baseSum, maxLen⟩,
    ⟨settings, rttConfig, idle, TcpLayerTopDataGeneralPredictedRxw.advance_una_keeps_keep_alive
      _ _ _ _ x y ack none outer⟩, ⟨generation, orphaned.1, reset, binding⟩, ecn, sentKept.sent, now,
    reports, ⟨ackOwed, keepOwed⟩, fun none_ => ?_, ⟨tPersist, tAck, tIdle, tWait, atFar⟩, tail, settled,
    (sentKept.cap ⟨xWindowCap.1, slow, xCongestion.1⟩).2.1, ?_⟩⟩
  · change y.incarnation.send = _
    cases sent : y.incarnation.send
    rw [sent] at iss una next max window wl1 wl2 maxWindow fin taken edge
    dsimp only at iss una next max window wl1 wl2 maxWindow fin taken edge
    rw [iss, una, next, max, window, wl1, wl2, maxWindow, fin, taken, edge]
  · have quiet : flight.Flight.acknowledge eR eM x.flight ack = ok (false, x.flight) :=
      (TcpEffect.flight_acknowledge_effect eR eM _ _ _).mpr (.inactive (by
        rw [TcpEffect.flight_has_retry_eq, none_]; rfl))
    obtain ⟨rfl, same⟩ := Prod.mk.inj (ok_inj (quiet.symm.trans tracked))
    exact ⟨owes, same.symm⟩
  · have yMax : y.send.max = x.send.max := max
    have yUna : y.send.una = ack := una
    have yIss : y.send.iss = x.send.iss := iss
    have yRecv : y.recv = x.recv := recv
    have yAgreed : y.agreed = x.agreed := agreed
    have wc := sentKept.cap ⟨xWindowCap.1, slow, xCongestion.1⟩
    exact {
      mask := mask
      sendRing := ring
      flight := TcpLayerArrive.advance_una_preserves_planning_flight bR bM eR eM xFlight
        xIssUna new.1 new.2 xMaxLimit.le outer
      sacked := by rw [yUna, yMax]; exact sacked
      issMin := by rw [yIss]; exact xIssMin
      issUna := by rw [yIss, yUna]; omega
      unaMax := by rw [yUna, yMax]; exact new.2
      maxLimit := by rw [yMax]; exact xMaxLimit
      recvLimit := by rw [yRecv]; exact xRecvLimit
      shift := by rw [yAgreed]; exact xShift
      congestion := congestion
      windowCap := ⟨wc.1, wc.2.1⟩
      sendRoom := by rw [yUna, yMax]; exact Nat.le_trans (Nat.sub_le_sub_left new.1.le _) xSendRoom
      rttConfig := by
        change (RttProofs.config y.incarnation.rtt_config).Valid
        rw [rttConfig]; exact xRttConfig
      rtt := rtt
      recvRing := by
        have r : y.recv_buffer = x.recv_buffer := storage.1
        rw [r]; exact xRecvRing
      edgeLimit := by rw [yRecv]; exact xEdgeLimit
      synAcked := fun _ => by have := xIssUna; have := new.1; rw [yIss, yUna]; omega
      finState := fun s => by
        have st : y.state = x.state := state
        have f : y.send.fin = x.send.fin := fin
        rw [f]; rw [st] at s; exact finX s
      peerFinFresh := fun s => by
        have st : y.state = x.state := state
        rw [yRecv]; rw [st] at s; exact freshX s
      unaNext := by
        have yNext : y.send.next = if x.send.next < ack then ack else x.send.next := next
        rw [yUna, yNext]
        split
        · exact Nat.le_refl _
        · exact Nat.le_of_not_lt (by assumption)
      finSent := fun at_ sentAt => by
        have f : y.send.fin = x.send.fin := fin
        have l : y.send_buffer.len.val = x.send_buffer.len.val - textAcked x ack := len
        rw [f] at sentAt
        have counts : textAcked x ack = min ack.val at_.val - textStart x := by
          unfold textAcked textStart
          rw [sentAt]
        have ends := xFinSent at_ sentAt
        have below := new.1
        unfold textStart at counts ends ⊢
        rw [yUna, yIss, l, counts]
        omega
      ourFinAcked := fun s => by
        have st : y.state = x.state := state
        have f : y.send.fin = x.send.fin := fin
        rw [st] at s
        obtain ⟨at_, sentAt, below⟩ := ackedX s
        rw [f, yUna]
        exact ⟨at_, sentAt, below.trans new.1⟩ }

/-! ## The row before `after_ack`, against the row before the segment -/

/-- The row after SND.UNA and the window moved; the FIN's effect on the state is still to come. -/
private structure Acked (laws : TcpStorageLaws mem) (b : conn.Conn Bf Rn) (ack : U64) (window : U16)
    (clock : U64) (z : conn.Conn Bf Rn) : Prop where
  state : z.state = openedState b
  una : z.send.una = ack
  next : z.send.next = if b.send.next < ack then ack else b.send.next
  max : z.send.max = b.send.max
  iss : z.send.iss = b.send.iss
  fin : z.send.fin = b.send.fin
  windowNew : Newer b ack → z.send.window.val = window.val * 2 ^ b.agreed.send_shift.val ∧
    z.send.wl1 = b.recv.next ∧ z.send.wl2 = ack
  windowOld : ¬ Newer b ack → z.send.window.val = b.send.window.val - (ack.val - b.send.una.val) ∧
    z.send.wl1 = b.send.wl1 ∧ z.send.wl2 = b.send.wl2
  maxWindow : z.send.max_window.val =
    Nat.max b.send.max_window.val (window.val * 2 ^ b.agreed.send_shift.val)
  len : z.send_buffer.len.val = b.send_buffer.len.val - textAcked b ack
  storage : z.send_buffer.storage = b.send_buffer.storage
  start : z.send_buffer.start.val = if b.send_buffer.len.val ≤ textAcked b ack then 0
    else (b.send_buffer.start.val + textAcked b ack) % ((bufLaw laws).view b.send_buffer.storage).length
  receiver : z.recv = b.recv ∧ z.recv_buffer = b.recv_buffer ∧ z.early = b.early
  connection : z.agreed = b.agreed ∧ z.ends = b.ends ∧ z.tx_base_sum = b.tx_base_sum ∧
    z.tx_max_len = b.tx_max_len
  settings : z.settings = b.settings ∧ z.rtt_config = b.rtt_config ∧ z.idle = b.idle ∧
    z.last_keep_alive = b.last_keep_alive
  owner : z.generation = b.generation ∧ z.orphaned = b.orphaned ∧ z.reset = b.reset ∧
    z.bound = b.bound ∧ z.listener_port = b.listener_port
  ecn : z.ecn = b.ecn
  initial : z.send_cold.iw_sent = b.send_cold.iw_sent
  now : z.now = rowTime b clock
  reports : z.reports = b.reports
  opened : z.ack_owed = b.ack_owed ∧ z.keep_alive_owed = b.keep_alive_owed
  owes : b.flight.retry_end = 0#u64 → z.owes = b.owes
  timers : PersistTaken b z ∧ z.timers.ack = b.timers.ack ∧
    z.timers.idle = b.timers.idle ∧ z.timers.time_wait = b.timers.time_wait ∧
    z.tw_at_far = b.tw_at_far
  retransmit : b.ecn.timer_hold = false →
    z.timers.retransmit = (if ack = b.send.max then seq.FAR
      else core.num.U64.saturating_add z.now (TcpEffect.rtoMs z)) ∧
    z.timers.wake = TcpEffect.wakeOf z.timers
  settled : ack = b.send.max → z.resend = .No
  ssthresh : z.congestion.ssthresh.val ≤ 1073725440
  wellFormed : WellFormedRow laws z
  issAck : b.send.iss.val < ack.val

/-- The first three calls run, and leave the row `Acked` describes. -/
private theorem taking (laws : TcpStorageLaws mem) {b : conn.Conn Bf Rn} {seqWire : U32}
    {window : U16} {ack clock : U64} (sound : WellFormedRow laws b)
    (at_ : seq.wire b.recv.next = ok seqWire) (opened : 0 < window.val)
    (new : b.send.una.val < ack.val ∧ ack.val ≤ b.send.max.val)
    (age : ¬ SynDue b → (Newer b ack ↔ TcpEffect.updateWindowNewer b b.recv.next ack = true))
    (fits : textAcked b ack < 2 ^ UScalarTy.Usize.numBits)
    (slow : b.congestion.ssthresh.val ≤ 1073725440) :
    ∃ row1 scaled row2 z,
      TcpEffect.PredictedOpened mem { b with now := rowTime b clock } seqWire window ack row1 ∧
      core.convert.num.FromU64U16.from window <<< row1.incarnation.agreed.send_shift = ok scaled ∧
      arrive.Conn.advance_una bR bM eR eM (noted row1 window scaled) ack none = ok row2 ∧
      arrive.Conn.take_window bR bM eR eM row2 row2.incarnation.recv.next
        row1.incarnation.send.una ack scaled = ok z ∧
      Acked laws b ack window clock z := by
  obtain ⟨scaled, shifted, value⟩ := scaled_exists window b.agreed.send_shift sound.shift
  have positive : scaled ≠ 0#u64 := by
    intro zero
    rw [zero] at value
    exact absurd value (Nat.mul_pos opened (Nat.two_pow_pos _)).ne
  obtain ⟨x, open_, o⟩ := opening (mem := mem) (ack := ack) clock sound.mask sound.recvLimit at_ shifted
  have congestion := o.congestion
  have slowX : x.congestion.ssthresh.val ≤ 1073725440 := by
    rcases congestion with same | initial
    · rw [same]; exact slow
    · rw [initial]; exact Nat.le_refl _
  obtain ⟨st, sent, mask, changed, cong, shape⟩ := o.shape
  let n := noted x window scaled
  have acked : textAcked n ack = textAcked b ack := by
    change min ack.val (match x.send.fin with | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at_ => at_.val) -
      max x.send.una.val (x.send.iss.val + 1) = _
    rw [o.fin, o.una, o.iss]; rfl
  have state : n.state = openedState b := o.state
  have fresh : (n.state = .SynReceived ∨ n.state = .Established ∨ n.state = .FinWait1 ∨
      n.state = .FinWait2) → n.recv.fin = false := by
    have recvFin : n.recv.fin = b.recv.fin := by subst shape; rfl
    intro s
    rw [recvFin]
    apply sound.peerFinFresh
    rw [state] at s
    unfold openedState at s
    revert s
    cases b.state <;> simp
  have finN : n.state = .Established → n.send.fin = .None := by
    have fin : n.send.fin = b.send.fin := o.fin
    intro est
    rw [fin]
    rw [state] at est
    by_cases hs : b.state = .Established
    · exact sound.finState hs
    · unfold openedState at est
      revert est hs
      cases hb : b.state <;> intros <;> simp_all
      cases hf : b.send.fin <;> simp_all
  have ackedN : (n.state = .FinWait2 ∨ n.state = .TimeWait) →
      ∃ at_, n.send.fin = .Sent at_ ∧ at_.val < n.send.una.val := by
    have fin : n.send.fin = b.send.fin := o.fin
    have una : n.send.una = b.send.una := o.una
    intro s
    rw [fin, una]
    apply sound.ourFinAcked
    rw [state] at s
    unfold openedState at s
    revert s
    cases b.state <;> simp
    cases b.send.fin <;> simp
  obtain ⟨y, advance, d⟩ := advancing (x := n) laws sound o.mask o.iss o.una o.max o.next o.fin
    (by subst shape; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, congestion, rfl, rfl, rfl⟩) finN fresh ackedN (ack := ack)
    (by change x.send.una.val < _ ∧ _ ≤ x.send.max.val; rw [o.una, o.max]; exact new)
    (by rw [acked]; exact fits) slowX
  rw [acked] at d
  have yRecv : y.recv = b.recv := d.receiver.1.trans (by subst shape; rfl)
  have ySent := d.sent
  obtain ⟨z, take, w⟩ := windowing (una := x.send.una) (ack := ack) d.wellFormed.mask positive
    (by rw [o.una]; exact new.1.le)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, zShape⟩ := w.shape
  have code : TcpEffect.updateWindowNewer y y.recv.next ack = true ↔ Newer b ack := by
    by_cases due : SynDue b
    · obtain ⟨_, wl1, wl2⟩ := o.due due
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · exact due.elim Or.inl (fun h => Or.inr (Or.inl h))
      · rw [TcpEffect.updateWindowNewer_iff]
        have a1 : y.incarnation.send.wl1 = b.recv.next := (congrArg conn.Sending.wl1 ySent).trans wl1
        have a2 : y.incarnation.send.wl2 = ack := (congrArg conn.Sending.wl2 ySent).trans wl2
        dsimp only
        rw [a1, a2, yRecv]
        left; omega
    · obtain ⟨_, wl1, wl2⟩ := o.kept due
      rw [age due, TcpEffect.updateWindowNewer_iff, TcpEffect.updateWindowNewer_iff]
      have a1 : y.incarnation.send.wl1 = b.incarnation.send.wl1 :=
        (congrArg conn.Sending.wl1 ySent).trans wl1
      have a2 : y.incarnation.send.wl2 = b.incarnation.send.wl2 :=
        (congrArg conn.Sending.wl2 ySent).trans wl2
      rw [a1, a2, yRecv]
  have xMax : (noted x window scaled).send.max = b.send.max := o.max
  have zState : z.state = openedState b := by rw [zShape]; exact d.state.trans o.state
  have wf := d.wellFormed
  refine ⟨x, scaled, y, z, open_, by subst shape; exact shifted, advance, take, ?_⟩
  have windowNew : Newer b ack → z.send.window.val = window.val * 2 ^ b.agreed.send_shift.val ∧
      z.send.wl1 = b.recv.next ∧ z.send.wl2 = ack := fun new => by
    obtain ⟨w0, w1, w2⟩ := w.newer (code.mpr new)
    exact ⟨by rw [w0, value], w1.trans (by rw [yRecv]), w2⟩
  have noSyn (old : ¬ Newer b ack) : ¬ SynDue b :=
    fun due => old (due.elim Or.inl (fun h => Or.inr (Or.inl h)))
  have windowOld : ¬ Newer b ack →
      z.send.window.val = b.send.window.val - (ack.val - b.send.una.val) ∧
      z.send.wl1 = b.send.wl1 ∧ z.send.wl2 = b.send.wl2 := fun old => by
    obtain ⟨k0, k1, k2⟩ := o.kept (noSyn old)
    obtain ⟨w0, w1, w2⟩ := w.older (Bool.eq_false_iff.mpr (fun yes => old (code.mp yes)))
    rw [ySent] at w0 w1 w2
    refine ⟨w0.trans ?_, w1.trans k1, w2.trans k2⟩
    change x.send.window.val - _ = _
    rw [k0, o.una]
  have owes : b.flight.retry_end = 0#u64 → z.owes = b.owes := fun none_ => by
    subst shape
    obtain ⟨owes, tracked⟩ := d.owes none_
    exact (w.owes (by rw [tracked]; exact none_)).trans owes
  have retransmit : n.ecn.timer_hold = false →
      z.timers.retransmit = (if ack = n.send.max then seq.FAR
        else core.num.U64.saturating_add z.now (TcpEffect.rtoMs z)) ∧
      z.timers.wake = TcpEffect.wakeOf z.timers := fun off => by
    obtain ⟨value, wake⟩ := d.retransmit off
    refine ⟨w.waited.retransmit.trans (value.trans (by rw [zShape]; rfl)), ?_⟩
    exact w.waited.settled.elim (fun same => by rw [same]; exact wake) id
  have timers : PersistTaken b z ∧ z.timers.ack = b.timers.ack ∧ z.timers.idle = b.timers.idle ∧
      z.timers.time_wait = b.timers.time_wait ∧ z.tw_at_far = b.tw_at_far := by
    obtain ⟨persist, ackT, idleT, twT, farT⟩ := d.timers
    subst shape
    exact ⟨w.waited.persist.frame persist.symm rfl rfl rfl rfl rfl rfl rfl, w.waited.ack.trans ackT,
      w.waited.idle.trans idleT, w.waited.time_wait.trans twT, by rw [zShape]; exact farT⟩
  have settled := d.settled
  have mask := w.mask
  rw [xMax] at retransmit settled
  subst shape zShape
  exact {
    state := zState, una := congrArg conn.Sending.una ySent
    next := (congrArg conn.Sending.next ySent).trans
      (congrArg (fun n : U64 => if n < ack then ack else n) o.next)
    max := (congrArg conn.Sending.max ySent).trans o.max
    iss := (congrArg conn.Sending.iss ySent).trans o.iss
    fin := (congrArg conn.Sending.fin ySent).trans o.fin
    windowNew := windowNew, windowOld := windowOld
    maxWindow := by
      change UScalar.val y.incarnation.send.max_window = _
      rw [congrArg conn.Sending.max_window ySent, ← value]
      exact o.maxWindow
    len := d.len, storage := d.storage, start := d.start, receiver := d.receiver
    connection := d.connection, settings := d.settings, owner := d.owner, ecn := d.ecn
    initial := d.initial, now := d.now, reports := d.reports, opened := d.opened, owes := owes
    timers := timers, retransmit := retransmit, settled := settled, ssthresh := d.ssthresh
    wellFormed := wf.frame mask rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    issAck := by have := sound.issUna; have := new.1; omega }

/-! ## The row after the FIN's effect on the state -/

private theorem opened_cases {b : conn.Conn Bf Rn} {clock : U64} (ready : ReadyForAck b clock) :
    (openedState b = .Established ∧ b.send.fin = .None) ∨ openedState b = .FinWait1 ∨
      openedState b = .CloseWait ∨ openedState b = .Closing ∨ openedState b = .LastAck := by
  unfold openedState
  rcases ready.state with h | h | h | h | h <;> rw [h]
  · cases b.send.fin <;> simp
  all_goals simp

/-- The octets `unsent` counts, on any row. -/
private theorem unsent_run (row : conn.Conn Bf Rn) :
    ∃ unsent, conn.Conn.unsent bR bM eR eM row = ok unsent := by
  rw [conn.Conn.unsent_eq]
  exact ⟨_, rfl⟩

private theorem mask_of_state {z : conn.Conn Bf Rn} (mask : ColdMaskSound z)
    (before : z.state ≠ .Closed ∧ z.state ≠ .Listen ∧ z.state ≠ .SynSent) (st : conn.State)
    (changed far o : Bool) (tm : conn.Timers) (ka ut : U64) :
    ColdMaskSound { z with
      owes := o, changed := changed, incarnation.state := st, incarnation.timers := tm
      incarnation.tw_at_far := far, incarnation.keep_alive_at := ka
      incarnation.user_timeout_at := ut } := by
  refine ⟨fun tx => mask.1 ?_, mask.2⟩
  obtain ⟨h1, h2, h3⟩ := before
  unfold coldTx at tx ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true] at tx ⊢
  rcases tx with ((other | ⟨_, closed⟩) | early) | cubic
  · exact Or.inl (Or.inl (Or.inl other))
  · refine Or.inl (Or.inl (Or.inr ⟨?_, closed⟩))
    cases live : z.state <;>
      first | exact absurd live h1 | exact absurd live h2 | exact absurd live h3 | simp
  · exact Or.inl (Or.inr early)
  · exact Or.inr cubic

private theorem owes_more (row : conn.Conn Bf Rn) (unsent : U64) :
    TcpEffect.moreOwed row unsent = true ↔ row.ack_owed = true ∨ 0 < unsent.val ∨
      row.send.fin ≠ .None ∨ row.resend ≠ .No ∨ row.keep_alive_owed = .Owed ∨
      row.send.next = row.send.iss := by
  have fin : TcpEffect.finPending row = true ↔ row.send.fin ≠ .None := by
    change (match row.send.fin with | .None => false | _ => true) = true ↔ _
    cases row.send.fin <;> simp
  have resend : TcpEffect.resendOwed row = true ↔ row.resend ≠ .No := by
    change (match row.resend with | .No => false | _ => true) = true ↔ _
    cases row.resend <;> simp
  have keep : TcpEffect.keepAliveOwed row = true ↔ row.keep_alive_owed = .Owed := by
    change (match row.keep_alive_owed with | .Owed => true | .No => false) = true ↔ _
    cases row.keep_alive_owed <;> simp
  unfold TcpEffect.moreOwed
  simp only [Bool.or_eq_true, fin, resend, keep, decide_eq_true_eq, or_assoc]
  rfl

/-- A row that is not CLOSED: after `after_ack` only the state, the timers and the final clock
differ from the row `z` before it. -/
private theorem Acked.live {laws : TcpStorageLaws mem} {b z a : conn.Conn Bf Rn} {ack clock : U64}
    {window : U16} {st : conn.State} {changed far : Bool} {tm : conn.Timers} {ka ut unsent : U64}
    (k : Acked laws b ack window clock z)
    (shape : a = TcpLayerTopDataGeneralPredictedAckState.owedAfter
      { z with
        changed := changed, incarnation.state := st, incarnation.timers := tm
        incarnation.tw_at_far := far, incarnation.keep_alive_at := ka
        incarnation.user_timeout_at := ut } unsent)
    (count : conn.Conn.unsent bR bM eR eM z = ok unsent)
    (before : z.state ≠ .Closed ∧ z.state ≠ .Listen ∧ z.state ≠ .SynSent)
    (state : st = stateAfter b ack) (open_ : st ≠ .Closed)
    (timeWait : st = .TimeWait →
      tm.time_wait.val = min (z.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
      tm.wake = tm.time_wait ∧ tm.retransmit = seq.FAR ∧ tm.persist = seq.FAR ∧
      tm.ack = seq.FAR ∧ tm.idle = seq.FAR ∧
      far = decide (z.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val))
    (timers : st ≠ .TimeWait → tm.persist = z.timers.persist ∧ tm.ack = z.timers.ack ∧
      tm.idle = z.timers.idle ∧ tm.retransmit = z.timers.retransmit ∧
      (z.timers.wake = TcpEffect.wakeOf z.timers → tm.wake = TcpEffect.wakeOf tm))
    (waits : st ≠ .TimeWait → ¬ (st = .FinWait2 ∧ b.orphaned = true) →
      tm.time_wait = z.timers.time_wait ∧ far = z.tw_at_far)
    (notFar : b.tw_at_far = false) (plain : PlainAfter b ack a) : PureAckTaken laws b ack window clock a := by
  let row : conn.Conn Bf Rn := { z with
    changed := changed, incarnation.state := st, incarnation.timers := tm
    incarnation.tw_at_far := far, incarnation.keep_alive_at := ka, incarnation.user_timeout_at := ut }
  have form : a = { row with owes := TcpEffect.moreOwed row unsent || z.owes } := by
    rw [shape]
    unfold TcpLayerTopDataGeneralPredictedAckState.owedAfter
    cases TcpEffect.moreOwed row unsent <;> rfl
  subst form
  have wf := k.wellFormed
  refine {
    state := state
    una := k.una
    next := k.next
    max := k.max
    iss := k.iss
    fin := ⟨fun closed => absurd closed open_, fun _ => k.fin⟩
    windowNew := k.windowNew
    windowOld := k.windowOld
    maxWindow := k.maxWindow
    textLen := k.len
    textStorage := k.storage
    textStart := k.start
    receiver := k.receiver
    connection := k.connection
    settings := k.settings
    owner := k.owner
    ecn := k.ecn
    initial := k.initial
    now := k.now
    reports := ⟨fun closed => absurd closed open_, fun _ => k.reports⟩
    closed := fun closed => absurd closed open_
    timeWait := timeWait
    opened := fun _ => k.opened
    owes := fun _ none_ => ⟨unsent, count, ?_⟩
    timers := fun _ no => by
      obtain ⟨t1, t2, t3, _⟩ := timers no
      obtain ⟨k1, k2, k3, _⟩ := k.timers
      exact ⟨k1.frame rfl t1 rfl rfl rfl rfl rfl rfl, t2.trans k2, t3.trans k3⟩
    waits := fun _ no alone => by
      obtain ⟨t1, t2⟩ := waits no alone
      obtain ⟨_, _, _, k1, k2⟩ := k.timers
      exact ⟨t1.trans k1, t2.trans (k2.trans notFar)⟩
    retransmit := fun _ no off => by
      obtain ⟨_, _, _, t1, t2⟩ := timers no
      obtain ⟨k1, k2⟩ := k.retransmit off
      refine ⟨t1.trans k1, ?_⟩
      change tm.wake.val = _
      rw [t2 k2, TcpEffect.wakeOf_val]
    settled := k.settled
    plain := plain
    wellFormed := fun _ => { wf with
        mask := mask_of_state wf.mask before st changed far _ tm ka ut
        flight := wf.flight.frame rfl rfl rfl rfl rfl
        synAcked := fun _ => by
          change z.send.iss.val < z.send.una.val
          rw [k.iss, k.una]; exact k.issAck
        finState := fun s => by
          change st = .Established at s
          change z.send.fin = .None
          apply wf.finState
          rw [k.state]
          rw [state] at s
          unfold stateAfter at s
          split at s
          · revert s
            generalize openedState b = o
            cases o <;> simp
          · exact s
        peerFinFresh := fun s => by
          change st = .SynReceived ∨ st = .Established ∨ st = .FinWait1 ∨ st = .FinWait2 at s
          change z.recv.fin = false
          apply wf.peerFinFresh
          rw [k.state]
          rw [state] at s
          unfold stateAfter at s
          split at s
          · revert s
            generalize openedState b = o
            cases o <;> simp
          · exact s
        ourFinAcked := fun s => by
          change st = .FinWait2 ∨ st = .TimeWait at s
          change ∃ at_, z.send.fin = .Sent at_ ∧ at_.val < z.send.una.val
          by_cases acked : finAcked b ack = true
          · rw [k.fin, k.una]
            unfold finAcked at acked
            split at acked
            · exact ⟨_, by assumption, of_decide_eq_true acked⟩
            · cases acked
          · apply wf.ourFinAcked
            rw [k.state]
            rw [state] at s
            unfold stateAfter at s
            rwa [ite_eq_right acked] at s } }
  rw [← k.owes none_]
  exact (Bool.or_eq_true _ _).to_iff.trans ((or_congr_left (owes_more row unsent)).trans or_comm)

/-- Past the handshake, `Newer` is the code's test of the segment's age. -/
theorem wire_newer (b : conn.Conn Bf Rn) (ack : U64) (open_ : b.state ≠ .SynReceived)
    (acked : b.send.una ≠ b.send.iss) :
    Newer b ack ↔ TcpEffect.updateWindowNewer b b.recv.next ack = true := by
  rw [TcpEffect.updateWindowNewer_iff]
  unfold Newer wireGap
  have p : b.recv.next.val = b.incarnation.recv.next.val := rfl
  have w1 : b.send.wl1.val = b.incarnation.send.wl1.val := rfl
  have w2 : b.send.wl2.val = b.incarnation.send.wl2.val := rfl
  simp only [open_, acked, false_or]
  omega

/-- `row_steps` from three facts `WellFormedRow` does not have: the code's test of the
segment's age, on 32 bits, agrees with the positions (`age`); the octets acknowledged fit
`usize` (`fits`); and ssthresh is within the largest window (`slow`). -/
private theorem row_steps_of (laws : TcpStorageLaws mem) {b : conn.Conn Bf Rn} {seqWire : U32}
    {window : U16} {ack clock : U64} (sound : WellFormedRow laws b) (ready : ReadyForAck b clock)
    (at_ : seq.wire b.recv.next = ok seqWire) (opened : 0 < window.val)
    (new : b.send.una.val < ack.val ∧ ack.val ≤ b.send.max.val)
    (age : ¬ SynDue b → (Newer b ack ↔ TcpEffect.updateWindowNewer b b.recv.next ack = true))
    (fits : textAcked b ack < 2 ^ UScalarTy.Usize.numBits)
    (slow : b.congestion.ssthresh.val ≤ 1073725440) :
    ∃ a, Steps mem b seqWire window ack clock a ∧ PureAckTaken laws b ack window clock a := by
  obtain ⟨row1, scaled, row2, z, open_, shifted, advanced, windowed, k⟩ :=
    taking (clock := clock) laws sound at_ opened new age fits slow
  obtain ⟨step, row4, after, untouched, accepted⟩ :=
    TcpLayerTopCloseArriveSpec.after_ack_spec bR bM eR eM z
  obtain ⟨unsent, count⟩ := unsent_run z
  have opened_ := opened_cases ready
  have before : z.state ≠ .Closed ∧ z.state ≠ .Listen ∧ z.state ≠ .SynSent := by
    rw [k.state]
    rcases opened_ with ⟨h, _⟩ | h | h | h | h <;> rw [h] <;> simp
  have finTest : (match z.incarnation.send.fin with
      | .Sent at' => z.incarnation.send.una.val > at'.val | _ => false) ↔ finAcked b ack = true := by
    rw [show z.incarnation.send.fin = b.send.fin from k.fin, show z.incarnation.send.una = ack from k.una]
    unfold finAcked
    cases b.send.fin <;> simp
  have go {row : conn.Conn Bf Rn} (run : arrive.Conn.after_ack bR bM eR eM z = ok (.Go, row))
      (same : conn.Conn.unsent bR bM eR eM row = ok unsent) :=
    Steps.go (mem := mem) (clock := clock) open_ shifted advanced windowed run same
  have unchanged (run : arrive.Conn.after_ack bR bM eR eM z = ok (.Go, z))
      (state : z.state = stateAfter b ack) (wait : z.state ≠ .TimeWait) :
      ∃ a, Steps mem b seqWire window ack clock a ∧ PureAckTaken laws b ack window clock a :=
    ⟨_, go run count, k.live rfl count before state before.1 (fun h => absurd h wait)
      (fun _ => ⟨rfl, rfl, rfl, rfl, id⟩) (fun _ _ => ⟨rfl, rfl⟩) ready.notFar
      (plain_after laws sound ready at_ opened new (go run count))⟩
  have noWait : z.state ≠ .TimeWait := by
    rw [k.state]
    rcases opened_ with ⟨h, _⟩ | h | h | h | h <;> rw [h] <;> simp
  by_cases fin : finAcked b ack = true
  · obtain ⟨finWait, closing, lastAck, other⟩ := accepted (finTest.mpr fin)
    have result : stateAfter b ack = match openedState b with
        | .FinWait1 => .FinWait2 | .Closing => .TimeWait | .LastAck => .Closed | s => s := by
      unfold stateAfter; rw [ite_eq_left fin]; rfl
    rcases opened_ with ⟨_, none_⟩ | h | h | h | h
    · unfold finAcked at fin
      rw [none_] at fin
      cases fin
    · have state : z.incarnation.state = .FinWait1 := k.state.trans h
      obtain ⟨rfl, off, _⟩ := finWait state
      have idle : z.incarnation.idle = .Off := (k.settings.2.2.1).trans ready.idle
      obtain rfl := off idle
      let armed := TcpEffect.armedFinWait2 (TcpEffect.afterAckFinWait2 z)
      have form : armed = { TcpEffect.afterAckFinWait2 z with
          incarnation.timers := armed.timers, incarnation.tw_at_far := armed.tw_at_far } := by
        obtain ⟨tm, far, same⟩ := TcpEffect.armedFinWait2_row_shape (TcpEffect.afterAckFinWait2 z)
        change TcpEffect.armedFinWait2 _ = _ at same
        simp only [armed, same]
      have timers : armed.timers.persist = z.timers.persist ∧ armed.timers.ack = z.timers.ack ∧
          armed.timers.idle = z.timers.idle ∧ armed.timers.retransmit = z.timers.retransmit ∧
          (z.timers.wake = TcpEffect.wakeOf z.timers →
            armed.timers.wake = TcpEffect.wakeOf armed.timers) ∧
          (z.orphaned ≠ true → armed.timers.time_wait = z.timers.time_wait ∧
            armed.tw_at_far = z.tw_at_far) := by
        unfold armed TcpEffect.armedFinWait2
        split
        · exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun no => absurd ‹_› no⟩
        · exact ⟨rfl, rfl, rfl, rfl, id, fun _ => ⟨rfl, rfl⟩⟩
      change arrive.Conn.after_ack bR bM eR eM z = ok (.Go, { armed with changed := true }) at after
      rw [form] at after
      have steps := go after count
      exact ⟨_, steps, k.live rfl count before (by rw [result, h]) (by simp) (fun no => by cases no)
        (fun _ => ⟨timers.1, timers.2.1, timers.2.2.1, timers.2.2.2.1, timers.2.2.2.2.1⟩)
        (fun _ no => timers.2.2.2.2.2 (fun yes => no ⟨rfl, k.owner.2.1.symm.trans yes⟩))
        ready.notFar (plain_after laws sound ready at_ opened new steps)⟩
    · obtain ⟨rfl, rfl⟩ := other (by rw [show z.incarnation.state = _ from k.state, h]; simp)
        (by rw [show z.incarnation.state = _ from k.state, h]; simp)
        (by rw [show z.incarnation.state = _ from k.state, h]; simp)
      exact unchanged after (by rw [result, h]; exact k.state.trans h) noWait
    · obtain ⟨rfl, tm, rfl, t1, t2, t3, t4, t5, t6⟩ := closing (k.state.trans h)
      exact ⟨_, go after count, k.live rfl count before (by rw [result, h]) (by simp)
        (fun _ => ⟨t5, t6, t1, t3, t2, t4, rfl⟩) (fun no => absurd rfl no) (fun no => absurd rfl no)
        ready.notFar (plain_after laws sound ready at_ opened new (go after count))⟩
    · obtain ⟨rfl, rfl⟩ := lastAck (k.state.trans h)
      have steps := Steps.other (mem := mem) (clock := clock) open_ shifted advanced windowed after
        (by simp)
      refine ⟨_, steps, {
        state := by rw [result, h]
        una := k.una, next := k.next, max := k.max, iss := k.iss
        fin := ⟨fun _ => rfl, fun live => absurd rfl live⟩
        windowNew := k.windowNew, windowOld := k.windowOld, maxWindow := k.maxWindow
        textLen := k.len, textStorage := k.storage, textStart := k.start
        receiver := k.receiver, connection := k.connection, settings := k.settings
        owner := k.owner, ecn := k.ecn, initial := k.initial, now := k.now
        reports := ⟨fun _ => by rw [← k.reports], fun live => absurd rfl live⟩
        closed := fun _ => ⟨rfl, rfl, rfl, rfl, by rw [← k.owner.2.2.1]; rfl⟩
        timeWait := fun wait => by cases wait
        opened := fun live => absurd rfl live
        owes := fun live => absurd rfl live
        timers := fun live => absurd rfl live
        waits := fun live => absurd rfl live
        retransmit := fun live => absurd rfl live
        settled := k.settled
        plain := plain_after laws sound ready at_ opened new steps
        wellFormed := fun live => absurd rfl live }⟩
  · obtain ⟨rfl, rfl⟩ := untouched (fun h => fin (finTest.mp h))
    refine unchanged after (k.state.trans ?_) noWait
    unfold stateAfter
    rw [ite_eq_right fin]

theorem row_steps (laws : TcpStorageLaws mem) {b : conn.Conn Bf Rn} {seqWire : U32} {window : U16}
    {ack clock : U64} (sound : WellFormedRow laws b) (ready : ReadyForAck b clock)
    (at_ : seq.wire b.recv.next = ok seqWire) (opened : 0 < window.val)
    (new : b.send.una.val < ack.val ∧ ack.val ≤ b.send.max.val) :
    ∃ a, Steps mem b seqWire window ack clock a ∧ PureAckTaken laws b ack window clock a := by
  refine row_steps_of laws sound ready at_ opened new (fun due => wire_newer b ack (fun h => due (Or.inl h))
    (fun h => due (Or.inr h))) ?_ sound.windowCap.2
  have room := sound.sendRoom
  have bits : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    exact Nat.pow_le_pow_right (by decide) (by rcases System.Platform.numBits_eq with h | h <;> omega)
  unfold textAcked
  omega

end TcpLayerPureAck
