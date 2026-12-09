import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.AckStage.Gate.AdvanceUnaInnerGate
import TcpLayer.Lemmas.AckStage.Gate.OfRecoveryAcked
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.UnaStepReceiveStorage
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceHoldSource
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Frames
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AdvancingAckStageTimers
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveFinSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Duplicate.DuplicateTotalCapSpec
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaInnerTimerFrame
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Alive.IdleOn
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Conn.RtoMs

/-! # TcpLayerTopCloseArriveAckSyncSpec: accept_ack_stage_core: the ACK stage of accept_ack on a synchronized row -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveSyncSpec TcpLayerTopCloseArriveAckSpec
open TcpLayerTopCloseArriveCcSpec TcpLayerTopCloseArriveUnaSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveAckSyncSpec

/-- Flight bounds and the actual ACK receipt before and after FIN settlement. -/
structure AcceptAckFlightPost {B E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (law : PoolProofs.Lawful eR eM) (before row after : conn.Conn B E) (ack : U64) : Prop where
  rowFlight : PlanningFlightWf law row
  afterFin : PlanningFlightWf law after
  acknowledgement : ∃ acknowledged : conn.Conn B E,
    AckStageFlightPost law before acknowledged ack ∧ row.flight = acknowledged.flight
  /-- Output owed stays owed: `advance_una_inner` and `update_window_scaled` only set `owes`. -/
  owed : before.owes = true → row.owes = true

/-- The ACK stage only sets `owes` (`Conn::advance_una_inner` when `Flight::acknowledge` asks
for output). -/
theorem AckStageFlightPost.owed {B E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {law : PoolProofs.Lawful eR eM} {before after : conn.Conn B E} {ack : U64}
    (post : AckStageFlightPost law before after ack) (owed : before.owes = true) :
    after.owes = true := by
  have changes := post.changes
  split at changes
  · obtain ⟨pending, -, owes⟩ := changes
    rw [owes]
    split
    · rfl
    · exact owed
  · rw [changes.2]
    exact owed

/-- Preparing the first ACK can change the advertised window and mask without
changing the inputs the flight acknowledgement reads. -/
theorem AcceptAckFlightPost.of_before_reads {B E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {law : PoolProofs.Lawful eR eM} {before prepared row after : conn.Conn B E} {ack : U64}
    (post : AcceptAckFlightPost law prepared row after ack)
    (flight : prepared.flight = before.flight) (una : prepared.send.una = before.send.una)
    (owed : prepared.owes = before.owes) :
    AcceptAckFlightPost law before row after ack := by
  obtain ⟨acknowledged, stage, tracked⟩ := post.acknowledgement
  refine ⟨post.rowFlight, post.afterFin, ⟨acknowledged, ⟨stage.wf, ?_⟩, tracked⟩,
    fun before => post.owed (owed.trans before)⟩
  simpa only [flight, una, owed] using stage.changes

section SyncAck
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The walk of `accept_ack` up to `after_ack`: the ACK stage's row `r`, the facts
`accept_ack_stage_detail_spec` states about it, and the row facts `accept_ack_sync_detail_spec`
carries through `after_ack`. -/
theorem accept_ack_stage_core
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ack : U64)
    (hir : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
              c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (flightWf : PlanningFlightWf lwE c)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (_huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits) :
    ∃ (step : arrive.Step) (c' r : conn.Conn B E),
      (arrive.Conn.accept_ack iR iM eR eM c seg sack sack_len ack = ok (step, c') ∧
      r.state = c.state ∧ r.now = c.now ∧ AcceptAckFlightPost lwE c r c' ack ∧ r.ack_owed = c.ack_owed ∧
      r.reports = c.reports ∧ r.send.fin = c.send.fin ∧ r.keep_alive_owed = c.keep_alive_owed ∧
      r.timers.ack = c.timers.ack ∧ r.timers.persist = c.timers.persist ∧
      (r.timers.time_wait = c.timers.time_wait ∧ r.incarnation.tw_at_far = c.incarnation.tw_at_far ∧
        (r.timers.wake.val = min r.timers.retransmit.val
          (min r.timers.ack.val (min r.timers.time_wait.val
            (min r.timers.persist.val r.timers.idle.val))) ∨
         r.timers = c.timers)) ∧
      (¬ c.send.una.val < ack.val →
        r.rtt = c.rtt ∧ r.reopen = c.reopen ∧
        (r.send_cold.urgent = c.send_cold.urgent ∧
          r.send_cold.urgent_active = c.send_cold.urgent_active) ∧
        ((r.timers.retransmit = c.timers.retransmit ∨
           r.timers.retransmit = core.num.U64.saturating_add c.now (TcpEffect.rtoMs c)) ∧
          (c.timers.retransmit ≠ seq.FAR →
            c.timers.retransmit.val ≤ r.timers.retransmit.val)) ∧
        (ackClocks r.retrans = ackClocks c.retrans ∨ ackClocks r.retrans = (c.now, c.now)) ∧
        (r.retrans.probe_since = c.retrans.probe_since ∨ r.retrans.probe_since = seq.FAR) ∧
        (r.outstanding_since = c.outstanding_since ∨ r.outstanding_since = c.now) ∧
        (c.idle = .Off → r.timers.idle = c.timers.idle ∧ r.keep_alive_at = c.keep_alive_at ∧
          r.user_timeout_at = c.user_timeout_at) ∧
        (c.idle = .On → r.keep_alive_at = keepAliveVal r ∧ r.user_timeout_at = userTimeoutVal r ∧
          r.timers.idle.val = min (keepAliveVal r).val (userTimeoutVal r).val)) ∧
      (¬ c.send.una.val < ack.val →
        ∃ (mw : U64) (before : conn.Conn B E),
          mw.val = max c.send.max_window.val (seg.window.val * 2 ^ c.agreed.send_shift.val) ∧
          (do
            let initialRow := { c with incarnation.send := { c.send with max_window := mw }, recovery_exit := none }
            let (prepared, _) ← if (sack_len > 0#u8) &&
                (match c.agreed.sack with | .Off => false | .On => true) then
              do
                let (found, next) ← arrive.Conn.ingest_sack_blocks iR iM eR eM initialRow sack sack_len
                  ((ack = c.send.una) && (c.congestion.duplicate_acks < 2#u64))
                ok (next, found)
              else ok (initialRow, false)
            if (match c.agreed.ecn with | .Off => false | .On => true) &&
                ((seg.flags &&& arrive.ECE) != 0#u8) then
              arrive.Conn.handle_ece iR iM eR eM prepared
              else ok prepared) = ok before ∧
          before.send.una = c.send.una ∧ before.send.max = c.send.max ∧
          before.send.iss = c.send.iss ∧
          before.karn = c.karn ∧ before.settings.algorithm = c.settings.algorithm ∧
          before.send_cold = { c.send_cold with ep_seg_sent := before.send_cold.ep_seg_sent } ∧
          EceAckFrame c.congestion before.congestion ∧
          AckDuplicateOutcome before r seg ack
            ((match c.agreed.ecn with | .Off => false | .On => true) &&
              ((seg.flags &&& arrive.ECE) != 0#u8))) ∧
      (c.send.iss.val < c.send.una.val → c.send.una.val < ack.val →
        AckAdvancingKarn c r ack ∧ AckRttObservation iR iM eR eM c seg.stamps ack r.rtt hvalid) ∧
      (c.send.una.val < ack.val → ack = c.send.max →
        ((((match c.agreed.ecn with | .Off => false | .On => true) &&
          ((seg.flags &&& arrive.ECE) != 0#u8)) = false ∧ c.ecn.timer_hold = true) ∨
          r.ecn.timer_hold = true) →
        (core.num.U64.saturating_add r.now (TcpEffect.rtoMs r)).val ≤ r.timers.retransmit.val) ∧
      (c.send.una.val < ack.val →
        AckAdvancingTimers c r ack ((match c.agreed.ecn with | .Off => false | .On => true) &&
          ((seg.flags &&& arrive.ECE) != 0#u8))) ∧
      (let finAcked : Bool := match c.send.fin with
         | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
         | _ => false
       (finAcked = false → step = .Go ∧ c' = r) ∧
       (finAcked = true → c.state = .FinWait1 → AfterAckFinWait1 r step c') ∧
       (finAcked = true → c.state = .Closing → step = .Go ∧
         ∃ tm : conn.Timers,
           c' = { r with
             incarnation.state := .TimeWait, changed := true, incarnation.timers := tm,
             incarnation.keep_alive_at := seq.FAR, incarnation.user_timeout_at := seq.FAR,
             incarnation.tw_at_far := decide (r.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) } ∧
           tm.retransmit = seq.FAR ∧ tm.ack = seq.FAR ∧ tm.persist = seq.FAR ∧ tm.idle = seq.FAR ∧
           tm.time_wait.val = min (r.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
           tm.wake = tm.time_wait))) ∧
      arrive.Conn.after_ack iR iM eR eM r = ok (step, c') ∧
      (AckSackStage iR iM eR eM lwE c r seg ack sack sack_len ∧ AckStall c r ack) ∧
      (c.incarnation.send.una = c.incarnation.send.iss → c.send.una.val < ack.val →
        ∃ (x : conn.Conn B E) (valid : (RttProofs.config x.incarnation.rtt_config).Valid),
          x.incarnation.rtt_config = c.incarnation.rtt_config ∧
          fictionet_core.rtt.Tcp.begin_data c.incarnation.rtt = ok x.incarnation.rtt ∧
          AckRttObservation iR iM eR eM x seg.stamps ack r.incarnation.rtt valid ∧
          x.now = c.now ∧ x.incarnation.karn = c.incarnation.karn ∧
          x.incarnation.agreed = c.incarnation.agreed ∧
          x.incarnation.send_cold.ts_offset = c.incarnation.send_cold.ts_offset) ∧
      ColdMaskSound r ∧
      (r.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      CongestionWf r.congestion r.cc.cubic ∧
      (RttProofs.tcp r.rtt).Bounded ∧ (r.rtt_config = c.rtt_config ∧ r.next_rtt_config = c.next_rtt_config) ∧
      RingWf lwB r.send_buffer ∧
      (lwB.view r.send_buffer.storage).length = (lwB.view c.send_buffer.storage).length ∧
      TcpLayerSackInv.RunsInv lwE r.sacked (r.send.una.val + 1) r.send.max.val ∧
      (lwE.view r.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
      r.send.iss = c.send.iss ∧
      r.send.una = (if c.send.una.val < ack.val then ack else c.send.una) ∧
      r.send.max = c.send.max ∧
      r.send.next = (if c.send.una.val < ack.val then
        (if c.send.next < ack then ack else c.send.next) else c.send.next) ∧
      r.send.max_window.val = max c.send.max_window.val (seg.window.val * 2 ^ c.agreed.send_shift.val) ∧
      r.recv = c.recv ∧
      r.now = c.now ∧ r.ends = c.ends ∧ r.agreed = c.agreed ∧
      r.tx_base_sum = c.tx_base_sum ∧ r.tx_max_len = c.tx_max_len ∧
      r.nagle = c.nagle ∧ r.idle = c.idle ∧ r.ts_recent = c.ts_recent ∧
      r.last_ack_sent = c.last_ack_sent ∧ r.last_send = c.last_send ∧
      r.ack_delay_ms = c.ack_delay_ms ∧ r.opened = c.opened ∧ r.isn = c.isn ∧
      r.probes_unanswered = c.probes_unanswered ∧ r.bound = c.bound ∧ r.reset = c.reset ∧
      r.keep_alive_ms = c.keep_alive_ms ∧ r.user_timeout_ms = c.user_timeout_ms ∧
      r.last_heard = c.last_heard ∧ r.keep_alive_from = c.keep_alive_from ∧
      r.soft_error = c.soft_error ∧ r.generation = c.generation ∧
      r.tos = c.tos ∧ r.hop_limit = c.hop_limit ∧ r.challenge = c.challenge ∧
      r.recv_cold = c.recv_cold ∧ r.settings.algorithm = c.settings.algorithm ∧
      r.offer_timestamps = c.offer_timestamps ∧
      r.settings = c.settings ∧ r.settings.r2_ms = c.settings.r2_ms ∧
      r.retrans.r2_syn_ms = c.retrans.r2_syn_ms ∧
      r.retrans.probe_seen = c.retrans.probe_seen ∧
      r.retrans.negative_advice_owed = c.retrans.negative_advice_owed ∧
      r.send_cold.urgent = c.send_cold.urgent ∧ r.send_cold.path_mss = c.send_cold.path_mss ∧
      r.send_cold.ts_bytes_at = c.send_cold.ts_bytes_at ∧
      r.send_cold.ts_bytes = c.send_cold.ts_bytes ∧
      r.send_cold.ts_offset = c.send_cold.ts_offset ∧
      r.ecn.enabled = c.ecn.enabled ∧ r.ecn.ece_owed = c.ecn.ece_owed ∧
      r.has_rx_ack_window = true ∧ r.last_rx_ack_window = seg.window ∧
      ((c.send.una.val ≤ ack.val →
          ∃ pos : U64, seq.lift_seq c.recv.next seg.seq = ok pos ∧
            ((TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
              (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
               TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = true →
              r.send.window.val = seg.window.val * 2 ^ c.agreed.send_shift.val ∧
              r.send.wl1 = pos ∧ r.send.wl2 = ack) ∧
            ((TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
              (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
               TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = false →
              r.send.window.val = (if c.send.wl1 = pos ∧ c.send.wl2 = ack then c.send.window.val
                else c.send.window.val - (ack.val - c.send.una.val)) ∧
              r.send.wl1 = c.send.wl1 ∧ r.send.wl2 = c.send.wl2)) ∧
        (ack.val < c.send.una.val →
          r.send.window = c.send.window ∧ r.send.wl1 = c.send.wl1 ∧ r.send.wl2 = c.send.wl2) ∧
        (c.send.una.val < ack.val →
          r.send_buffer.len.val = c.send_buffer.len.val -
            (min ack.val (match c.send.fin with
              | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
              max c.send.una.val (c.send.iss.val + 1)) ∧
          ∀ k, k < r.send_buffer.len.val →
            ringByteAt lwB r.send_buffer k = ringByteAt lwB c.send_buffer
              ((min ack.val (match c.send.fin with
                | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
                max c.send.una.val (c.send.iss.val + 1)) + k)) ∧
        (¬ c.send.una.val < ack.val → r.send_buffer = c.send_buffer)) ∧
      (c.send.una.val < ack.val → ack.val < c.send.max.val →
        AckRtoArmed c r) ∧
      AckProbeAnswer c r ∧
      (c.send.una.val < ack.val → AckKarnKept c r ack) ∧
      (c.send.una.val < ack.val → AckAdvancingKarn c r ack) ∧
      r.recv_buffer = c.recv_buffer ∧ r.early = c.early ∧
      AckHoldSource c r ∧ r.congestion.repair = c.congestion.repair ∧
      r.congestion.mss = c.congestion.mss ∧
      ((c.ecn.timer_hold = true → r.ecn.timer_hold = true) ∧
      (r.send.window = 0#u64 → r.retrans.probe_since = seq.FAR) ∧
      (¬ c.send.una.val < ack.val →
        r.timers.retransmit = c.timers.retransmit ∨ r.ecn.timer_hold = true) ∧
      (c.send.una.val < ack.val → ack = c.send.max → r.ecn.timer_hold = false →
        r.timers.retransmit = seq.FAR) ∧
      (∃ (mw : U64) (sk1 : assemble.Runs E),
        mw.val = max c.send.max_window.val (seg.window.val * 2 ^ c.agreed.send_shift.val) ∧
        ((((sack_len > 0#u8) && (match c.agreed.sack with | .Off => false | .On => true)) = false ∧
            sk1 = c.sacked) ∨
          (((sack_len > 0#u8) && (match c.agreed.sack with | .Off => false | .On => true)) = true ∧
            ∃ (learned : Bool) (c1 : conn.Conn B E),
              arrive.Conn.ingest_sack_blocks iR iM eR eM
                ({ c with incarnation.send := { c.send with max_window := mw }, recovery_exit := none } : conn.Conn B E)
                sack sack_len ((ack = c.send.una) && (c.congestion.duplicate_acks < 2#u64)) =
                ok (learned, c1) ∧ sk1 = c1.sacked)) ∧
        (¬ c.send.una.val < ack.val → r.sacked = sk1) ∧
        (c.send.una.val < ack.val →
          assemble.Runs.prune_below eR eM sk1 ack = ok r.sacked ∨
            (r.sacked = sk1 ∧ sk1.len.val = 0)))) ∧
      (¬ c.send.una.val < ack.val → r.congestion.recovery ≠ .Fast →
        r.incarnation.resend = c.incarnation.resend ∧
          r.send_cold.timer_resent_end = c.send_cold.timer_resent_end ∧
          r.congestion.recovery = c.congestion.recovery) := by
    have hlim62 : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
    have hw_lt : seg.window.val < 65536 := by
      have hb := seg.window.hBounds; simp [UScalarTy.numBits] at hb; omega
    have hcast_w : (core.convert.num.FromU64U16.from seg.window).val = seg.window.val := by
      change (UScalar.cast .U64 seg.window).val = seg.window.val
      rw [UScalar.cast_val_eq]; simp [UScalarTy.numBits]; omega
    obtain ⟨offered, hoff, hoffv, -⟩ := ok_of_spec
      (UScalar.ShiftLeft_spec (x := core.convert.num.FromU64U16.from seg.window)
        (y := c.agreed.send_shift) (UScalar.size .U64) (by simp [UScalarTy.numBits]; omega) rfl)
    have hoff_eq : offered.val = seg.window.val * 2 ^ c.agreed.send_shift.val := by
      rw [hoffv, hcast_w, Nat.shiftLeft_eq]
      have hpow : 2 ^ c.agreed.send_shift.val ≤ 2 ^ 14 := Nat.pow_le_pow_right (by omega) hsh
      exact Nat.mod_eq_of_lt (by rw [UScalar.size_def]; simp [UScalarTy.numBits]; nlinarith)
    set mw' : U64 := if offered > c.send.max_window then offered else c.send.max_window
    have hmw_ok : (if offered > c.send.max_window then ok offered else ok c.send.max_window) = ok mw' := by
      dsimp only [mw']; split <;> rfl
    have hmw_val : mw'.val = max c.send.max_window.val (seg.window.val * 2 ^ c.agreed.send_shift.val) := by
      dsimp only [mw']; split
      · rename_i h; have : c.send.max_window.val < offered.val := h; omega
      · rename_i h; have : ¬ (c.send.max_window.val < offered.val) := h; omega
    -- Step 1: SACK ingestion
    let c0 : conn.Conn B E := { c with incarnation.send := { c.send with max_window := mw' }, recovery_exit := none }
    have hcms0 : ColdMaskSound c0 :=
      coldMaskSound_of_window_nz hcms rfl rfl rfl rfl rfl rfl rfl rfl id rfl rfl rfl rfl rfl rfl rfl
    set sack_on : Bool := match c.agreed.sack with | .Off => false | .On => true
    let inspectNew : Bool := (ack = c.send.una) && (c.congestion.duplicate_acks < 2#u64)
    have hs1 : ∃ (learned : Bool) (sk1 : assemble.Runs E) (segments : U64) (cm1 : U8),
        let row := { c0 with
          sacked := sk1, incarnation.send_cold.ep_seg_sent := segments, incarnation.cold_mask := cm1 }
        (if (sack_len > 0#u8) && sack_on then
          do
            let (found, next) ← arrive.Conn.ingest_sack_blocks iR iM eR eM c0 sack sack_len inspectNew
            ok (next, found)
         else ok (c0, false)) = ok (row, learned) ∧
        TcpLayerSackInv.RunsInv lwE sk1 (c.send.una.val + 1) c.send.max.val ∧
        (lwE.view sk1.rows).length = (lwE.view c.sacked.rows).length ∧
        (cm1.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        ColdMaskSound row ∧
        ((((sack_len > 0#u8) && sack_on) = false ∧ sk1 = c.sacked) ∨
          (((sack_len > 0#u8) && sack_on) = true ∧
            ∃ c1 : conn.Conn B E,
              arrive.Conn.ingest_sack_blocks iR iM eR eM c0 sack sack_len inspectNew =
                ok (learned, c1) ∧ sk1 = c1.sacked)) := by
      by_cases hsl : (sack_len > 0#u8) && sack_on
      · obtain ⟨found, sk1, segments, cm1, hing, hinv1, hcap1, hdef1, hcms1⟩ :=
          ingest_sack_blocks_total_spec iR iM eR eM lwE c0 sack sack_len inspectNew hsacked huna_lim
        exact ⟨found, sk1, segments, cm1,
          by simp only [hsl, ↓reduceIte, hing, bind_ok, uncurry_apply_pair], hinv1, hcap1, hdef1, hcms1,
          Or.inr ⟨hsl, _, hing, rfl⟩⟩
      · exact ⟨false, c.sacked, c.send_cold.ep_seg_sent, c.cold_mask,
          by simp only [hsl, Bool.false_eq_true, ↓reduceIte]; rfl,
          hsacked, rfl, rfl, hcms0, Or.inl ⟨Bool.eq_false_iff.mpr hsl, rfl⟩⟩
    obtain ⟨learned, sk1, segments, cm1, hs1_ok, hsk1_inv, hsk1_cap, hdef1, hcms1, h1_src⟩ := hs1
    let self1 : conn.Conn B E := { c0 with
      sacked := sk1, incarnation.send_cold.ep_seg_sent := segments, incarnation.cold_mask := cm1 }
    -- Step 2: ECE handling
    set ecn_on : Bool := match c.agreed.ecn with | .Off => false | .On => true
    set ece_on : Bool := ecn_on && ((seg.flags &&& arrive.ECE) != 0#u8)
    have hs2 : ∃ (cm2 : U8) (tm2 : conn.Timers) (cg2 : congestion.Congestion)
        (ecn2 : conn.EcnState) (cb2 : congestion.Cubic),
        (if ece_on then arrive.Conn.handle_ece iR iM eR eM self1 else ok self1) =
        ok { self1 with
              incarnation.cold_mask := cm2, incarnation.timers := tm2, incarnation.congestion := cg2, incarnation.ecn := ecn2,
              incarnation.cc := { self1.cc with cubic := cb2 } } ∧
        CongestionWf cg2 cb2 ∧
        (cm2.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        ColdMaskSound { self1 with
              incarnation.cold_mask := cm2, incarnation.timers := tm2, incarnation.congestion := cg2, incarnation.ecn := ecn2,
              incarnation.cc := { self1.cc with cubic := cb2 } } ∧
        ecn2.enabled = c.ecn.enabled ∧ ecn2.ece_owed = c.ecn.ece_owed ∧
        tm2.persist = c.timers.persist ∧ tm2.ack = c.timers.ack ∧
        tm2.time_wait = c.timers.time_wait ∧
        (tm2.wake.val = min tm2.retransmit.val
          (min tm2.ack.val (min tm2.time_wait.val (min tm2.persist.val tm2.idle.val))) ∨
         tm2 = c.timers) ∧
        tm2.idle = c.timers.idle ∧
        (tm2.retransmit = c.timers.retransmit ∨
         tm2.retransmit = core.num.U64.saturating_add c.now (TcpEffect.rtoMs c)) ∧
        (c.timers.retransmit ≠ seq.FAR → c.timers.retransmit.val ≤ tm2.retransmit.val) ∧
        EceAckFrame c.congestion cg2 ∧
        (ece_on = false → tm2 = c.timers ∧ ecn2 = c.ecn) ∧
        (c.ecn.timer_hold = true → ecn2.timer_hold = true) ∧
        (tm2.retransmit = c.timers.retransmit ∨ ecn2.timer_hold = true) := by
      by_cases he : ece_on
      · obtain ⟨cm2, tm2, cg2, ecn2, cb2, hhe, hwf2, hdef2, hcms2, hack2, htw2, hpersist, hidle2,
          hrt2, hwake2, he1, he2, hdeadline, hframe⟩ := handle_ece_total_frame_spec iR iM eR eM self1 hwf
        exact ⟨cm2, tm2, cg2, ecn2, cb2, by simp only [he, ↓reduceIte, hhe],
          hwf2, hdef2.trans hdef1, hcms2 hcms1, he1, he2, hpersist, hack2, htw2, hwake2, hidle2, hrt2, (fun finite => hdeadline (Or.inl finite)), hframe,
          fun off => absurd (he.symm.trans off) (by decide), (handle_ece_hold hhe).2.1,
          handle_ece_rearm_held hhe⟩
      · exact ⟨cm1, c.timers, c.congestion, c.ecn, c.cc.cubic,
          by simp only [he, Bool.false_eq_true, ↓reduceIte]; rfl, hwf, hdef1, hcms1, rfl, rfl, rfl, rfl, rfl,
          Or.inr rfl, rfl, Or.inl rfl, fun _ => Nat.le_refl _, TcpLayerTopCloseArriveAckSpec.EceAckFrame.refl _,
          fun _ => ⟨rfl, rfl⟩, id, Or.inl rfl⟩
    obtain ⟨cm2, tm2, cg2, ecn2, cb2, hs2_ok, hwf2, hdef2, hcms2, he2_1, he2_2, h2_persist, h2_ack,
      h2_tw, h2_wake, h2_idle, h2_rt, h2_deadline, h2_frame, h2_off, h2_mono, h2_rearm⟩ := hs2
    let self2 : conn.Conn B E := { self1 with
      incarnation.cold_mask := cm2, incarnation.timers := tm2, incarnation.congestion := cg2,
      incarnation.ecn := ecn2, incarnation.cc := { self1.cc with cubic := cb2 } }
    have flightBefore : RowFlightWf lwE self2 := flightWf.bounds
    -- The ACK advances SND.UNA, counts a duplicate, or keeps the row.

    obtain ⟨acked, hs3_ok, ackedMask, ackedDeferred, ackedCongestion, h3_bd, h3_rcfg, h3_bwf, h3_bcap,
      h3_sk, h3_skcap, h3_st, stageFlight, h3_ao, h3_na, h3_id, h3_kao, h3_tsr, h3_now,
      h3_las, h3_ls, h3_ad, h3_en, h3_tbs, h3_tml, h3_ag, h3_iss, h3_una, h3_nxt,
      h3_max, h3_mw, h3_fin, h3_rcv, h3_op, h3_isn, h3_pu, h3_bnd, h3_rst,
      h3_kam, h3_utm, h3_lh, h3_kaf, h3_se, h3_gen, h3_tos, h3_hl, h3_rep, h3_ch,
      h3_rcold, h3_alg, h3_ots, h3_r1m, h3_r2m, h3_r2sm, h3_ps, h3_nao,
      ackedUrgent, ackedPath, ackedBytesAt, ackedBytes, ackedOffset, h3_e1, h3_e2, h3_persist, h3_ack,
      h3_tw, h3_twf, h3_wake,
      h3_win, h3_wl1, h3_wl2, h3_buf_adv, h3_buf_keep, h3_same, ackedDuplicate, h3_deadline, h3_pa, ackedRepair, ackedMss,
      h3_hold, h3_stop, h3_prune, h3_skkeep, h3_ecnAdv, h3_dupRun, h3_owner⟩ :=
      ack_stage_spec iR iM eR eM lwB lwE c seg ack mw' ece_on learned sk1 segments cm1 cm2 tm2 cg2 ecn2 cb2
        hir.2 hcms2 hsend_buf flightWf hsk1_inv hsk1_cap hiss_lo hiss_hi huna_ge hmax_lim hflight_usize hwf2
        hvalid hbound hdef2 he2_1 he2_2 h2_persist h2_ack h2_tw h2_wake
    have advanceStage (adv : c.send.una.val < ack.val) :=
      advancing_ack_stage_spec iR iM eR eM lwB lwE self2 acked ack seg ece_on _ hs3_ok
        hcms2 hsend_buf flightBefore hsk1_inv hiss_lo hiss_hi huna_ge hir.2 hmax_lim hwf2
        hvalid hbound hflight_usize adv
    have ackedFloor : seq.CYCLE.val ≤ acked.send.una.val := by
      rw [h3_una]
      split <;> rename_i branch <;> omega
    have ackedCeiling : acked.send.max.val ≤ seq.LIMIT.val := by rw [h3_max]; exact hmax_lim
    obtain ⟨cm3, cg3, cc3, sc3, resend3, ecn3, re3, recoveryRun, h3_cms, h3_wf, recoveryDeferred,
      recoveryKept, keptEnabled, keptEceOwed, keptTimerHold,
      keptUrgent, keptActive, keptPath, keptBytesAt, keptBytes, keptOffset, sackRepair, sackMss⟩ :=
      ack_sack_stage_spec iR iM eR eM lwE acked self2.send.una ack
        ((sack_len > 0#u8) && sack_on) ece_on (decide (self2.incarnation.send.una < ack)) ackedMask h3_sk ackedFloor ackedCeiling ackedCongestion
    let self3 := { acked with
      incarnation.cold_mask := cm3, incarnation.congestion := cg3, incarnation.cc := cc3,
      incarnation.send_cold := sc3, incarnation.resend := resend3, incarnation.ecn := ecn3,
      recovery_exit := re3 }
    have h3_def := recoveryDeferred.trans ackedDeferred
    have h3_scu := keptUrgent.trans ackedUrgent
    have h3_scpm := keptPath.trans ackedPath
    have h3_sctba := keptBytesAt.trans ackedBytesAt
    have h3_sctb := keptBytes.trans ackedBytes
    have h3_scto := keptOffset.trans ackedOffset
    have h3_duplicate (notAdvancing : ¬ c.send.una.val < ack.val) :
        AckDuplicateOutcome self2 self3 seg ack ece_on :=
      ack_duplicate_after_sack self2 acked self3 seg ack ece_on rfl recoveryKept (ackedDuplicate notAdvancing).1
    have h3_rcv : self3.recv = c.recv := h3_rcv
    have h3_max : self3.send.max = c.send.max := h3_max
    have h3_win : self3.send.window = c.send.window := h3_win
    -- Step 4: take_window (the update of §3.10.7.4, else the shrink that keeps the right
    -- edge, with `zwp_acked` when the shrink leaves the window zero)
    let s3_rx : conn.Conn B E := { self3 with incarnation.has_rx_ack_window := true, incarnation.last_rx_ack_window := seg.window }
    have hs4 : ∃ (w4 wl1_4 wl2_4 : U64) (cm4 : U8) (pa4 : conn.Answered) (os4 : U64)
        (ret4 : conn.RetransLimits) (owes4 : Bool),
        (if (self2.send.una <= ack) && (ack <= self3.send.max) then do
          let position ← seq.lift_seq self3.recv.next seg.seq
          arrive.Conn.take_window iR iM eR eM s3_rx position self2.send.una ack offered
         else ok s3_rx) =
        ok { s3_rx with
          owes := owes4
          incarnation.send := { self3.send with window := w4, wl1 := wl1_4, wl2 := wl2_4 }
          incarnation.cold_mask := cm4, incarnation.probe_answered := pa4, incarnation.outstanding_since := os4, incarnation.retrans := ret4 } ∧
        (c.send.una.val ≤ ack.val →
          ∃ pos : U64, seq.lift_seq c.recv.next seg.seq = ok pos ∧
            ((TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
              (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
               TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = true →
              w4.val = seg.window.val * 2 ^ c.agreed.send_shift.val ∧ wl1_4 = pos ∧ wl2_4 = ack) ∧
            ((TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
              (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
               TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = false →
              w4.val = (if c.send.wl1 = pos ∧ c.send.wl2 = ack then c.send.window.val
                else c.send.window.val - (ack.val - c.send.una.val)) ∧
              wl1_4 = c.send.wl1 ∧ wl2_4 = c.send.wl2)) ∧
        (ack.val < c.send.una.val → w4 = c.send.window ∧ wl1_4 = c.send.wl1 ∧ wl2_4 = c.send.wl2) ∧
        ((cm4 = self3.cold_mask ∧ pa4 = self3.probe_answered ∧ os4 = self3.outstanding_since ∧
            ret4 = self3.retrans) ∨
          (w4 = 0#u64 ∧
            (cm4.val &&& conn.COLD_DEFERRED.val) = (self3.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
            ret4.r2_syn_ms = self3.retrans.r2_syn_ms ∧ ret4.probe_seen = self3.retrans.probe_seen ∧
            ret4.negative_advice_owed = self3.retrans.negative_advice_owed ∧
            (ret4.r1_advised = true → self3.retrans.r1_advised = true) ∧
            (pa4 = self3.probe_answered ∨
              (pa4 = conn.Answered.Yes ∧ self3.retrans.probe_seen = true)))) ∧
        (¬ self3.send.iss.val < self3.send.una.val →
          ackClocks ret4 = ackClocks self3.retrans ∧
          ret4.r1_advised = self3.retrans.r1_advised ∧ os4 = self3.outstanding_since ∧
          ret4.retransmissions = self3.retrans.retransmissions) ∧
        (self3.owes = true → owes4 = true) := by
      by_cases huw : (self2.send.una <= ack) && (ack <= self3.send.max)
      · obtain ⟨i2, hi2, _⟩ := ok_of_spec (lift_seq_spec self3.recv.next seg.seq (by rw [h3_rcv]; omega))
        have hle : c.send.una.val ≤ ack.val := by
          have h := huw; simp only [self2, self1, c0, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
        have hu2 : self2.send.una = c.send.una := by simp only [self2, self1, c0]
        have hi2' : seq.lift_seq c.recv.next seg.seq = ok i2 := by rw [← h3_rcv]; exact hi2
        have hwl1 : s3_rx.send.wl1 = c.send.wl1 := h3_wl1
        have hwl2 : s3_rx.send.wl2 = c.send.wl2 := h3_wl2
        have hua : self2.send.una.val ≤ ack.val := by rw [hu2]; exact hle
        obtain ⟨c4, hup, hc4⟩ := update_window_scaled_spec iR iM eR eM s3_rx i2 ack offered
        dsimp only at hc4
        obtain ⟨hkept, hshr⟩ := take_window_spec iR iM eR eM s3_rx c4 i2 self2.send.una ack offered hua hup
        by_cases hnew : (TcpProtoSpec.lt32 (UInt32.ofNat s3_rx.send.wl1.val) (UInt32.ofNat i2.val) ||
            (decide (UInt32.ofNat s3_rx.send.wl1.val = UInt32.ofNat i2.val) &&
             TcpProtoSpec.le32 (UInt32.ofNat s3_rx.send.wl2.val) (UInt32.ofNat ack.val))) = true
        · simp only [hnew, ↓reduceIte] at hc4
          subst hc4
          have hk := hkept ⟨rfl, rfl⟩
          refine ⟨offered, i2, ack, self3.cold_mask, self3.probe_answered, self3.outstanding_since,
            self3.retrans,
            (if offered > s3_rx.incarnation.send.window then
              (if s3_rx.flight.retry_end != 0#u64 then true else s3_rx.owes) else s3_rx.owes),
            by simp only [huw, ↓reduceIte, hi2, bind_ok, hk]; rfl,
            fun _ => ⟨i2, hi2', fun _ => ⟨hoff_eq, rfl, rfl⟩, fun hf => ?_⟩,
            fun h => absurd hle (by omega), Or.inl ⟨rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl, rfl⟩,
              fun owed => by split <;> (try split) <;> first | rfl | exact owed⟩
          rw [hwl1, hwl2] at hnew
          rw [hnew] at hf; cases hf
        · simp only [hnew, Bool.false_eq_true, ↓reduceIte] at hc4
          subst hc4
          rw [hwl1, hwl2] at hnew
          have hnotT : ∀ (h : (TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat i2.val) ||
              (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat i2.val) &&
               TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = true), False :=
            fun h => hnew h
          by_cases hk : s3_rx.send.wl1 = i2 ∧ s3_rx.send.wl2 = ack
          · have hkc : c.send.wl1 = i2 ∧ c.send.wl2 = ack := ⟨hwl1 ▸ hk.1, hwl2 ▸ hk.2⟩
            refine ⟨self3.send.window, self3.send.wl1, self3.send.wl2, self3.cold_mask,
              self3.probe_answered, self3.outstanding_since, self3.retrans, self3.owes,
              by simp only [huw, ↓reduceIte, hi2, bind_ok, hkept hk]; rfl,
              fun _ => ⟨i2, hi2', fun ht => (hnotT ht).elim,
                fun _ => ⟨by simp only [hkc.1, hkc.2, and_self, ↓reduceIte]; rw [h3_win], h3_wl1, h3_wl2⟩⟩,
              fun h => absurd hle (by omega), Or.inl ⟨rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl, rfl⟩, id⟩
          · have hkc : ¬ (c.send.wl1 = i2 ∧ c.send.wl2 = ack) := fun h => hk ⟨hwl1 ▸ h.1, hwl2 ▸ h.2⟩
            obtain ⟨w, hwv, hnz, hz⟩ := hshr hk
            have hwv' : w.val = c.send.window.val - (ack.val - c.send.una.val) := by
              rw [hwv, hu2]; rw [show s3_rx.send.window = c.send.window from h3_win]
            by_cases hw0 : w.val = 0
            · by_cases acked : self3.send.iss.val < self3.send.una.val
              · obtain ⟨cm, hzwp, hdef, -⟩ :=
                  zwp_acked_spec iR iM eR eM { s3_rx with incarnation.send := { s3_rx.send with window := w } } acked
                refine ⟨w, self3.send.wl1, self3.send.wl2, cm,
                  (if self3.retrans.probe_seen then conn.Answered.Yes else self3.probe_answered),
                  self3.now,
                  { self3.retrans with
                    una_since := self3.now,
                    retry_since := self3.now,
                    probe_since := seq.FAR,
                    retransmissions := 0#u8,
                    r1_advised := false }, self3.owes,
                  by simp only [huw, ↓reduceIte, hi2, bind_ok, hz hw0, hzwp]; rfl,
                  fun _ => ⟨i2, hi2', fun ht => (hnotT ht).elim,
                    fun _ => ⟨by simp only [hkc, ↓reduceIte]; exact hwv', h3_wl1, h3_wl2⟩⟩,
                  fun h => absurd hle (by omega),
                  Or.inr ⟨UScalar.eq_of_val_eq (by rw [hw0]; rfl), hdef, rfl, rfl, rfl,
                    (fun h => by cases h), ?_⟩, fun h => (h acked).elim, id⟩
                cases hs : self3.retrans.probe_seen
                · exact Or.inl (by simp [hs])
                · exact Or.inr ⟨by simp [hs], rfl⟩
              · obtain ⟨cm, hzwp, hdef, -⟩ :=
                  zwp_acked_before_syn_ack iR iM eR eM
                    { s3_rx with incarnation.send := { s3_rx.send with window := w } }
                    (Nat.le_of_not_gt acked)
                refine ⟨w, self3.send.wl1, self3.send.wl2, cm, self3.probe_answered,
                  self3.outstanding_since, { self3.retrans with probe_since := seq.FAR }, self3.owes,
                  by simp only [huw, ↓reduceIte, hi2, bind_ok, hz hw0, hzwp]; rfl,
                  fun _ => ⟨i2, hi2', fun ht => (hnotT ht).elim,
                    fun _ => ⟨by simp only [hkc, ↓reduceIte]; exact hwv', h3_wl1, h3_wl2⟩⟩,
                  fun h => absurd hle (by omega),
                  Or.inr ⟨UScalar.eq_of_val_eq (by rw [hw0]; rfl), hdef, rfl, rfl, rfl, id, Or.inl rfl⟩, fun _ => ⟨rfl, rfl, rfl, rfl⟩, id⟩
            · refine ⟨w, self3.send.wl1, self3.send.wl2, self3.cold_mask,
                self3.probe_answered, self3.outstanding_since, self3.retrans, self3.owes,
                by simp only [huw, ↓reduceIte, hi2, bind_ok, hnz hw0]; rfl,
                fun _ => ⟨i2, hi2', fun ht => (hnotT ht).elim,
                  fun _ => ⟨by simp only [hkc, ↓reduceIte]; exact hwv', h3_wl1, h3_wl2⟩⟩,
                fun h => absurd hle (by omega), Or.inl ⟨rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl, rfl⟩, id⟩
      · have hnot : ¬ c.send.una.val ≤ ack.val := by
          intro hle
          apply huw
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          have hm : ack.val ≤ self3.send.max.val := by rw [h3_max]; exact hir.2
          simp only [self2, self1, c0]
          exact ⟨hle, hm⟩
        exact ⟨self3.send.window, self3.send.wl1, self3.send.wl2, self3.cold_mask,
          self3.probe_answered, self3.outstanding_since, self3.retrans, self3.owes,
          by simp only [huw, Bool.false_eq_true, ↓reduceIte]; rfl,
          fun h => absurd h hnot, fun _ => ⟨h3_win, h3_wl1, h3_wl2⟩, Or.inl ⟨rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl, rfl⟩, id⟩
    obtain ⟨w4, wl1_4, wl2_4, cm4, pa4, os4, ret4, owes4, hs4_ok, h4_upd, h4_low, h4_zwp, ret4_before_syn,
      owes4Kept⟩ := hs4
    let self4 : conn.Conn B E := { s3_rx with
      owes := owes4,
      incarnation.send := { self3.send with window := w4, wl1 := wl1_4, wl2 := wl2_4 },
      incarnation.cold_mask := cm4, incarnation.probe_answered := pa4, incarnation.outstanding_since := os4, incarnation.retrans := ret4 }
    -- Step 5: zwp_acked (refreshes cold_mask whenever self3.window = 0 || w4 = 0!)
    have hs5 : ∃ (cm5 : U8) (pa5 : conn.Answered) (os5 : U64) (ret5 : conn.RetransLimits),
        (if (self3.send.window = 0#u64) || (self4.send.window = 0#u64) then
          alive.Conn.zwp_acked iR iM eR eM self4
         else ok self4) =
        ok { self4 with incarnation.cold_mask := cm5, incarnation.probe_answered := pa5, incarnation.outstanding_since := os5, incarnation.retrans := ret5 } ∧
        (cm5.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        ColdMaskSound { self4 with incarnation.cold_mask := cm5, incarnation.probe_answered := pa5, incarnation.outstanding_since := os5, incarnation.retrans := ret5 } ∧
        ret5.r2_syn_ms = c.retrans.r2_syn_ms ∧ ret5.probe_seen = c.retrans.probe_seen ∧
        ret5.negative_advice_owed = c.retrans.negative_advice_owed ∧
        (ackClocks ret5 = ackClocks self3.retrans ∨ ackClocks ret5 = (c.now, c.now)) ∧
        (ret5.probe_since = self3.retrans.probe_since ∨ ret5.probe_since = seq.FAR) ∧
        (os5 = self3.outstanding_since ∨ os5 = c.now) ∧
        (ret5.r1_advised = true → self3.retrans.r1_advised = true) ∧
        ((self3.send.window = 0#u64 ∨ w4 = 0#u64) → ret5.probe_since = seq.FAR) ∧
        (pa5 = self3.probe_answered ∨ (pa5 = conn.Answered.Yes ∧ c.retrans.probe_seen = true)) ∧
        (self4.send.iss.val < self4.send.una.val →
          w4 = 0#u64 → c.retrans.probe_seen = true → pa5 = conn.Answered.Yes) ∧
        (let probe := self4.send.iss.val < self4.send.una.val ∧
            (self3.send.window = 0#u64 ∨ w4 = 0#u64)
         (probe → ret5.retry_since = c.now ∧ ret5.retransmissions = 0#u8 ∧
           ret5.r1_advised = false) ∧
         (¬ probe → ret5.retry_since = self3.retrans.retry_since ∧
           ret5.retransmissions = self3.retrans.retransmissions)) := by
      have hpa4 : pa4 = self3.probe_answered ∨
          (pa4 = conn.Answered.Yes ∧ c.retrans.probe_seen = true) := by
        rcases h4_zwp with ⟨-, h, -⟩ | ⟨-, -, -, -, -, -, h⟩
        · exact Or.inl h
        · exact h.imp id (fun ⟨yes, seen⟩ => ⟨yes, h3_ps.symm.trans seen⟩)
      have hdef4 : (cm4.val &&& conn.COLD_DEFERRED.val) =
          (self3.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
        rcases h4_zwp with ⟨h, -⟩ | ⟨-, h, -⟩
        · rw [h]
        · exact h
      have hret4 : ret4.r2_syn_ms = c.retrans.r2_syn_ms ∧ ret4.probe_seen = c.retrans.probe_seen ∧
          ret4.negative_advice_owed = c.retrans.negative_advice_owed := by
        rcases h4_zwp with ⟨-, -, -, h⟩ | ⟨-, -, syn, seen, advice, -⟩
        · rw [h]; exact ⟨h3_r2sm, h3_ps, h3_nao⟩
        · exact ⟨syn.trans h3_r2sm, seen.trans h3_ps, advice.trans h3_nao⟩
      by_cases hz : (self3.send.window = 0#u64) || (self4.send.window = 0#u64)
      · by_cases acked : self4.send.iss.val < self4.send.una.val
        · obtain ⟨cm5, hzwp, hdef5, hcms5⟩ := zwp_acked_spec iR iM eR eM self4 acked
          refine ⟨cm5,
            (if self4.retrans.probe_seen then conn.Answered.Yes else self4.probe_answered),
            self4.now,
            { self4.retrans with
              una_since := self4.now,
              retry_since := self4.now,
              probe_since := seq.FAR,
              retransmissions := 0#u8,
              r1_advised := false },
            by simp only [hz, ↓reduceIte, hzwp], hdef5.trans (hdef4.trans h3_def), hcms5,
            hret4.1, hret4.2.1, hret4.2.2, Or.inr (congrArg (fun now => (now, now)) h3_now),
            Or.inr rfl, Or.inr h3_now,
            (fun h => by cases h), fun _ => rfl, ?_, ?_, ?_⟩
          · have hseen4 : self4.retrans.probe_seen = c.retrans.probe_seen := hret4.2.1
            cases hc : c.retrans.probe_seen
            · rw [hseen4, hc]
              rcases hpa4 with h | ⟨-, h⟩
              · simp only [Bool.false_eq_true, ↓reduceIte]
                exact Or.inl h
              · rw [hc] at h; cases h
            · rw [hseen4, hc]
              exact Or.inr ⟨by simp, rfl⟩
          · intro _ _ hs
            have hseen4 : self4.retrans.probe_seen = c.retrans.probe_seen := hret4.2.1
            rw [hseen4, hs]
            simp
          · have zero : self3.send.window = 0#u64 ∨ w4 = 0#u64 := by
              simpa only [Bool.or_eq_true, decide_eq_true_eq] using hz
            exact ⟨fun _ => ⟨h3_now, rfl, rfl⟩, fun noProbe => (noProbe ⟨acked, zero⟩).elim⟩
        · obtain ⟨cm5, hzwp, hdef5, hcms5⟩ :=
            zwp_acked_before_syn_ack iR iM eR eM self4 (Nat.le_of_not_gt acked)
          obtain ⟨unaKept, r1Kept, osKept, countKept⟩ := ret4_before_syn acked
          exact ⟨cm5, pa4, os4, { ret4 with probe_since := seq.FAR },
            by simp only [hz, ↓reduceIte, hzwp]; rfl,
            hdef5.trans (hdef4.trans h3_def), hcms5, hret4.1, hret4.2.1, hret4.2.2,
            Or.inl unaKept, Or.inr rfl, Or.inl osKept,
            by change ret4.r1_advised = true → _; rw [r1Kept]; exact id,
            fun _ => rfl, hpa4, fun h => (acked h).elim,
            ⟨fun probe => (acked probe.1).elim, fun _ => ⟨congrArg Prod.snd unaKept, countKept⟩⟩⟩
      · have hw4_nz : self4.send.window ≠ 0#u64 := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hz; exact hz.2
        rcases h4_zwp with ⟨e1, e2, e3, e4⟩ | ⟨hw0, -⟩
        · subst e1 e2 e3 e4
          have hcms4 : ColdMaskSound self4 :=
            coldMaskSound_of_window_nz h3_cms rfl rfl rfl rfl rfl rfl rfl rfl
              (fun h => absurd h hw4_nz) rfl rfl rfl rfl rfl rfl rfl
          exact ⟨self3.cold_mask, self3.probe_answered, self4.outstanding_since, self3.retrans,
            by simp only [hz, Bool.false_eq_true, ↓reduceIte]; rfl,
            h3_def, hcms4, h3_r2sm, h3_ps, h3_nao, Or.inl rfl, Or.inl rfl, Or.inl rfl,
            id, fun h => (hz (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact h)).elim,
            Or.inl rfl, fun _ h => absurd h hw4_nz,
            ⟨fun probe => (hz (by simpa only [Bool.or_eq_true, decide_eq_true_eq] using probe.2)).elim,
              fun _ => ⟨rfl, rfl⟩⟩⟩
        · exact absurd hw0 hw4_nz
    obtain ⟨cm5, pa5, os5, ret5, hs5_ok, h5_def, h5_cms, h5_r2sm, h5_ps, h5_nao,
      h5_us, h5_prs, h5_os, h5_r1, h5_probe, h5_pa, h5_zero, windowStall⟩ := hs5
    let self5 : conn.Conn B E := { self4 with incarnation.cold_mask := cm5, incarnation.probe_answered := pa5, incarnation.outstanding_since := os5, incarnation.retrans := ret5 }
    -- Step 6: arm_idle if idle_on
    have hs6 : ∃ (b5 : Bool) (tm6 : conn.Timers) (ka6 ut6 : U64),
        alive.Conn.idle_on iR iM eR eM self5 = ok b5 ∧
        (if b5 then alive.Conn.arm_idle iR iM eR eM self5 else ok self5) =
        ok { self5 with incarnation.timers := tm6, incarnation.keep_alive_at := ka6, incarnation.user_timeout_at := ut6 } ∧
        tm6.persist = self5.timers.persist ∧ tm6.ack = self5.timers.ack ∧
        tm6.time_wait = self5.timers.time_wait ∧
        (tm6.wake.val = min tm6.retransmit.val
          (min tm6.ack.val (min tm6.time_wait.val (min tm6.persist.val tm6.idle.val))) ∨
         tm6 = self5.timers) ∧
        tm6.retransmit = self5.timers.retransmit ∧
        (self5.idle = .Off →
          tm6 = self5.timers ∧ ka6 = self5.keep_alive_at ∧ ut6 = self5.user_timeout_at) ∧
        (self5.idle = .On →
          ka6 = keepAliveVal self5 ∧ ut6 = userTimeoutVal self5 ∧
          tm6.idle.val = min (keepAliveVal self5).val (userTimeoutVal self5).val) := by
      have hion : alive.Conn.idle_on iR iM eR eM self5 =
          ok (match self5.idle with | .Off => false | .On => true) := by
        rw [TcpLayerIdleOn.idle_on_eq]; rfl
      cases hb : (match self5.idle with | .Off => false | .On => true) with
      | false =>
        rw [hb] at hion
        exact ⟨false, self5.timers, self5.keep_alive_at, self5.user_timeout_at,
          hion, (by simp only [Bool.false_eq_true, ↓reduceIte]), rfl, rfl, rfl, Or.inr rfl,
          rfl, (fun _ => ⟨rfl, rfl, rfl⟩), (fun hon => by rw [hon] at hb; cases hb)⟩
      | true =>
        rw [hb] at hion
        obtain ⟨idl, w, harm, hidl, hw⟩ := arm_idle_general_spec iR iM eR eM self5
        exact ⟨true, { self5.timers with idle := idl, wake := w }, keepAliveVal self5, userTimeoutVal self5,
          hion, (by simp only [↓reduceIte, harm]), rfl, rfl, rfl, Or.inl hw,
          rfl, (fun hoff => by rw [hoff] at hb; cases hb), fun _ => ⟨rfl, rfl, hidl⟩⟩
    obtain ⟨b5, tm6, ka6, ut6, hb5_ok, hs6_ok, h6_persist, h6_ack, h6_tw, h6_wake,
      h6_rt, h6_off, h6_on⟩ := hs6
    let self6 : conn.Conn B E := { self5 with incarnation.timers := tm6, incarnation.keep_alive_at := ka6, incarnation.user_timeout_at := ut6 }
    have recvStorage : self6.recv_buffer = c.recv_buffer ∧ self6.early = c.early := by
      exact TcpLayerArrive.una_step_receive_storage iR iM eR eM self2 seg ack _
        (fun fin => ((((ack = self2.send.una) && (seg.text = 0#usize)) && !fin) &&
          (self2.send.max > self2.send.una)) && (self2.send.una > self2.send.iss))
        ece_on learned acked hs3_ok
    -- Step 7: after_ack
    obtain ⟨step, c', haa, hna, hfa⟩ := after_ack_spec iR iM eR eM self6
    have postFlight : AcceptAckFlightPost lwE c self6 c' ack := by
      have rowFlight : PlanningFlightWf lwE self6 :=
        ⟨stageFlight.wf.bounds, stageFlight.wf.beforeSyn⟩
      exact ⟨rowFlight, after_ack_preserves_planning_flight iR iM eR eM rowFlight haa,
        ⟨acked, stageFlight, rfl⟩, fun owed => owes4Kept (stageFlight.owed owed)⟩
    have hrun_all : arrive.Conn.accept_ack iR iM eR eM c seg sack sack_len ack = ok (step, c') := by
      unfold arrive.Conn.accept_ack
      simp only [lift, bind_ok, hoff, hmw_ok]
      refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok (c.incarnation.state, false))).trans ?_
      · rcases hstate with h | h | h | h | h | h <;> change c.incarnation.state = _ at h <;> rw [h]
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
      refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok (c.agreed.sack, sack_on))).trans ?_
      · dsimp only [sack_on]; cases c.agreed.sack <;> rfl
      simp only [bind_ok, uncurry_apply_pair]
      refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok (self1, learned))).trans ?_
      · exact hs1_ok
      simp only [bind_ok, uncurry_apply_pair]
      refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok (c.agreed.ecn, ecn_on))).trans ?_
      · dsimp only [self1, c0, ecn_on]; cases c.agreed.ecn <;> rfl
      simp only [bind_ok, uncurry_apply_pair, TcpLayerHas.has_eq]
      refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok self2)).trans ?_
      · exact hs2_ok
      rw [bind_ok]
      refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok acked)).trans ?_
      · dsimp only [ece_on] at hs3_ok
        simpa only [TcpLayerHas.has_eq, bind_ok] using hs3_ok
      rw [bind_ok]
      refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok self3)).trans ?_
      · exact recoveryRun
      rw [bind_ok]
      refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok self4)).trans ?_
      · exact hs4_ok
      rw [bind_ok]
      refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok self5)).trans ?_
      · exact hs5_ok
      rw [bind_ok, hb5_ok, bind_ok]
      refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok self6)).trans ?_
      · exact hs6_ok
      rw [bind_ok]
      exact haa
    have postEceRun : (do
        let (prepared, _) ← if (sack_len > 0#u8) && sack_on then
          do
            let (found, next) ← arrive.Conn.ingest_sack_blocks iR iM eR eM c0 sack sack_len inspectNew
            ok (next, found)
          else ok (c0, false)
        if ece_on then arrive.Conn.handle_ece iR iM eR eM prepared else ok prepared) = ok self2 := by
      simp only [hs1_ok, bind_ok, uncurry_apply_pair]
      exact hs2_ok
    have h6_cms : ColdMaskSound self6 :=
      coldMaskSound_of_window_nz h5_cms rfl rfl rfl rfl rfl rfl rfl rfl id rfl rfl rfl rfl rfl rfl rfl
    have h6_fin : self6.send.fin = c.send.fin := h3_fin
    have h6_una : self6.send.una = (if c.send.una.val < ack.val then ack else c.send.una) := h3_una
    have h6_una_val : self6.send.una.val = (if c.send.una.val < ack.val then ack.val else c.send.una.val) := by
      rw [h6_una]; split <;> rfl
    have hfa_iff : (match self6.send.fin with | .Sent at' => decide (self6.send.una.val > at'.val) | _ => false) =
        (match c.send.fin with | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val) | _ => false) := by
      rw [h6_fin, h6_una_val]
    have hna' (unacked : (match c.send.fin with
        | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
        | _ => false) = false) :
        ¬ (match self6.send.fin with | .Sent at' => self6.send.una.val > at'.val | _ => false) := by
      have h1 : (match self6.send.fin with | .Sent at' => decide (self6.send.una.val > at'.val) | _ => false) = false :=
        hfa_iff.trans unacked
      cases hf : self6.send.fin with
      | None => simp
      | Queued => simp
      | Sent at' => simpa [hf] using h1
    have basePersist : self6.timers.persist = c.timers.persist :=
      h6_persist.trans h3_persist
    have baseAck : self6.timers.ack = c.timers.ack := h6_ack.trans h3_ack
    have baseTw : self6.timers.time_wait = c.timers.time_wait := h6_tw.trans h3_tw
    have baseWake : (tm6.wake.val = min tm6.retransmit.val
          (min tm6.ack.val (min tm6.time_wait.val (min tm6.persist.val tm6.idle.val))) ∨
        tm6 = c.timers) := by
      rcases h6_wake with h | h
      · exact Or.inl h
      · rw [h]; exact h3_wake
    have sameAck : ¬ c.send.una.val < ack.val →
        self6.rtt = c.rtt ∧ self6.reopen = c.reopen ∧
        (self6.send_cold.urgent = c.send_cold.urgent ∧
          self6.send_cold.urgent_active = c.send_cold.urgent_active) ∧
        ((self6.timers.retransmit = c.timers.retransmit ∨
           self6.timers.retransmit = core.num.U64.saturating_add c.now (TcpEffect.rtoMs c)) ∧
          (c.timers.retransmit ≠ seq.FAR →
            c.timers.retransmit.val ≤ self6.timers.retransmit.val)) ∧
        (ackClocks self6.retrans = ackClocks c.retrans ∨ ackClocks self6.retrans = (c.now, c.now)) ∧
        (self6.retrans.probe_since = c.retrans.probe_since ∨ self6.retrans.probe_since = seq.FAR) ∧
        (self6.outstanding_since = c.outstanding_since ∨ self6.outstanding_since = c.now) ∧
        (c.idle = .Off → self6.timers.idle = c.timers.idle ∧ self6.keep_alive_at = c.keep_alive_at ∧
          self6.user_timeout_at = c.user_timeout_at) ∧
        (c.idle = .On → self6.keep_alive_at = keepAliveVal self6 ∧
          self6.user_timeout_at = userTimeoutVal self6 ∧
          self6.timers.idle.val = min (keepAliveVal self6).val (userTimeoutVal self6).val) := by
      intro hnadv
      obtain ⟨s_tm, s_rtt, s_ro, s_ret, s_os, s_ka, s_ut, s_urg, _⟩ := h3_same hnadv
      have hid5 : self5.idle = c.idle := h3_id
      refine ⟨s_rtt, s_ro, ⟨h3_scu, keptActive.trans s_urg⟩, ?_, ?_, ?_, ?_, fun hoff => ?_, fun hon => ?_⟩
      · change (tm6.retransmit = _ ∨ tm6.retransmit = _) ∧
          (_ → c.timers.retransmit.val ≤ tm6.retransmit.val)
        rw [h6_rt, s_tm]
        exact ⟨h2_rt, h2_deadline⟩
      · show ackClocks ret5 = _ ∨ ackClocks ret5 = _
        rw [← s_ret]; exact h5_us
      · show ret5.probe_since = _ ∨ ret5.probe_since = _
        rw [← s_ret]; exact h5_prs
      · show os5 = _ ∨ os5 = _
        rw [← s_os]; exact h5_os
      · obtain ⟨t, k, u⟩ := h6_off (hid5.trans hoff)
        refine ⟨?_, ?_, ?_⟩
        · show tm6.idle = _
          rw [t]
          show self3.timers.idle = _
          rw [s_tm]; exact h2_idle
        · show ka6 = _
          rw [k]; exact s_ka
        · show ut6 = _
          rw [u]; exact s_ut
      · exact h6_on (hid5.trans hon)
    have timerHoldKept : self6.ecn.timer_hold = acked.ecn.timer_hold := keptTimerHold
    have duplicateAfter (hnadv : ¬ c.send.una.val < ack.val) :
        AckDuplicateOutcome self2 self6 seg ack ece_on := by
      change AckDuplicateOutcome self2 self3 seg ack ece_on
      exact h3_duplicate hnadv
    have advancingObservation (data : c.send.iss.val < c.send.una.val) (adv : c.send.una.val < ack.val) :
        AckAdvancingKarn c self6 ack ∧ AckRttObservation iR iM eR eM c seg.stamps ack self6.rtt hvalid :=
      ⟨(advanceStage adv).2.1, (advanceStage adv).2.2.1 data⟩
    have fullHeldDeadline (adv : c.send.una.val < ack.val) (full : ack = c.send.max)
        (hold : (ece_on = false ∧ c.ecn.timer_hold = true) ∨ self6.ecn.timer_hold = true) :
        (core.num.U64.saturating_add self6.now (TcpEffect.rtoMs self6)).val ≤ self6.timers.retransmit.val := by
      change (core.num.U64.saturating_add self3.now (TcpEffect.rtoMs self3)).val ≤ tm6.retransmit.val
      rw [h6_rt]
      apply h3_deadline adv full
      rcases hold with ⟨noEcho, before⟩ | after
      · obtain ⟨_, sameEcn⟩ := h2_off noEcho
        exact Or.inl ((congrArg conn.EcnState.timer_hold sameEcn).trans before)
      · exact Or.inr (timerHoldKept.symm.trans after)
    have advancingTimers (adv : c.send.una.val < ack.val) : AckAdvancingTimers c self6 ack ece_on := by
      obtain ⟨⟨t_us, t_ps, t_os, t_rt, t_part, t_urg⟩, t_idle, t_ka, t_ut, t_tw⟩ :=
        advancing_ack_stage_timers iR iM eR eM lwB lwE self2 acked ack seg ece_on _ hs3_ok
          hcms2 hsend_buf flightBefore hsk1_inv hiss_lo hiss_hi huna_ge hir.2 hmax_lim hwf2
          hvalid hbound hflight_usize adv
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, keptActive.trans t_urg⟩, fun hoff => ?_, t_tw, ?_⟩
      · show ackClocks ret5 = _ ∨ ackClocks ret5 = _
        rcases h5_us with h | h
        · rw [h]; exact t_us
        · exact Or.inr h
      · show ret5.probe_since = _ ∨ ret5.probe_since = _
        rcases h5_prs with h | h
        · rw [h]; exact t_ps
        · exact Or.inr h
      · show os5 = _ ∨ os5 = _
        rcases h5_os with h | h
        · rw [h]; exact t_os
        · exact Or.inr h
      · show tm6.retransmit = _ ∨ _ ≤ tm6.retransmit.val ∨ _
        rw [h6_rt]
        rcases t_rt with h | h | ⟨full, off, hold, kept⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · obtain ⟨tmEq, ecnEq⟩ := h2_off off
          refine Or.inr (Or.inr ⟨full, off, ?_, ?_⟩)
          · exact (congrArg conn.EcnState.timer_hold ecnEq).symm.trans hold
          · exact kept.trans (congrArg conn.Timers.retransmit tmEq)
      · intro partialAck
        obtain ⟨u3, r3, o3⟩ := t_part partialAck
        refine ⟨?_, ?_, fun hon => ?_⟩
        · show ackClocks ret5 = _
          rcases h5_us with h | h
          · rw [h]; exact u3
          · exact h
        · show ret5.r1_advised = false
          cases h : ret5.r1_advised
          · rfl
          · have h' := h5_r1 h
            rw [r3] at h'
            cases h'
        · show os5 = _
          rcases h5_os with h | h
          · rw [h]; exact o3 hon
          · exact h
      · obtain ⟨t, k, u⟩ := h6_off (h3_id.trans hoff)
        refine ⟨?_, ?_, ?_⟩
        · show tm6.idle = _
          rw [t]
          show self3.timers.idle = _
          rw [t_idle]; exact h2_idle
        · show ka6 = _
          rw [k]; exact t_ka
        · show ut6 = _
          rw [u]; exact t_ut
      · intro hw
        show ret5.probe_since = seq.FAR
        exact h5_probe (Or.inr hw)
    have hfa' (acked : (match c.send.fin with
        | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
        | _ => false) = true) :
        match self6.send.fin with | .Sent at' => self6.send.una.val > at'.val | _ => false := by
      have h1 : (match self6.send.fin with | .Sent at' => decide (self6.send.una.val > at'.val) | _ => false) = true :=
        hfa_iff.trans acked
      cases hf : self6.send.fin with
      | None => simp [hf] at h1
      | Queued => simp [hf] at h1
      | Sent at' => simpa [hf] using h1
    have eceHoldSource (held : self2.ecn.timer_hold = true) (far : self2.timers.retransmit = seq.FAR) :
        EcnHoldSource c := by
      by_cases seen : ece_on
      · have ece : arrive.Conn.handle_ece iR iM eR eM self1 = ok self2 := by
          simpa only [seen, ↓reduceIte] using hs2_ok
        have hwf1 : CongestionWf self1.congestion self1.cc.cubic := hwf
        rcases handle_ece_hold_source ece hwf1 held far with ⟨h1, h2⟩ | h3
        · exact Or.inl ⟨h1, h2⟩
        · right
          have hnow : self1.now = c.now := rfl
          have hrto : self1.rtt.rto = c.rtt.rto := rfl
          change core.num.U64.saturating_add self1.now
            (if self1.rtt.rto > UScalar.cast .U128 seq.FAR then seq.FAR else UScalar.cast .U64 self1.rtt.rto) = seq.FAR at h3
          rw [hnow, hrto] at h3
          exact h3
      · obtain ⟨timer, state⟩ := h2_off (Bool.eq_false_iff.mpr seen)
        change ecn2.timer_hold = true at held
        change tm2.retransmit = seq.FAR at far
        have sameDeadline := congrArg conn.Timers.retransmit timer
        exact Or.inl ⟨by rw [← state]; exact held, sameDeadline.symm.trans far⟩
    have stageArmed (adv : c.send.una.val < ack.val) (notFull : ack.val < c.send.max.val) :
        AckRtoArmed c self6 := by
      unfold AckRtoArmed
      change tm6.retransmit ≠ seq.FAR ∨
        seq.FAR.val ≤ acked.now.val + max 1000 acked.rtt.rto.val ∨
        (self6.ecn.timer_hold = true ∧ EcnHoldSource c)
      rw [h6_rt, timerHoldKept]
      change acked.timers.retransmit ≠ seq.FAR ∨
        seq.FAR.val ≤ acked.now.val + max 1000 acked.rtt.rto.val ∨
        (acked.ecn.timer_hold = true ∧ EcnHoldSource c)
      by_cases far : acked.timers.retransmit = seq.FAR
      · rcases ((advanceStage adv).1 notFull).resolve_left (fun finite => finite far)
          with allocated | ⟨held, oldHeld, kept⟩
        · exact Or.inr (Or.inl allocated)
        · exact Or.inr (Or.inr ⟨held, eceHoldSource oldHeld (kept.symm.trans far)⟩)
      · exact Or.inl far
    have stageHold : AckHoldSource c self6 := by
      unfold AckHoldSource
      change self6.ecn.timer_hold = true → tm6.retransmit = seq.FAR →
        EcnHoldSource c ∨ seq.FAR.val ≤ acked.now.val + max 1000 acked.rtt.rto.val
      rw [h6_rt, timerHoldKept]
      intro held far
      by_cases adv : c.send.una.val < ack.val
      · have source := (advanceStage adv).2.2.2 held far
        exact source.imp (fun ⟨oldHeld, oldFar⟩ => eceHoldSource oldHeld oldFar) id
      · obtain ⟨s_tm, _, _, _, _, _, _, _, s_hold⟩ := h3_same adv
        exact Or.inl (eceHoldSource (s_hold.symm.trans held)
          ((congrArg conn.Timers.retransmit s_tm).symm.trans far))
    have stageProbe : AckProbeAnswer c self6 := by
      refine ⟨?_, fun acked hw hs => h5_zero acked hw hs⟩
      rcases h5_pa with h | h
      · exact Or.inl (h.trans h3_pa)
      · exact Or.inr h
    have stageSyn (synEdge : c.incarnation.send.una = c.incarnation.send.iss)
        (adv : c.send.una.val < ack.val) :
        ∃ (x : conn.Conn B E) (valid : (RttProofs.config x.incarnation.rtt_config).Valid),
          x.incarnation.rtt_config = c.incarnation.rtt_config ∧
          fictionet_core.rtt.Tcp.begin_data c.incarnation.rtt = ok x.incarnation.rtt ∧
          AckRttObservation iR iM eR eM x seg.stamps ack self6.incarnation.rtt valid ∧
          x.now = c.now ∧ x.incarnation.karn = c.incarnation.karn ∧
          x.incarnation.agreed = c.incarnation.agreed ∧
          x.incarnation.send_cold.ts_offset = c.incarnation.send_cold.ts_offset :=
      advancing_ack_stage_syn iR iM eR eM lwB lwE self2 acked ack seg ece_on _ hs3_ok
        hcms2 hsend_buf flightBefore hsk1_inv hiss_lo hiss_hi huna_ge hir.2 hmax_lim hwf2
        hvalid hbound hflight_usize adv synEdge
    have stageKept (adv : c.send.una.val < ack.val) : AckKarnKept c self6 ack :=
      advancing_ack_stage_kept iR iM eR eM lwB lwE self2 acked ack seg ece_on _ hs3_ok
        hcms2 hsend_buf flightBefore hsk1_inv hiss_lo hiss_hi huna_ge hir.2 hmax_lim hwf2
        hvalid hbound hflight_usize adv
    have eceFrame := h2_frame
    have eceMss := eceFrame.mss_kept
    have eceRepair := eceFrame.repair_kept
    have repair : self6.congestion.repair = c.congestion.repair :=
      sackRepair.trans (ackedRepair.trans eceRepair)
    have mss : self6.congestion.mss = c.congestion.mss :=
      sackMss.trans (ackedMss.trans eceMss)
    have nativeAdvance (strict : c.send.una.val < ack.val) :
        arrive.Conn.advance_una_inner iR iM eR eM self2 ack seg.stamps ece_on = ok acked ∧
        acked.congestion.recover = c.congestion.recover ∧
        (ack.val < c.send.max.val →
          acked.retrans.retry_since = c.now ∧ acked.retrans.retransmissions = 0#u8) := by
      have low : c.send.una < ack := strict
      have high : ack ≤ c.send.max := hir.2
      have run : arrive.Conn.advance_una_inner iR iM eR eM self2 ack seg.stamps ece_on = ok acked := by
        simpa only [low, high, decide_true, Bool.and_self, ↓reduceIte] using hs3_ok
      have copied : min ack.val (match c.send.fin with
          | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
          max c.send.una.val (c.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits := by
        have upper := Nat.min_le_left ack.val (match c.send.fin with
          | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val)
        have lower := Nat.le_max_left c.send.una.val (c.send.iss.val + 1)
        exact (Nat.sub_le_sub_right upper _).trans_lt
          ((Nat.sub_le_sub_left lower _).trans_lt
            ((Nat.sub_le_sub_right hir.2 _).trans_lt hflight_usize))
      obtain ⟨seen, seenRun, recover, stall, -⟩ :=
        advance_una_inner_keeps_recovery_point iR iM eR eM lwB lwE self2 ack seg.stamps ece_on
          hcms2 hsend_buf flightBefore hsk1_inv hiss_lo hiss_hi huna_ge strict hir.2 hmax_lim hwf2
          hvalid hbound copied
      obtain rfl := TcpLayerArrive.ok_inj (seenRun.symm.trans run)
      exact ⟨run, recover.trans h2_frame.recover_kept, stall⟩
    have gateRow : TcpLayerTopAckStageGate.limBit self6 = TcpLayerTopAckStageGate.limBit self3 := by
      have k4 : TcpLayerTopAckStageGate.limBit self4 = TcpLayerTopAckStageGate.limBit s3_rx := by
        split at hs4_ok
        · obtain ⟨_, _, run⟩ := TcpLayerArrive.bind_ok_inv hs4_ok
          exact (TcpLayerTopAckStageGate.take_window_gate iR iM eR eM _ _ _ _ _ _ run).limited_bit
        · exact congrArg TcpLayerTopAckStageGate.limBit (TcpLayerArrive.ok_inj hs4_ok).symm
      have k5 : TcpLayerTopAckStageGate.limBit self5 = TcpLayerTopAckStageGate.limBit self4 := by
        split at hs5_ok
        · exact (TcpLayerTopAckStageGate.zwp_acked_gate iR iM eR eM _ _ hs5_ok).limited_bit
        · exact congrArg TcpLayerTopAckStageGate.limBit (TcpLayerArrive.ok_inj hs5_ok).symm
      exact k5.trans k4
    have initialBit : TcpLayerTopAckStageGate.iwBit self6 = TcpLayerTopAckStageGate.iwBit self3 := by
      have take : TcpLayerTopAckStageGate.iwBit self4 = TcpLayerTopAckStageGate.iwBit s3_rx := by
        split at hs4_ok
        · obtain ⟨_, _, run⟩ := TcpLayerArrive.bind_ok_inv hs4_ok
          exact (TcpLayerTopAckStageGate.take_window_gate iR iM eR eM _ _ _ _ _ _ run).initial_window_bit
        · exact congrArg TcpLayerTopAckStageGate.iwBit (TcpLayerArrive.ok_inj hs4_ok).symm
      have probe : TcpLayerTopAckStageGate.iwBit self5 = TcpLayerTopAckStageGate.iwBit self4 := by
        split at hs5_ok
        · exact (TcpLayerTopAckStageGate.zwp_acked_gate iR iM eR eM _ _ hs5_ok).initial_window_bit
        · exact congrArg TcpLayerTopAckStageGate.iwBit (TcpLayerArrive.ok_inj hs5_ok).symm
      exact probe.trans take
    have gateIngest :
        ((self1.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent ∨
          self1.send_cold.ep_seg_sent = 0#u64) ∧
          AckPreRoundCount iR iM eR eM c self1 sack sack_len) ∧
        TcpLayerTopAckStageGate.limBit self1 = TcpLayerTopAckStageGate.limBit c ∧
        TcpLayerTopAckStageGate.iwBit self1 = TcpLayerTopAckStageGate.iwBit c := by
      split at hs1_ok
      · rename_i inspecting
        have sackOn : c.agreed.sack = .On := by
          cases mode : c.agreed.sack <;> simp [sack_on, mode] at inspecting ⊢
        obtain ⟨⟨f, n⟩, run, done⟩ := TcpLayerArrive.bind_ok_inv hs1_ok
        obtain ⟨rfl, -⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj done)
        obtain ⟨-, -, -, g4, g5, -, g7⟩ :=
          TcpLayerTopAckStageGate.ingest_gate iR iM eR eM _ _ _ _ _ _ run
        exact ⟨⟨g4, Or.inr ⟨{
          input := c0, inspect := _, learned := _, output := _, una := rfl, max := rfl,
          sack_on := sackOn, clock := rfl, repair := rfl, cold := rfl, run := run, count := rfl }⟩⟩, g5, g7⟩
      · obtain ⟨e, -⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hs1_ok)
        have count := (congrArg (fun r : conn.Conn B E => r.send_cold.ep_seg_sent) e).symm
        exact ⟨⟨Or.inl count, Or.inl count⟩, (congrArg TcpLayerTopAckStageGate.limBit e).symm,
          (congrArg TcpLayerTopAckStageGate.iwBit e).symm⟩
    have gateEce : TcpLayerTopAckStageGate.limBit self2 = TcpLayerTopAckStageGate.limBit self1 ∧
        TcpLayerTopAckStageGate.iwBit self2 = TcpLayerTopAckStageGate.iwBit self1 := by
      split at hs2_ok
      · exact (TcpLayerTopAckStageGate.handle_ece_gate iR iM eR eM _ _ hs2_ok).2.2.2
      · have same := (TcpLayerArrive.ok_inj hs2_ok).symm
        exact ⟨congrArg TcpLayerTopAckStageGate.limBit same,
          congrArg TcpLayerTopAckStageGate.iwBit same⟩
    have learnedFrom (yes : learned = true) : SackLearned iR iM eR eM c sack sack_len := by
      rcases h1_src with ⟨no, _⟩ | ⟨_, ingested, run, _⟩
      · simp only [no, Bool.false_eq_true, ↓reduceIte] at hs1_ok
        have flag := congrArg Prod.snd (TcpLayerArrive.ok_inj hs1_ok)
        rw [yes] at flag
        cases flag
      · rw [yes] at run
        exact ⟨inspectNew, c0, ingested, rfl, rfl, rfl, run⟩
    have stageSack : AckSackStage iR iM eR eM lwE c self6 seg ack sack sack_len := by
      refine ⟨self2, acked, self3, {
        ece_frame := h2_frame, prepared_una := rfl, prepared_max := rfl,
        advancing := nativeAdvance, nonadvancing := ackedDuplicate, sack_run := recoveryRun,
        sack_outcome := ack_sack_stage_outcome iR iM eR eM lwE _ _ _ _ _ ackedMask h3_sk
          ackedFloor ackedCeiling ackedCongestion recoveryRun,
        acked_una := h3_una, acked_max := h3_max, row_congestion := rfl, same_duplicate_entry := ?_,
        ece_input := ⟨{ input := self1, ecn := rfl, una := rfl, max := rfl, fin := rfl, run := hs2_ok }⟩,
        advancing_ecn := h3_ecnAdv,
        duplicate_run := fun hn => ⟨fun hd => ⟨_, (h3_dupRun hn).1 hd, learnedFrom⟩, (h3_dupRun hn).2⟩,
        acked_agreed := h3_ag, row_ecn := rfl, row_recovery_exit := rfl,
        row_resend := rfl, row_cold := rfl, row_next := rfl, row_limited_bit := gateRow,
        prepared_resend := rfl, prepared_next := rfl, prepared_cold := rfl,
        prepared_count := ⟨gateIngest.1.1, rfl, gateIngest.1.2⟩,
        prepared_limited := fun hl => hl.of_eq rfl (gateEce.1.trans gateIngest.2.1),
        row_repair := repair, prepared_iss := rfl, row_initial_bit := initialBit,
        prepared_initial_bit := gateEce.2.trans gateIngest.2.2,
        prepared_seen_window := rfl, prepared_window := rfl, prepared_agreed := rfl
        row_state := h3_st, row_now := h3_now, row_fin := h3_fin, row_settings := h3_r1m
        row_closing_timer := baseTw, row_at_far := h3_twf, row_owner := h3_owner }⟩
      have source : duplicateAckTest self2 seg ack = duplicateAckTest c seg ack := rfl
      have windowSeen : self2.incarnation.has_rx_ack_window = c.incarnation.has_rx_ack_window := rfl
      have window : self2.incarnation.last_rx_ack_window = c.incarnation.last_rx_ack_window := rfl
      have una : self2.send.una = c.send.una := rfl
      have recover : self2.incarnation.congestion.recover = c.incarnation.congestion.recover :=
        h2_frame.recover_kept
      have recovery : self2.incarnation.congestion.recovery = c.incarnation.congestion.recovery :=
        h2_frame.recovery_kept
      have count : self2.incarnation.congestion.duplicate_acks =
          c.incarnation.congestion.duplicate_acks := h2_frame.duplicate_acks_kept
      simp only [DuplicateAckEntry, DuplicateFirstGuard, DupFirstGuard, source, windowSeen, window,
        recover, recovery, count, una]
    have stageRearm (hnadv : ¬ c.send.una.val < ack.val) :
        self6.timers.retransmit = c.timers.retransmit ∨ self6.ecn.timer_hold = true := by
      obtain ⟨s_tm, -⟩ := h3_same hnadv
      exact h2_rearm.imp (fun same => by change tm6.retransmit = _; rw [h6_rt, s_tm]; exact same)
        (fun held => timerHoldKept.trans (h3_hold.trans held))
    have stageStop (adv : c.send.una.val < ack.val) (full : ack = c.send.max)
        (free : self6.ecn.timer_hold = false) : self6.timers.retransmit = seq.FAR := by
      change tm6.retransmit = seq.FAR
      rw [h6_rt]
      exact h3_stop adv full (h3_hold.symm.trans (timerHoldKept.symm.trans free))
    have nativeAdvanceR1 (strict : c.send.una.val < ack.val) (partialAck : ack.val < c.send.max.val) :
        acked.retrans.r1_advised = false := by
      have low : c.send.una < ack := strict
      have high : ack ≤ c.send.max := hir.2
      have run : arrive.Conn.advance_una_inner iR iM eR eM self2 ack seg.stamps ece_on = ok acked := by
        simpa only [low, high, decide_true, Bool.and_self, ↓reduceIte] using hs3_ok
      have copied : min ack.val (match c.send.fin with
          | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
          max c.send.una.val (c.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits := by
        have upper := Nat.min_le_left ack.val (match c.send.fin with
          | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val)
        have lower := Nat.le_max_left c.send.una.val (c.send.iss.val + 1)
        exact (Nat.sub_le_sub_right upper _).trans_lt
          ((Nat.sub_le_sub_left lower _).trans_lt
            ((Nat.sub_le_sub_right hir.2 _).trans_lt hflight_usize))
      obtain ⟨row, rowRun, timers⟩ :=
        advance_una_inner_timer_frame iR iM eR eM lwB lwE self2 ack seg.stamps ece_on
          hcms2 hsend_buf flightBefore hsk1_inv hiss_lo hiss_hi huna_ge strict hir.2 hmax_lim hwf2
          hvalid hbound copied
      obtain rfl := TcpLayerArrive.ok_inj (rowRun.symm.trans run)
      exact (timers.2.2.2.2.1 partialAck).2.1
    have ackStall : AckStall c self6 ack := by
      constructor
      · intro advancing partialAck
        have reset := (nativeAdvance advancing).2.2 partialAck
        have resetR1 := nativeAdvanceR1 advancing partialAck
        -- The selected row has the ACK-stage retransmission state.
        change ret5.retry_since = c.now ∧ ret5.retransmissions = 0#u8 ∧ ret5.r1_advised = false
        by_cases probe : self4.send.iss.val < self4.send.una.val ∧
            (self3.send.window = 0#u64 ∨ w4 = 0#u64)
        · exact windowStall.1 probe
        · have kept := windowStall.2 probe
          refine ⟨kept.1.trans reset.1, kept.2.trans reset.2, ?_⟩
          cases h : ret5.r1_advised
          · rfl
          · exact absurd ((h5_r1 h).symm.trans resetR1) (by decide)
      · intro notAdvancing
        have synAcked : self4.send.iss.val < self4.send.una.val ↔ c.send.iss.val < c.send.una.val := by
          change acked.send.iss.val < acked.send.una.val ↔ _
          simp only [h3_iss, h3_una, notAdvancing, ↓reduceIte]
        have kept := (h3_same notAdvancing).2.2.2.1
        change (c.send.iss.val < c.send.una.val ∧ (c.send.window = 0#u64 ∨ w4 = 0#u64) →
            ret5.retry_since = c.now ∧ ret5.retransmissions = 0#u8 ∧ ret5.r1_advised = false) ∧
          (¬ (c.send.iss.val < c.send.una.val ∧ (c.send.window = 0#u64 ∨ w4 = 0#u64)) →
            ret5.retry_since = c.retrans.retry_since ∧ ret5.retransmissions = c.retrans.retransmissions ∧
            (ret5.r1_advised = true → c.retrans.r1_advised = true))
        dsimp only at windowStall
        rw [synAcked, h3_win] at windowStall
        refine ⟨windowStall.1, fun noProbe => ?_⟩
        have same := windowStall.2 noProbe
        change acked.retrans = c.retrans at kept
        change ret5.retry_since = acked.retrans.retry_since ∧
          ret5.retransmissions = acked.retrans.retransmissions at same
        rw [kept] at same
        refine ⟨same.1, same.2, fun h => ?_⟩
        have h' := h5_r1 h
        change acked.retrans.r1_advised = true at h'
        rw [kept] at h'
        exact h'
    have resendFrame (hnadv : ¬ c.send.una.val < ack.val)
        (notFast : self6.congestion.recovery ≠ .Fast) :
        self6.incarnation.resend = c.incarnation.resend ∧
          self6.send_cold.timer_resent_end = c.send_cold.timer_resent_end ∧
          self6.congestion.recovery = c.congestion.recovery := by
      change resend3 = c.incarnation.resend ∧ sc3.timer_resent_end = c.send_cold.timer_resent_end ∧
        cg3.recovery = c.congestion.recovery
      change cg3.recovery ≠ .Fast at notFast
      rcases ack_sack_stage_outcome iR iM eR eM lwE _ _ _ _ _ ackedMask h3_sk
          ackedFloor ackedCeiling ackedCongestion recoveryRun with same | entered
      · have e1 : resend3 = acked.incarnation.resend :=
          congrArg (fun x : conn.Conn B E => x.incarnation.resend) same
        have e2 : cg3 = acked.incarnation.congestion :=
          congrArg (fun x : conn.Conn B E => x.incarnation.congestion) same
        have e3 : sc3 = acked.incarnation.send_cold :=
          congrArg (fun x : conn.Conn B E => x.incarnation.send_cold) same
        rw [e2] at notFast
        rw [e1, e3, e2]
        by_cases hd : duplicateAckTest self2 seg ack = true
        · have run := (h3_dupRun hnadv).1 hd
          have hlt_m : self2.send.una.val < self2.send.max.val := by
            have guard := hd
            simp only [duplicateAckTest, Bool.and_eq_true, decide_eq_true_eq] at guard
            exact guard.1.2
          obtain ⟨cmD, rsD, cgD, kaD, ecnD, scD, cbD, dupRun, -, -, -, -, -, -, -, -, -, -, -, -,
              fresh, -, -, -, keptRec, -, frame, _⟩ :=
            TcpLayerTopCloseArriveUnaSpec.duplicate_total_cap_spec iR iM eR eM lwE self2 seg.window
              ece_on learned hcms2 hsk1_inv (by change seq.CYCLE.val ≤ c.send.una.val; omega)
              hlt_m hmax_lim hwf2
          rw [dupRun] at run
          obtain rfl := TcpLayerArrive.ok_inj run
          have notGuard : ¬ DuplicateFirstGuard self2 seg.window := by
            intro g
            exact notFast (fresh g).2.2.2.2.1
          have notFast2 : self2.congestion.recovery ≠ .Fast := by
            intro f
            exact notFast ((keptRec notGuard).2.trans f)
          obtain ⟨f1, f2⟩ := frame notGuard notFast2
          exact ⟨f1, f2, (keptRec notGuard).2.trans h2_frame.recovery_kept⟩
        · rw [(h3_dupRun hnadv).2 hd]
          exact ⟨rfl, rfl, h2_frame.recovery_kept⟩
      · exact absurd entered.recovery.fast notFast
    exact ⟨step, c', self6, ⟨hrun_all, h3_st, h3_now, postFlight, h3_ao, h3_rep, h3_fin, h3_kao, baseAck,
      basePersist, ⟨baseTw, h3_twf, baseWake⟩, sameAck,
      (fun hnadv => ⟨mw', self2, hmw_val, postEceRun, rfl, rfl, rfl, rfl, rfl, rfl, h2_frame,
        duplicateAfter hnadv⟩),
      advancingObservation, fullHeldDeadline, advancingTimers,
      fun unacked => hna (hna' unacked), fun acked waiting => (hfa (hfa' acked)).1 (h3_st.trans waiting),
      fun acked closing => (hfa (hfa' acked)).2.1 (h3_st.trans closing)⟩,
      haa, ⟨stageSack, ackStall⟩, stageSyn, h6_cms, h5_def, h3_wf, h3_bd, h3_rcfg,
      h3_bwf, h3_bcap, h3_sk, h3_skcap, h3_iss, h3_una, h3_max, h3_nxt,
      by rw [show self6.send.max_window = mw' from h3_mw]; exact hmw_val,
      h3_rcv, h3_now, h3_en, h3_ag, h3_tbs, h3_tml, h3_na, h3_id, h3_tsr,
      h3_las, h3_ls, h3_ad, h3_op, h3_isn, h3_pu, h3_bnd, h3_rst, h3_kam, h3_utm,
      h3_lh, h3_kaf, h3_se, h3_gen, h3_tos, h3_hl, h3_ch, h3_rcold, h3_alg, h3_ots,
      h3_r1m, h3_r2m, h5_r2sm, h5_ps, h5_nao, h3_scu, h3_scpm, h3_sctba, h3_sctb, h3_scto,
      keptEnabled.trans h3_e1, keptEceOwed.trans h3_e2, rfl, rfl,
      ⟨fun hle => h4_upd hle, fun hlt => h4_low hlt, fun hadv => h3_buf_adv hadv,
        fun hn => h3_buf_keep hn⟩,
      stageArmed, stageProbe, stageKept, fun adv => (advanceStage adv).2.1,
      recvStorage.1, recvStorage.2, stageHold, repair, mss,
      ⟨fun held => timerHoldKept.trans (h3_hold.trans (h2_mono held)),
        fun zero => h5_probe (Or.inr zero), stageRearm, stageStop,
        ⟨mw', sk1, hmw_val, h1_src.imp id (fun ⟨b, c1, run, eq⟩ => ⟨b, learned, c1, run, eq⟩),
          h3_skkeep, h3_prune⟩⟩, resendFrame⟩

end SyncAck

end TcpLayerTopCloseArriveAckSyncSpec
