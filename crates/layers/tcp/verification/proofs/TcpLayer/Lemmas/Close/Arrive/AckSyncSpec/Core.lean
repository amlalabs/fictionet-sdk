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
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.NextAcked
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Core.Steps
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
import TcpLayer.Lemmas.Close.Arrive.CcSpec.DuplicateCases
import TcpLayer.Lemmas.Timers.WindowTaken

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
      r.timers.ack = c.timers.ack ∧ PersistAcked c r ∧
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
        StallClocks c.now c.retrans r.retrans ∧
        (r.retrans.probe_since = c.retrans.probe_since ∨ r.retrans.probe_since = seq.FAR) ∧
        (r.retrans.retry_since = c.retrans.retry_since ∨ r.retrans.retry_since = c.now) ∧
        (c.idle = .Off → r.timers.idle = c.timers.idle ∧ r.keep_alive_at = c.keep_alive_at ∧
          r.user_timeout_at = c.user_timeout_at) ∧
        (c.idle = .On → r.keep_alive_at = keepAliveVal r ∧ r.user_timeout_at = userTimeoutVal r ∧
          r.timers.idle.val = min (keepAliveVal r).val (userTimeoutVal r).val)) ∧
      (¬ c.send.una.val < ack.val →
        ∃ (mw : U64) (before : conn.Conn B E),
          mw.val = max c.send.max_window.val (TcpEffect.offeredWindow c.agreed.send_shift seg) ∧
          (do
            let initialRow := { c with incarnation.send := { c.send with max_window := mw }, recovery_exit := none }
            let (prepared, _) ← if (sack_len > 0#u8) &&
                (match c.agreed.sack with | .Off => false | .On => true) then
              do
                let (found, next) ← arrive.Conn.ingest_sack_blocks iR iM eR eM initialRow sack sack_len
                  (((c.send.una ≤ ack) && (ack ≤ c.send.max)) &&
                    ((!(match c.congestion.recovery with | .Fast => true | _ => false)) ||
                      (ack > c.congestion.recover))) ack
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
        AckAdvancingKarn c r ack ∧ AckRttObservation iR iM eR eM c seg.stamps c.incarnation.send.una ack r.rtt hvalid) ∧
      (c.send.una.val < ack.val → ack = c.send.max →
        (c.ecn.timer_hold = true ∨ r.ecn.timer_hold = true) →
        FullAckHeldTimer c r) ∧
      (c.send.una.val < ack.val →
        AckAdvancingTimers c r ack) ∧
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
      (AckSackStage iR iM eR eM lwE c c.congestion.ssthresh r seg ack sack sack_len ∧ AckStall c r ack) ∧
      (c.incarnation.send.una = c.incarnation.send.iss → c.send.una.val < ack.val →
        ∃ (x : conn.Conn B E) (valid : (RttProofs.config x.incarnation.rtt_config).Valid),
          x.incarnation.rtt_config = c.incarnation.rtt_config ∧
          fictionet_core.rtt.Tcp.begin_data c.incarnation.rtt = ok x.incarnation.rtt ∧
          AckRttObservation iR iM eR eM x seg.stamps c.incarnation.send.una ack r.incarnation.rtt valid ∧
          SameSampleInputs x c) ∧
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
      NextAcked c.send r.send (0 < sack_len.val ∧ c.agreed.sack = .On) ∧
      r.send.max_window.val = max c.send.max_window.val (TcpEffect.offeredWindow c.agreed.send_shift seg) ∧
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
              r.send.window.val = TcpEffect.offeredWindow c.agreed.send_shift seg ∧
              r.send.wl1 = pos ∧ r.send.wl2 = ack ∧
              TcpLayerEdge.Took c.send r.send ack (TcpEffect.offeredWindow c.agreed.send_shift seg)) ∧
            ((TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
              (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
               TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = false →
              r.send.window.val = (if c.send.wl1 = pos ∧ c.send.wl2 = ack then c.send.window.val
                else c.send.window.val - (ack.val - c.send.una.val)) ∧
              r.send.wl1 = c.send.wl1 ∧ r.send.wl2 = c.send.wl2 ∧
              TcpLayerEdge.Left c.send r.send ack (TcpEffect.offeredWindow c.agreed.send_shift seg))) ∧
        (ack.val < c.send.una.val →
          r.send.window = c.send.window ∧ r.send.wl1 = c.send.wl1 ∧ r.send.wl2 = c.send.wl2 ∧
          TcpLayerEdge.Same c.send r.send) ∧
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
        mw.val = max c.send.max_window.val (TcpEffect.offeredWindow c.agreed.send_shift seg) ∧
        ((((sack_len > 0#u8) && (match c.agreed.sack with | .Off => false | .On => true)) = false ∧
            sk1 = c.sacked) ∨
          (((sack_len > 0#u8) && (match c.agreed.sack with | .Off => false | .On => true)) = true ∧
            ∃ (learned : Bool) (c1 : conn.Conn B E),
              arrive.Conn.ingest_sack_blocks iR iM eR eM
                ({ c with incarnation.send := { c.send with max_window := mw }, recovery_exit := none } : conn.Conn B E)
                sack sack_len
                (((c.send.una ≤ ack) && (ack ≤ c.send.max)) &&
                  ((!(match c.congestion.recovery with | .Fast => true | _ => false)) ||
                    (ack > c.congestion.recover))) ack =
                ok (learned, c1) ∧ sk1 = c1.sacked)) ∧
        (¬ c.send.una.val < ack.val → r.sacked = sk1) ∧
        (c.send.una.val < ack.val →
          assemble.Runs.prune_below eR eM sk1 ack = ok r.sacked ∨
            (r.sacked = sk1 ∧ sk1.len.val = 0)))) ∧
      (¬ c.send.una.val < ack.val → r.congestion.recovery ≠ .Fast →
        (r.incarnation.resend = c.incarnation.resend ∨ ResentIntoClosed c r) ∧
          r.send_cold.timer_resent = c.send_cold.timer_resent ∧ r.send_cold.rxt = c.send_cold.rxt ∧
          r.congestion.recovery = c.congestion.recovery) := by
    have hlim62 : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
    obtain ⟨offered, hoff, hoff_eq⟩ := TcpEffect.offered_by_val iR iM eR eM c seg hsh
    change offered.val = TcpEffect.offeredWindow c.agreed.send_shift seg at hoff_eq
    have hoff0 := (TcpEffect.offered_by_congr iR iM eR eM (self := c)
      (other := { c with recovery_exit := none }) seg rfl).trans hoff
    set mw' : U64 := if offered > c.send.max_window then offered else c.send.max_window
    have hmw_ok : (if offered > c.send.max_window then ok offered else ok c.send.max_window) = ok mw' := by
      dsimp only [mw']; split <;> rfl
    have hmw_val : mw'.val = max c.send.max_window.val (TcpEffect.offeredWindow c.agreed.send_shift seg) := by
      dsimp only [mw']; split
      · rename_i h; have : c.send.max_window.val < offered.val := h; omega
      · rename_i h; have : ¬ (c.send.max_window.val < offered.val) := h; omega
    -- Step 1: SACK ingestion
    let c0 : conn.Conn B E := { c with incarnation.send := { c.send with max_window := mw' }, recovery_exit := none }
    have hcms0 : ColdMaskSound c0 :=
      coldMaskSound_of_window_nz hcms rfl rfl rfl rfl rfl rfl rfl rfl id rfl rfl rfl rfl rfl rfl rfl rfl
    set sack_on : Bool := match c.agreed.sack with | .Off => false | .On => true
    set inFast : Bool := match c.congestion.recovery with | .Fast => true | _ => false
    let inspectNew : Bool :=
      ((c.send.una ≤ ack) && (ack ≤ c.send.max)) && ((!inFast) || (ack > c.congestion.recover))
    have hs1 : ∃ (learned : Bool) (sk1 : assemble.Runs E) (segments : U64) (cm1 : U8) (nxt : U64),
        let row := { c0 with
          sacked := sk1, incarnation.send_cold.ep_seg_sent := segments, incarnation.cold_mask := cm1,
          incarnation.send.next := nxt }
        (if (sack_len > 0#u8) && sack_on then
          do
            let (found, next) ← arrive.Conn.ingest_sack_blocks iR iM eR eM c0 sack sack_len inspectNew ack
            ok (next, found)
         else ok (c0, false)) = ok (row, learned) ∧
        TcpLayerSackInv.RunsInv lwE sk1 (c.send.una.val + 1) c.send.max.val ∧
        (lwE.view sk1.rows).length = (lwE.view c.sacked.rows).length ∧
        (cm1.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        ColdMaskSound row ∧
        ((((sack_len > 0#u8) && sack_on) = false ∧ sk1 = c.sacked) ∨
          (((sack_len > 0#u8) && sack_on) = true ∧
            ∃ c1 : conn.Conn B E,
              arrive.Conn.ingest_sack_blocks iR iM eR eM c0 sack sack_len inspectNew ack =
                ok (learned, c1) ∧ sk1 = c1.sacked)) ∧
        NextAcked c.send row.send (0 < sack_len.val ∧ c.agreed.sack = .On) := by
      by_cases hsl : (sack_len > 0#u8) && sack_on
      · have blocks : 0 < sack_len.val ∧ c.agreed.sack = .On := by
          obtain ⟨some, on⟩ := (Bool.and_eq_true _ _).mp hsl
          refine ⟨of_decide_eq_true some, ?_⟩
          cases read : c.agreed.sack with
          | On => rfl
          | Off => simp [sack_on, read] at on
        obtain ⟨found, sk1, segments, cm1, nxt, hing, hinv1, hcap1, hdef1, hcms1, first⟩ :=
          ingest_sack_blocks_total_spec iR iM eR eM lwE c0 sack sack_len inspectNew ack hsacked huna_lim
        exact ⟨found, sk1, segments, cm1, nxt,
          by simp only [hsl, ↓reduceIte, hing, bind_ok, uncurry_apply_pair], hinv1, hcap1, hdef1, hcms1,
          Or.inr ⟨hsl, _, hing, rfl⟩, first.from_, fun moved => (Nat.lt_irrefl _ moved).elim, first.within,
          fun low => Or.inl (Nat.le_of_eq (congrArg UScalar.val (first.stays hinv1 (low blocks))))⟩
      · exact ⟨false, c.sacked, c.send_cold.ep_seg_sent, c.cold_mask, c.send.next,
          by simp only [hsl, Bool.false_eq_true, ↓reduceIte]; rfl,
          hsacked, rfl, rfl, hcms0, Or.inl ⟨Bool.eq_false_iff.mpr hsl, rfl⟩,
          Nat.le_refl _, fun moved => (Nat.lt_irrefl _ moved).elim, Nat.le_max_left _ _, fun _ => Or.inl (Nat.le_refl _)⟩
    obtain ⟨learned, sk1, segments, cm1, nxt, hs1_ok, hsk1_inv, hsk1_cap, hdef1, hcms1, h1_src, nextRead⟩ := hs1
    let self1 : conn.Conn B E := { c0 with
      sacked := sk1, incarnation.send_cold.ep_seg_sent := segments, incarnation.cold_mask := cm1,
      incarnation.send.next := nxt }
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
      h3_rcold, h3_alg, h3_ots, h3_r1m, h3_r2m, h3_r2sm, h3_owed, h3_nao,
      ackedUrgent, ackedPath, ackedBytesAt, ackedBytes, ackedOffset, h3_e1, h3_e2, h3_persist, h3_ack,
      h3_tw, h3_twf, h3_wake,
      h3_win, h3_wl1, ⟨h3_wl2, h3_taken⟩, h3_buf_adv, h3_buf_keep, h3_same, ackedDuplicate, h3_deadline, -, ackedRepair, ackedMss,
      h3_hold, h3_stop, h3_prune, h3_skkeep, h3_ecnAdv, h3_dupRun, h3_owner⟩ :=
      ack_stage_spec iR iM eR eM lwB lwE c seg ack mw' ece_on learned
        (((sack_len > 0#u8) && sack_on) ||
          ((seg.text = 0#usize) && (¬ ((seg.flags &&& arrive.FIN) != 0#u8))))
        (fun text fin => by simp [text, fin]) sk1 segments nxt cm1 cm2 tm2 cg2 ecn2 cb2
        hir.2 hcms2 hsend_buf flightWf hsk1_inv hsk1_cap hiss_lo hiss_hi huna_ge hmax_lim hflight_usize hwf2
        hvalid hbound hdef2 he2_1 he2_2 h2_persist h2_ack h2_tw h2_wake
    have advanceStage (adv : c.send.una.val < ack.val) :=
      advancing_ack_stage_spec iR iM eR eM lwB lwE self2 acked ack seg ece_on c.ecn _ hs3_ok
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
        ((sack_len > 0#u8) && sack_on) ece_on (decide (self2.incarnation.send.una < ack)) learned ackedMask h3_sk ackedFloor ackedCeiling ackedCongestion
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
    have hs4 := accept_ack_step4_take_window iR iM eR eM c self2 self3 seg ack offered
      hir.2 hrx_lim hoff_eq rfl h3_rcv h3_max h3_win h3_wl1 h3_wl2 h3_taken
    obtain ⟨w4, wl1_4, wl2_4, tk4, ed4, cm4, pa4, ret4, owes4, ⟨tm4, hs4_ok, waited⟩, h4_upd, h4_low, h4_zwp, ret4_before_syn, clocks4,
      h4_again, owes4Kept⟩ := hs4
    let windowed : conn.Conn B E := { s3_rx with
      owes := owes4,
      incarnation.send := { self3.send with window := w4, wl1 := wl1_4, wl2 := wl2_4, taken := tk4, edge := ed4 },
      incarnation.cold_mask := cm4, incarnation.probe_answered := pa4, incarnation.retrans := ret4, incarnation.timers := tm4 }
    -- The first octet goes again when the window closed after an expiry
    let self4 : conn.Conn B E := TcpEffect.resendIntoClosed windowed
    -- Step 5: zwp_acked (refreshes cold_mask whenever self3.window = 0 || w4 = 0!)
    have hs5 := accept_ack_step5_zwp_acked iR iM eR eM c self3 seg w4 wl1_4 wl2_4 tk4 ed4 cm4 pa4 ret4 owes4 tm4
      h3_cms h3_def h3_now h3_r2sm h3_nao h4_zwp ret4_before_syn clocks4 (waited.frame rfl rfl rfl rfl rfl rfl rfl rfl)
    obtain ⟨cm5, tm5, pa5, ret5, hs5_ok, h5_def, h5_cms, acks, h5_r2sm, h5_nao,
      h5_us, h5_prs, h5_r1, h5_probe, windowStall⟩ := hs5
    let self5 : conn.Conn B E := { self4 with
      incarnation.cold_mask := cm5, incarnation.timers := tm5, incarnation.probe_answered := pa5, incarnation.retrans := ret5 }
    -- Step 6: arm_idle if idle_on
    have hs6 := accept_ack_step6_arm_idle iR iM eR eM self5
    obtain ⟨b5, tm6, ka6, ut6, hb5_ok, hs6_ok, h6_persist, h6_ack, h6_tw, h6_wake,
      h6_rt, h6_off, h6_on⟩ := hs6
    have h6_ack : tm6.ack = self3.timers.ack := h6_ack.trans acks.ack
    have h6_tw : tm6.time_wait = self3.timers.time_wait := h6_tw.trans acks.time_wait
    have h6_rt : tm6.retransmit = self3.timers.retransmit := h6_rt.trans acks.retransmit
    have h6_wake : (tm6.wake.val = min tm6.retransmit.val
          (min tm6.ack.val (min tm6.time_wait.val (min tm6.persist.val tm6.idle.val))) ∨
        tm6 = self3.timers) := by
      rcases h6_wake with h | rfl
      · exact .inl h
      · exact acks.settled.symm.imp (fun h => (congrArg UScalar.val h).trans (TcpEffect.wakeOf_val _)) id
    have h6_off (off : self5.idle = .Off) :
        tm6.idle = self3.timers.idle ∧ ka6 = self5.keep_alive_at ∧ ut6 = self5.user_timeout_at :=
      ⟨(congrArg (·.idle) (h6_off off).1).trans acks.idle, (h6_off off).2⟩
    let self6 : conn.Conn B E := { self5 with incarnation.timers := tm6, incarnation.keep_alive_at := ka6, incarnation.user_timeout_at := ut6 }
    have recvStorage : self6.recv_buffer = c.recv_buffer ∧ self6.early = c.early := by
      obtain ⟨stepped, hs3_plain, steppedTo⟩ := TcpEffect.start_ece_hold_choice_inv hs3_ok
      have kept := TcpLayerArrive.una_step_receive_storage iR iM eR eM self2 seg ack _ _
        ece_on learned stepped hs3_plain
      rcases steppedTo with ⟨-, same⟩ | ⟨-, same⟩ <;> rw [show self6.recv_buffer = acked.recv_buffer from rfl,
        show self6.early = acked.early from rfl, same] <;> exact kept
    -- Step 7: after_ack
    obtain ⟨step, c', haa, hna, hfa⟩ := after_ack_spec iR iM eR eM self6
    have postFlight : AcceptAckFlightPost lwE c self6 c' ack := by
      have rowFlight : PlanningFlightWf lwE self6 :=
        ⟨stageFlight.wf.bounds, stageFlight.wf.beforeSyn⟩
      exact ⟨rowFlight, after_ack_preserves_planning_flight iR iM eR eM rowFlight haa,
        ⟨acked, stageFlight, rfl⟩, fun owed => owes4Kept (stageFlight.owed owed)⟩
    have hrun_all : arrive.Conn.accept_ack iR iM eR eM c seg sack sack_len ack = ok (step, c') := by
      unfold arrive.Conn.accept_ack
      simp only [TcpEffect.start_ece_hold_eq]
      simp only [lift, bind_ok, hoff0, hmw_ok]
      refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok (c.incarnation.state, false))).trans ?_
      · rcases hstate with h | h | h | h | h | h <;> change c.incarnation.state = _ at h <;> rw [h]
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
      refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok (c.agreed.sack, sack_on))).trans ?_
      · dsimp only [sack_on]; cases c.agreed.sack <;> rfl
      simp only [bind_ok, uncurry_apply_pair]
      refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok (self1, learned))).trans ?_
      · by_cases hsl : (sack_len > 0#u8) && sack_on
        · simp only [hsl, ↓reduceIte] at hs1_ok ⊢
          have hrec : (match c.incarnation.congestion.recovery with
              | congestion.Recovery.None => ok (congestion.Recovery.None, false)
              | congestion.Recovery.Fast => ok (congestion.Recovery.Fast, true)
              | congestion.Recovery.Timeout => ok (congestion.Recovery.Timeout, false)) =
              ok (c.incarnation.congestion.recovery, inFast) := by
            dsimp only [inFast]; cases c.incarnation.congestion.recovery <;> rfl
          refine (congrArg (fun x => Std.bind x _) hrec).trans ?_
          simp only [bind_ok, uncurry_apply_pair]
          have hnot : decide (¬ inFast = true) = !inFast := by cases inFast <;> rfl
          simpa only [inspectNew, hnot] using hs1_ok
        · simpa only [hsl, Bool.false_eq_true, ↓reduceIte] using hs1_ok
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
      refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok windowed)).trans ?_
      · exact hs4_ok
      rw [bind_ok]
      refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok self4)).trans ?_
      · exact TcpEffect.resend_into_closed_eq iR iM eR eM windowed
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
            let (found, next) ← arrive.Conn.ingest_sack_blocks iR iM eR eM c0 sack sack_len inspectNew ack
            ok (next, found)
          else ok (c0, false)
        if ece_on then arrive.Conn.handle_ece iR iM eR eM prepared else ok prepared) = ok self2 := by
      simp only [hs1_ok, bind_ok, uncurry_apply_pair]
      exact hs2_ok
    have h6_cms : ColdMaskSound self6 :=
      coldMaskSound_of_window_nz h5_cms rfl rfl rfl rfl rfl rfl rfl rfl id rfl rfl rfl rfl rfl rfl rfl rfl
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
    have basePersist : PersistAcked c self6 :=
      acks.persist.frame h3_persist.symm h3_owed.symm h6_persist rfl rfl rfl rfl rfl rfl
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
        StallClocks c.now c.retrans self6.retrans ∧
        (self6.retrans.probe_since = c.retrans.probe_since ∨ self6.retrans.probe_since = seq.FAR) ∧
        (self6.retrans.retry_since = c.retrans.retry_since ∨ self6.retrans.retry_since = c.now) ∧
        (c.idle = .Off → self6.timers.idle = c.timers.idle ∧ self6.keep_alive_at = c.keep_alive_at ∧
          self6.user_timeout_at = c.user_timeout_at) ∧
        (c.idle = .On → self6.keep_alive_at = keepAliveVal self6 ∧
          self6.user_timeout_at = userTimeoutVal self6 ∧
          self6.timers.idle.val = min (keepAliveVal self6).val (userTimeoutVal self6).val) := by
      intro hnadv
      obtain ⟨s_tm, s_rtt, s_ro, s_ret, -, s_ka, s_ut, s_urg, _⟩ := h3_same hnadv
      have hid5 : self5.idle = c.idle := h3_id
      refine ⟨s_rtt, s_ro, ⟨h3_scu, keptActive.trans s_urg⟩, ?_, ?_, ?_, ?_, fun hoff => ?_, fun hon => ?_⟩
      · change (tm6.retransmit = _ ∨ tm6.retransmit = _) ∧
          (_ → c.timers.retransmit.val ≤ tm6.retransmit.val)
        rw [h6_rt, s_tm]
        exact ⟨h2_rt, h2_deadline⟩
      · show StallClocks c.now c.retrans ret5
        rw [← s_ret]; exact h5_us
      · show ret5.probe_since = _ ∨ ret5.probe_since = _
        rw [← s_ret]; exact h5_prs
      · show ret5.retry_since = _ ∨ ret5.retry_since = _
        rw [← s_ret]; exact h5_us.2
      · obtain ⟨t, k, u⟩ := h6_off (hid5.trans hoff)
        refine ⟨?_, ?_, ?_⟩
        · show tm6.idle = _
          rw [t]
          rw [s_tm]; exact h2_idle
        · show ka6 = _
          rw [k]; exact s_ka
        · show ut6 = _
          rw [u]; exact s_ut
      · obtain ⟨hka6, hut6, hid6⟩ := h6_on (hid5.trans hon)
        have hka_eq : keepAliveVal self6 = keepAliveVal self5 := rfl
        have hnot_sr : c.incarnation.state ≠ .SynReceived := by
          change c.state ≠ .SynReceived
          rcases hstate with h | h | h | h | h | h <;> rw [h] <;> nofun
        have hho6 : TcpEffect.halfOpenPassive self6 = false := by
          unfold TcpEffect.halfOpenPassive TcpEffect.inSynReceived
          have hs6 : self6.incarnation.state = c.incarnation.state := h3_st
          rw [hs6]; cases hs : c.incarnation.state <;> simp [hs] at hnot_sr ⊢
        have hho5 : TcpEffect.halfOpenPassive self5 = false := by
          unfold TcpEffect.halfOpenPassive TcpEffect.inSynReceived
          have hs5 : self5.incarnation.state = c.incarnation.state := h3_st
          rw [hs5]; cases hs : c.incarnation.state <;> simp [hs] at hnot_sr ⊢
        have hut_eq : userTimeoutVal self6 = userTimeoutVal self5 := by
          unfold userTimeoutVal TcpEffect.userTimeoutAt
          simp only [hho6, hho5, Bool.false_eq_true, ↓reduceIte]
          rfl
        rw [hka_eq, hut_eq]
        exact ⟨hka6, hut6, hid6⟩
    have timerHoldKept : self6.ecn.timer_hold = acked.ecn.timer_hold := keptTimerHold
    have duplicateAfter (hnadv : ¬ c.send.una.val < ack.val) :
        AckDuplicateOutcome self2 self6 seg ack ece_on := by
      obtain ⟨position, sent, marker, fresh, capped⟩ := h3_duplicate hnadv
      refine ⟨position, sent, marker, fun same guard => ?_, capped⟩
      obtain ⟨first, rest⟩ := fresh same guard
      exact ⟨(TcpEffect.closedResend_cases windowed).elim (·.trans first) (·.1), rest⟩
    have advancingObservation (data : c.send.iss.val < c.send.una.val) (adv : c.send.una.val < ack.val) :
        AckAdvancingKarn c self6 ack ∧ AckRttObservation iR iM eR eM c seg.stamps c.incarnation.send.una ack self6.rtt hvalid :=
      ⟨(advanceStage adv).2.1, (advanceStage adv).2.2.1 data⟩
    have fullHeldDeadline (adv : c.send.una.val < ack.val) (full : ack = c.send.max)
        (hold : c.ecn.timer_hold = true ∨ self6.ecn.timer_hold = true) : FullAckHeldTimer c self6 := by
      have held2 : ecn2.timer_hold = true := by
        rcases hold with before | after
        · exact h2_mono before
        · exact h3_hold.symm.trans (timerHoldKept.symm.trans after)
      change (_ ∧ _ ∧ tm6.retransmit = _) ∨
        (core.num.U64.saturating_add self3.now (TcpEffect.rtoMs self3)).val ≤ tm6.retransmit.val
      rw [h6_rt]
      refine (h3_deadline adv full (Or.inl held2)).imp_left fun ⟨still, kept⟩ => ?_
      have same : tm2 = c.timers ∧ ecn2 = c.ecn := by
        by_cases echo : ece_on = true
        · have ran : arrive.Conn.handle_ece iR iM eR eM self1 = ok self2 := by
            simpa only [echo, ↓reduceIte] using hs2_ok
          have row : self2 = self1 := handle_ece_kept ran (still echo)
          exact ⟨congrArg conn.Conn.timers row, congrArg conn.Conn.ecn row⟩
        · exact h2_off (Bool.eq_false_iff.mpr echo)
      exact ⟨(congrArg conn.EcnState.timer_hold same.2).symm.trans held2,
        timerHoldKept.trans (h3_hold.trans held2),
        kept.trans (congrArg conn.EcnState.hold_end same.2)⟩
    have advancingTimers (adv : c.send.una.val < ack.val) : AckAdvancingTimers c self6 ack := by
      obtain ⟨⟨t_us, t_ps, t_os, t_rt, t_part, t_urg⟩, t_idle, t_ka, t_ut, t_tw⟩ :=
        advancing_ack_stage_timers iR iM eR eM lwB lwE self2 acked ack seg ece_on c.ecn _ hs3_ok
          hcms2 hsend_buf flightBefore hsk1_inv hiss_lo hiss_hi huna_ge hir.2 hmax_lim hwf2
          hvalid hbound hflight_usize adv
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, keptActive.trans t_urg⟩, fun hoff => ?_, t_tw, ?_⟩
      · exact ⟨h5_us.1.elim (·.trans t_us.1) id, h5_us.2.elim (fun kept => t_us.2.imp kept.trans kept.trans) Or.inr⟩
      · show ret5.probe_since = _ ∨ ret5.probe_since = _
        rcases h5_prs with h | h
        · rw [h]; exact t_ps
        · exact Or.inr h
      · exact h5_us.2.elim (fun kept => t_os.imp kept.trans kept.trans) Or.inr
      · show tm6.retransmit = _ ∨ _ ≤ tm6.retransmit.val ∨ _
        rw [h6_rt]
        rcases t_rt with h | h | ⟨full, -, after, -⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · rcases fullHeldDeadline adv full (Or.inr (timerHoldKept.trans after)) with
            ⟨hold, still, kept⟩ | late
          · exact Or.inr (Or.inr ⟨full, hold, still, h6_rt.symm.trans kept⟩)
          · have clock : self6.now = c.now := h3_now
            exact Or.inr (Or.inl (by rw [← clock, ← h6_rt]; exact late))
      · intro partialAck
        obtain ⟨u3, r3, o3⟩ := t_part partialAck
        refine ⟨h5_us.2.elim (·.trans u3) id, ?_, fun hon => ?_⟩
        · show ret5.r1_advised = false
          cases h : ret5.r1_advised
          · rfl
          · have h' := h5_r1 h
            rw [r3] at h'
            cases h'
        · exact h5_us.2.elim (·.trans (o3 hon)) id
      · obtain ⟨t, k, u⟩ := h6_off (h3_id.trans hoff)
        refine ⟨?_, ?_, ?_⟩
        · show tm6.idle = _
          rw [t]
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
        exact Or.inl ⟨by rw [← state]; exact held, Or.inl (sameDeadline.symm.trans far)⟩
    -- the end of the hold `handle_ece` leaves: that of an older hold, or one RTO after now
    have eceHoldEnd (held : ecn2.timer_hold = true) :
        (c.ecn.timer_hold = true ∧ ecn2.hold_end = c.ecn.hold_end) ∨
          ecn2.hold_end = core.num.U64.saturating_add c.now (TcpEffect.rtoMs c) := by
      by_cases seen : ece_on
      · have ece : arrive.Conn.handle_ece iR iM eR eM self1 = ok self2 := by
          simpa only [seen, ↓reduceIte] using hs2_ok
        rcases handle_ece_hold_end ece with ⟨same, kept⟩ | ⟨-, started⟩
        · exact Or.inl ⟨same.symm.trans held, kept⟩
        · rcases TcpEffect.holdEndFrom_cases self1.ecn
            (core.num.U64.saturating_add self1.now (TcpEffect.rtoMs self1)) with
            own | ⟨older, kept⟩
          · exact Or.inr (started.trans own)
          · exact Or.inl ⟨older, started.trans kept⟩
      · obtain ⟨-, state⟩ := h2_off (Bool.eq_false_iff.mpr seen)
        exact Or.inl ⟨by rw [← state]; exact held, by rw [state]⟩
    have holdEndFar (from_ : (ecn2.timer_hold = true ∧ ecn2.hold_end = seq.FAR) ∨
        (c.ecn.timer_hold = true ∧ c.ecn.hold_end = seq.FAR)) : EcnHoldSource c := by
      rcases from_ with ⟨held, far⟩ | ⟨older, far⟩
      · rcases eceHoldEnd held with ⟨older, kept⟩ | allocated
        · exact Or.inl ⟨older, Or.inr (kept.symm.trans far)⟩
        · exact Or.inr (allocated.symm.trans far)
      · exact Or.inl ⟨older, Or.inr far⟩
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
          with allocated | ⟨held, from_⟩
        · exact Or.inr (Or.inl allocated)
        · exact Or.inr (Or.inr ⟨held, holdEndFar (from_.imp
            (fun ⟨older, kept⟩ => ⟨older, kept.symm.trans far⟩)
            (fun ⟨older, kept⟩ => ⟨older, kept.symm.trans far⟩))⟩)
      · exact Or.inl far
    have keptHoldEnd : self6.ecn.hold_end = acked.ecn.hold_end :=
      (ack_sack_stage_outcome iR iM eR eM lwE _ _ _ _ _ learned ackedMask h3_sk
        ackedFloor ackedCeiling ackedCongestion recoveryRun).hold_end
    have h3_sameHoldEnd (still : ¬ c.send.una.val < ack.val) :
        acked.ecn.hold_end = ecn2.hold_end := by
      rcases h3_dupRun still with ⟨_, run⟩ | ⟨same, _⟩
      · exact duplicate_hold_end hwf2.1 run
      · rw [same]
    have stageHoldEnd : AckHoldEnd c self6 := by
      intro held
      have held3 : acked.ecn.timer_hold = true := timerHoldKept.symm.trans held
      have held2 : ecn2.timer_hold = true := h3_hold.symm.trans held3
      rw [keptHoldEnd]
      have stood : acked.ecn.hold_end = ecn2.hold_end →
          (c.ecn.timer_hold = true ∧ acked.ecn.hold_end = c.ecn.hold_end) ∨
            acked.ecn.hold_end = core.num.U64.saturating_add c.now (TcpEffect.rtoMs c) :=
        fun same => (eceHoldEnd held2).imp (fun ⟨older, kept⟩ => ⟨older, same.trans kept⟩)
          same.trans
      by_cases adv : c.send.una.val < ack.val
      · obtain ⟨advanced, step, ecn⟩ := h3_ecnAdv adv
        have source := TcpEffect.startEceHold_hold_end_source c.ecn ece_on advanced
        have now3 : TcpEffect.rtoFromNow advanced =
            core.num.U64.saturating_add self6.now (TcpEffect.rtoMs self6) := by
          change _ = core.num.U64.saturating_add acked.now (TcpEffect.rtoMs acked)
          rw [step]; rfl
        rw [← step] at source
        rcases source with same | ⟨-, older | own⟩
        · exact (stood (same.trans (congrArg conn.EcnState.hold_end ecn))).imp_right Or.inl
        · exact Or.inl older
        · exact Or.inr (Or.inr (own.trans now3))
      · exact (stood (h3_sameHoldEnd adv)).imp_right Or.inl
    have stageHold : AckHoldSource c self6 := by
      refine ⟨?_, stageHoldEnd⟩
      change self6.ecn.timer_hold = true → tm6.retransmit = seq.FAR →
        EcnHoldSource c ∨ seq.FAR.val ≤ acked.now.val + max 1000 acked.rtt.rto.val
      rw [h6_rt, timerHoldKept]
      intro held far
      by_cases adv : c.send.una.val < ack.val
      · have source := (advanceStage adv).2.2.2 held far
        exact source.imp_left holdEndFar
      · obtain ⟨s_tm, _, _, _, _, _, _, _, s_hold⟩ := h3_same adv
        exact Or.inl (eceHoldSource (s_hold.symm.trans held)
          ((congrArg conn.Timers.retransmit s_tm).symm.trans far))
    have stageSyn (synEdge : c.incarnation.send.una = c.incarnation.send.iss)
        (adv : c.send.una.val < ack.val) :
        ∃ (x : conn.Conn B E) (valid : (RttProofs.config x.incarnation.rtt_config).Valid),
          x.incarnation.rtt_config = c.incarnation.rtt_config ∧
          fictionet_core.rtt.Tcp.begin_data c.incarnation.rtt = ok x.incarnation.rtt ∧
          AckRttObservation iR iM eR eM x seg.stamps c.incarnation.send.una ack self6.incarnation.rtt valid ∧
          SameSampleInputs x c := by
      obtain ⟨x, valid, config, begun, observed, same⟩ :=
        advancing_ack_stage_syn iR iM eR eM lwB lwE self2 acked ack seg ece_on c.ecn _ hs3_ok
          hcms2 hsend_buf flightBefore hsk1_inv hiss_lo hiss_hi huna_ge hir.2 hmax_lim hwf2
          hvalid hbound hflight_usize adv synEdge
      exact ⟨x, valid, config, begun, observed, { same with }⟩
    have stageKept (adv : c.send.una.val < ack.val) : AckKarnKept c self6 ack :=
      advancing_ack_stage_kept iR iM eR eM lwB lwE self2 acked ack seg ece_on c.ecn _ hs3_ok
        hcms2 hsend_buf flightBefore hsk1_inv hiss_lo hiss_hi huna_ge hir.2 hmax_lim hwf2
        hvalid hbound hflight_usize adv
    have eceFrame := h2_frame
    have eceMss := eceFrame.mss_kept
    have eceRepair := eceFrame.repair_kept
    have repair : self6.congestion.repair = c.congestion.repair :=
      sackRepair.trans (ackedRepair.trans eceRepair)
    have mss : self6.congestion.mss = c.congestion.mss :=
      sackMss.trans (ackedMss.trans eceMss)
    have advanceRun (strict : c.send.una.val < ack.val) :
        ∃ advanced, arrive.Conn.advance_una_inner iR iM eR eM self2 ack seg.stamps ece_on = ok advanced ∧
          acked = TcpEffect.startEceHold c.ecn ece_on advanced := by
      have on : ((self2.send.una < ack) && (ack <= self2.send.max)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨strict, hir.2⟩
      obtain ⟨advanced, run, step⟩ := TcpLayerArrive.bind_ok_inv ((ite_eq_left on).symm.trans hs3_ok)
      exact ⟨advanced, run, (TcpLayerArrive.ok_inj step).symm⟩
    have nativeAdvance (strict : c.send.una.val < ack.val) :
        (∃ advanced, arrive.Conn.advance_una_inner iR iM eR eM self2 ack seg.stamps ece_on = ok advanced ∧
          acked = TcpEffect.startEceHold c.ecn ece_on advanced) ∧
        acked.congestion.recover = c.congestion.recover ∧
        (ack.val < c.send.max.val →
          acked.retrans.retry_since = c.now ∧ acked.retrans.retransmissions = 0#u8) := by
      obtain ⟨advanced, run, same⟩ := advanceRun strict
      have copied := acked_octets_lt (iss := c.send.iss) (una := c.send.una) (fin := c.send.fin) hir.2 hflight_usize
      obtain ⟨seen, seenRun, recover, stall, -⟩ :=
        advance_una_inner_keeps_recovery_point iR iM eR eM lwB lwE self2 ack seg.stamps ece_on
          hcms2 hsend_buf flightBefore hsk1_inv hiss_lo hiss_hi huna_ge strict hir.2 hmax_lim hwf2
          hvalid hbound copied
      obtain rfl := TcpLayerArrive.ok_inj (seenRun.symm.trans run)
      exact ⟨⟨seen, run, same⟩, by rw [same]; exact recover.trans h2_frame.recover_kept,
        by rw [same]; exact stall⟩
    have gateRow : TcpLayerTopAckStageGate.limBit self6 = TcpLayerTopAckStageGate.limBit self3 := by
      have k4 : TcpLayerTopAckStageGate.limBit windowed = TcpLayerTopAckStageGate.limBit s3_rx := by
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
      have take : TcpLayerTopAckStageGate.iwBit windowed = TcpLayerTopAckStageGate.iwBit s3_rx := by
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
        obtain ⟨-, -, g4, g5, -, g7⟩ :=
          TcpLayerTopAckStageGate.ingest_gate iR iM eR eM _ _ _ _ _ _ _ run
        exact ⟨⟨g4, Or.inr ⟨{
          input := c0, inspect := _, newUna := ack, learned := _, output := _, una := rfl, max := rfl,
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
    have learnedFrom (yes : learned = true) : SackLearned iR iM eR eM c ack sack sack_len := by
      rcases h1_src with ⟨no, _⟩ | ⟨_, ingested, run, _⟩
      · simp only [no, Bool.false_eq_true, ↓reduceIte] at hs1_ok
        have flag := congrArg Prod.snd (TcpLayerArrive.ok_inj hs1_ok)
        rw [yes] at flag
        cases flag
      · rw [yes] at run
        exact ⟨inspectNew, c0, ingested, rfl, rfl, rfl, run⟩
    have resent : self6.incarnation.resend = self3.incarnation.resend ∨ ResentIntoClosed self3 self6 := by
      rcases TcpEffect.closedResend_cases windowed with same | ⟨first, closed, expired, back, flight, text⟩
      · exact Or.inl same
      · refine Or.inr ⟨first, closed, ?_, back, flight, text⟩
        rcases h4_again with kept | none
        · exact lt_of_lt_of_eq expired kept
        · exact absurd (none ▸ expired) (Nat.lt_irrefl _)
    have stageSack : AckSackStage iR iM eR eM lwE c c.congestion.ssthresh self6 seg ack sack sack_len := by
      refine ⟨self2, acked, self3, {
        ece_frame := h2_frame, prepared_una := rfl, prepared_max := rfl,
        advancing := nativeAdvance, nonadvancing := ackedDuplicate, sack_run := ⟨learned, recoveryRun⟩,
        sack_outcome := ack_sack_stage_outcome iR iM eR eM lwE _ _ _ _ _ learned ackedMask h3_sk
          ackedFloor ackedCeiling ackedCongestion recoveryRun,
        acked_una := h3_una, acked_max := h3_max, row_congestion := rfl, same_duplicate_entry := ?_,
        ece_input := ⟨{ input := self1, ecn := rfl, una := rfl, max := rfl, fin := rfl, run := hs2_ok }⟩,
        advancing_ecn := fun adv => by
          obtain ⟨advanced, step, ecn⟩ := h3_ecnAdv adv
          exact ⟨_, (congrArg (·.ecn) step).trans (congrArg (fun before : conn.EcnState =>
            { before with hold_end := TcpEffect.eceHoldEnd c.ecn ece_on advanced }) ecn)⟩,
        duplicate_run := fun hn => ⟨_, h3_dupRun hn, learnedFrom⟩,
        acked_agreed := h3_ag, row_ecn := rfl, row_recovery_exit := rfl,
        row_resend := resent, row_cold := rfl, row_next := rfl, row_limited_bit := gateRow,
        prepared_resend := rfl, prepared_next := nextRead.at_max rfl, prepared_cold := rfl,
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
      obtain ⟨advanced, run, same⟩ := advanceRun strict
      have copied := acked_octets_lt (iss := c.send.iss) (una := c.send.una) (fin := c.send.fin) hir.2 hflight_usize
      obtain ⟨row, rowRun, timers⟩ :=
        advance_una_inner_timer_frame iR iM eR eM lwB lwE self2 ack seg.stamps ece_on
          hcms2 hsend_buf flightBefore hsk1_inv hiss_lo hiss_hi huna_ge strict hir.2 hmax_lim hwf2
          hvalid hbound copied
      obtain rfl := TcpLayerArrive.ok_inj (rowRun.symm.trans run)
      rw [same]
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
        (self6.incarnation.resend = c.incarnation.resend ∨ ResentIntoClosed c self6) ∧
          self6.send_cold.timer_resent = c.send_cold.timer_resent ∧
          self6.send_cold.rxt = c.send_cold.rxt ∧
          self6.congestion.recovery = c.congestion.recovery := by
      suffices kept : resend3 = c.incarnation.resend ∧ sc3.timer_resent = c.send_cold.timer_resent ∧
          sc3.rxt = c.send_cold.rxt ∧ cg3.recovery = c.congestion.recovery from
        ⟨resent.imp (·.trans kept.1) (·.of_retrans (h3_same hnadv).2.2.2.1), kept.2⟩
      change cg3.recovery ≠ .Fast at notFast
      rcases ack_sack_stage_outcome iR iM eR eM lwE _ _ _ _ _ learned ackedMask h3_sk
          ackedFloor ackedCeiling ackedCongestion recoveryRun with same | entered
      · have e1 : resend3 = acked.incarnation.resend := same.resend
        have e2 : cg3 = acked.incarnation.congestion := same.congestion
        have e3 : sc3.timer_resent = acked.send_cold.timer_resent :=
          congrArg (·.timer_resent) same.send_cold
        have e4 : sc3.rxt = acked.send_cold.rxt := congrArg (·.rxt) same.send_cold
        rw [e2] at notFast
        rw [e1, e3, e4, e2]
        rcases h3_dupRun hnadv with ⟨atUna, run⟩ | ⟨same, _⟩
        · have rxt : acked.send_cold.rxt = c.send_cold.rxt := by
            rcases TcpLayerTopCloseArriveCcSpec.duplicate_cases hwf2.1 run with ⟨_, starts⟩ | ⟨-, keeps⟩
            · exact absurd starts.recovery notFast
            · exact keeps.rxt
          obtain ⟨cmD, rsD, cgD, kaD, ecnD, scD, cbD, dupRun, -, -, -, -, -, -, -, -, -, -, -, -,
              fresh, -, -, -, keptRec, -, frame, _⟩ :=
            TcpLayerTopCloseArriveUnaSpec.duplicate_total_cap_spec iR iM eR eM lwE self2 seg
              ece_on learned hcms2 hsk1_inv (by change seq.CYCLE.val ≤ c.send.una.val; omega)
              atUna.2.1 hmax_lim hwf2
          rw [dupRun] at run
          obtain rfl := TcpLayerArrive.ok_inj run
          have notGuard : ¬ DuplicateRetransmits self2 seg := by
            intro g
            exact notFast (fresh g).2.2.2.2.1
          have notFast2 : self2.congestion.recovery ≠ .Fast := by
            intro f
            exact notFast ((keptRec notGuard).2.trans f)
          obtain ⟨f1, f2⟩ := frame notGuard notFast2
          exact ⟨f1, f2, rxt, (keptRec notGuard).2.trans h2_frame.recovery_kept⟩
        · rw [same]
          exact ⟨rfl, rfl, rfl, h2_frame.recovery_kept⟩
      · obtain ⟨_, _, rec⟩ := entered.recovery
        exact absurd rec.fast notFast
    exact ⟨step, c', self6, ⟨hrun_all, h3_st, h3_now, postFlight, h3_ao, h3_rep, h3_fin, h3_kao, baseAck,
      basePersist, ⟨baseTw, h3_twf, baseWake⟩, sameAck,
      (fun hnadv => ⟨mw', self2, hmw_val, postEceRun, rfl, rfl, rfl, rfl, rfl, rfl, h2_frame,
        duplicateAfter hnadv⟩),
      advancingObservation, fullHeldDeadline, advancingTimers,
      fun unacked => hna (hna' unacked), fun acked waiting => (hfa (hfa' acked)).1 (h3_st.trans waiting),
      fun acked closing => (hfa (hfa' acked)).2.1 (h3_st.trans closing)⟩,
      haa, ⟨stageSack, ackStall⟩, stageSyn, h6_cms, h5_def, h3_wf, h3_bd, h3_rcfg,
      h3_bwf, h3_bcap, h3_sk, h3_skcap, h3_iss, h3_una, h3_max,
      { nextRead.advanced (after := acked.send) rfl hir.2 h3_una h3_max h3_nxt with },
      by rw [show self6.send.max_window = mw' from h3_mw]; exact hmw_val,
      h3_rcv, h3_now, h3_en, h3_ag, h3_tbs, h3_tml, h3_na, h3_id, h3_tsr,
      h3_las, h3_ls, h3_ad, h3_op, h3_isn, h3_pu, h3_bnd, h3_rst, h3_kam, h3_utm,
      h3_lh, h3_kaf, h3_se, h3_gen, h3_tos, h3_hl, h3_ch, h3_rcold, h3_alg, h3_ots,
      h3_r1m, h3_r2m, h5_r2sm, h5_nao, h3_scu, h3_scpm, h3_sctba, h3_sctb, h3_scto,
      keptEnabled.trans h3_e1, keptEceOwed.trans h3_e2, rfl, rfl,
      ⟨fun hle => h4_upd hle, fun hlt => h4_low hlt, fun hadv => h3_buf_adv hadv,
        fun hn => h3_buf_keep hn⟩,
      stageArmed, stageKept, fun adv => (advanceStage adv).2.1,
      recvStorage.1, recvStorage.2, stageHold, repair, mss,
      ⟨fun held => timerHoldKept.trans (h3_hold.trans (h2_mono held)),
        fun zero => h5_probe (Or.inr zero), stageRearm, stageStop,
        ⟨mw', sk1, hmw_val, h1_src.imp id (fun ⟨b, c1, run, eq⟩ => ⟨b, learned, c1, run, eq⟩),
          h3_skkeep, h3_prune⟩⟩, resendFrame⟩

end SyncAck

end TcpLayerTopCloseArriveAckSyncSpec
