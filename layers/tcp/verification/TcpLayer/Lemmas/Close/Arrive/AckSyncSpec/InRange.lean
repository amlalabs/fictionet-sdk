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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Ack.OfSynSpec
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Core
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Frames
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveFinSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Effect.Conn.TimersNone

/-! # In-range TCP acknowledgment facts and their producer -/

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

/-- The row facts shared by the in-range ACK proofs. -/
structure AckInRange (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c c' : conn.Conn B E) (seg : arrive.Seg) (ack : U64) (step : arrive.Step) : Prop where
  cold_mask_sound : ColdMaskSound c'
  deferred_mask : (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (match c'.state with | .Closed => 0 | _ => (c.cold_mask.val &&& conn.COLD_DEFERRED.val))
  congestion_wf : CongestionWf c'.congestion c'.cc.cubic
  rtt_bounded : (RttProofs.tcp c'.rtt).Bounded
  rtt_config_kept : c'.rtt_config = c.rtt_config
  next_rtt_config_kept : c'.next_rtt_config = c.next_rtt_config
  send_ring : RingWf lwB c'.send_buffer
  send_storage_length : (lwB.view c'.send_buffer.storage).length = (lwB.view c.send_buffer.storage).length
  sacked_runs : TcpLayerSackInv.RunsInv lwE c'.sacked (c'.send.una.val + 1) c'.send.max.val
  sack_storage_length : (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length
  iss_kept : c'.send.iss = c.send.iss
  una_after : c'.send.una = (if c.send.una.val < ack.val then ack else c.send.una)
  max_kept : c'.send.max = c.send.max
  next_after : c'.send.next = (if c.send.una.val < ack.val then
      (if c.send.next < ack then ack else c.send.next) else c.send.next)
  max_window_after : c'.send.max_window.val = max c.send.max_window.val (TcpEffect.offeredWindow c.agreed.send_shift seg)
  recv_kept : c'.recv = c.recv
  clock_kept : c'.now = c.now
  ends_kept : c'.ends = c.ends
  agreed_kept : c'.agreed = c.agreed
  tx_base_sum_kept : c'.tx_base_sum = c.tx_base_sum
  tx_max_len_kept : c'.tx_max_len = c.tx_max_len
  nagle_kept : c'.nagle = c.nagle
  idle_kept : c'.idle = c.idle
  ts_recent_kept : c'.ts_recent = c.ts_recent
  last_ack_sent_kept : c'.last_ack_sent = c.last_ack_sent
  last_send_kept : c'.last_send = c.last_send
  ack_delay_kept : c'.ack_delay_ms = c.ack_delay_ms
  opened_kept : c'.opened = c.opened
  isn_kept : c'.isn = c.isn
  probes_unanswered_kept : c'.probes_unanswered = c.probes_unanswered
  bound_kept : c'.bound = c.bound
  reset_kept : c'.reset = c.reset
  keep_alive_ms_kept : c'.keep_alive_ms = c.keep_alive_ms
  user_timeout_ms_kept : c'.user_timeout_ms = c.user_timeout_ms
  last_heard_kept : c'.last_heard = c.last_heard
  keep_alive_from_kept : c'.keep_alive_from = c.keep_alive_from
  soft_error_kept : c'.soft_error = c.soft_error
  generation_kept : c'.generation = c.generation
  tos_kept : c'.tos = c.tos
  hop_limit_kept : c'.hop_limit = c.hop_limit
  challenge_kept : c'.challenge = c.challenge
  recv_cold_kept : c'.recv_cold = c.recv_cold
  algorithm_kept : c'.settings.algorithm = c.settings.algorithm
  offer_timestamps_kept : c'.offer_timestamps = c.offer_timestamps
  settings_kept : c'.settings = c.settings
  orphaned_kept : c'.orphaned = c.orphaned
  r2_ms_kept : c'.settings.r2_ms = c.settings.r2_ms
  r2_syn_ms_kept : c'.retrans.r2_syn_ms = c.retrans.r2_syn_ms
  probe_seen_kept : c'.retrans.probe_seen = c.retrans.probe_seen
  negative_advice_kept : c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed
  urgent_send_kept : c'.send_cold.urgent = c.send_cold.urgent
  path_mss_kept : c'.send_cold.path_mss = c.send_cold.path_mss
  ts_bytes_at_kept : c'.send_cold.ts_bytes_at = c.send_cold.ts_bytes_at
  ts_bytes_kept : c'.send_cold.ts_bytes = c.send_cold.ts_bytes
  ts_bytes_offset_kept : c'.send_cold.ts_offset = c.send_cold.ts_offset
  ecn_enabled_kept : c'.ecn.enabled = c.ecn.enabled
  ece_owed_kept : c'.ecn.ece_owed = c.ecn.ece_owed
  has_rx_ack_window : c'.has_rx_ack_window = true
  last_rx_ack_window : c'.last_rx_ack_window = seg.window
  flight_stage : ∃ beforeFin : conn.Conn B E,
    AcceptAckFlightPost lwE c beforeFin c' ack ∧
      (c'.state ≠ .Closed → c'.owes = beforeFin.owes ∧ c'.flight = beforeFin.flight)
  receive_storage : c'.recv_buffer = c.recv_buffer ∧ c'.early = c.early
  fin_transition :
    let finAcked : Bool := match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false
    (finAcked = false →
      step = .Go ∧ c'.state = c.state ∧ c'.ack_owed = c.ack_owed ∧
      c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧ c'.keep_alive_owed = c.keep_alive_owed) ∧
    (finAcked = true →
      (c.state = .FinWait1 →
        step = .Go ∧ c'.state = .FinWait2 ∧ c'.changed = true ∧
        c'.ack_owed = c.ack_owed ∧ c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧
        c'.keep_alive_owed = c.keep_alive_owed) ∧
      (c.state = .Closing →
        step = .Go ∧ c'.state = .TimeWait ∧ c'.changed = true ∧
        c'.ack_owed = c.ack_owed ∧ c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧
        c'.keep_alive_owed = c.keep_alive_owed ∧
        c'.timers.retransmit = seq.FAR ∧ c'.timers.ack = seq.FAR ∧
        c'.timers.persist = seq.FAR ∧ c'.timers.idle = seq.FAR ∧
        c'.timers.time_wait.val = min (c.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
        c'.timers.wake = c'.timers.time_wait ∧
        c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧
        c'.incarnation.tw_at_far = decide (c.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val)) ∧
      (c.state = .LastAck →
        step = .Drop ∧ c'.state = .Closed ∧ c'.changed = true ∧
        c'.owes = resetOwes c.reset ∧ c'.ack_owed = false ∧
        c'.timers = conn.Timers.NONE ∧ c'.send.fin = .None ∧
        c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧
        c'.keep_alive_owed = conn.KeepAlive.No ∧ c'.reopen = reopenStateNoneVal ∧
        c'.reports = { c.reports with close := .Normal, pending := true } ∧
        c'.recv_buffer = c.recv_buffer ∧ c'.early = c.early ∧ c'.tw_at_far = false) ∧
      (c.state ≠ .FinWait1 → c.state ≠ .Closing → c.state ≠ .LastAck →
        step = .Go ∧ c'.state = c.state ∧ c'.ack_owed = c.ack_owed ∧
        c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧ c'.keep_alive_owed = c.keep_alive_owed))

variable {iR iM eR eM} in
/-- The ACK check only sets `owes` on a row it leaves open (`Conn::advance_una_inner` and
`update_window_scaled` set it; only `close_row`, on the LAST-ACK close, writes it otherwise). -/
theorem AckInRange.owes_kept {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {c c' : conn.Conn B E} {seg : arrive.Seg} {ack : U64} {step : arrive.Step}
    (facts : AckInRange iR iM eR eM lwB lwE c c' seg ack step) (open_ : c'.state ≠ .Closed)
    (owed : c.owes = true) : c'.owes = true := by
  obtain ⟨beforeFin, post, same⟩ := facts.flight_stage
  rw [(same open_).1]
  exact post.owed owed

/-- `accept_ack` on any non-`TimeWait` synchronized state (`Established`,
`FinWait1`, `FinWait2`, `CloseWait`, `Closing`, `LastAck`) for an ACK inside
`[SND.UNA - MAX.SND.WND, SND.NXT]`: the exact post-`after_ack` transitions and
all preserved `SlotWf`/`RowsInv` invariants. -/
theorem accept_ack_sync_detail_spec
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
    ∃ (step : arrive.Step) (c' : conn.Conn B E),
      arrive.Conn.accept_ack iR iM eR eM c seg sack sack_len ack = ok (step, c') ∧
      (AckInRange iR iM eR eM lwB lwE c c' seg ack step) ∧
      (c.send.una.val < ack.val → ack.val < c.send.max.val →
        c'.state ≠ .Closed → c'.state ≠ .TimeWait →
        AckRtoArmed c c') ∧
      (c'.timers.persist = c.timers.persist ∨ c'.timers.persist = seq.FAR) ∧
      -- The delayed-ACK timer: kept, except where CLOSING and LAST-ACK clear it above.
      (c.state ≠ .Closing → c.state ≠ .LastAck → c'.timers.ack = c.timers.ack) ∧
      -- The closing deadline is preserved unless this ACK moves the state and arms or clears it.
      (c.state ≠ .Closing → c.state ≠ .LastAck →
        ((c.state ≠ .FinWait1 ∨ c'.state ≠ .FinWait2 ∨ c'.orphaned = false) →
          c'.timers.time_wait = c.timers.time_wait ∧ c'.incarnation.tw_at_far = c.incarnation.tw_at_far) ∧
        (c'.timers.wake.val = min c'.timers.retransmit.val
          (min c'.timers.ack.val (min c'.timers.time_wait.val
            (min c'.timers.persist.val c'.timers.idle.val))) ∨
         c'.timers = c.timers)) ∧
      -- In-range ACK: SND.WND, SND.WL1, SND.WL2 after `take_window` (taken from the
      -- segment when SND.UNA ≤ SEG.ACK and it is newer than the last update; else
      -- SND.WL1 and SND.WL2 unchanged and SND.WND shrunk by the octets acknowledged
      -- unless they already name this segment), and the send buffer after
      -- `advance_una_inner`.
      ((c.send.una.val ≤ ack.val →
          ∃ pos : U64, seq.lift_seq c.recv.next seg.seq = ok pos ∧
            ((TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
              (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
               TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = true →
              c'.send.window.val = TcpEffect.offeredWindow c.agreed.send_shift seg ∧
              c'.send.wl1 = pos ∧ c'.send.wl2 = ack) ∧
            ((TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
              (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
               TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = false →
              c'.send.window.val = (if c.send.wl1 = pos ∧ c.send.wl2 = ack then c.send.window.val
                else c.send.window.val - (ack.val - c.send.una.val)) ∧
              c'.send.wl1 = c.send.wl1 ∧ c'.send.wl2 = c.send.wl2)) ∧
        (ack.val < c.send.una.val →
          c'.send.window = c.send.window ∧ c'.send.wl1 = c.send.wl1 ∧ c'.send.wl2 = c.send.wl2) ∧
        (c.send.una.val < ack.val →
          c'.send_buffer.len.val = c.send_buffer.len.val -
            (min ack.val (match c.send.fin with
              | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
              max c.send.una.val (c.send.iss.val + 1)) ∧
          ∀ k, k < c'.send_buffer.len.val →
            ringByteAt lwB c'.send_buffer k = ringByteAt lwB c.send_buffer
              ((min ack.val (match c.send.fin with
                | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
                max c.send.una.val (c.send.iss.val + 1)) + k)) ∧
        (¬ c.send.una.val < ack.val → c'.send_buffer = c.send_buffer)) ∧
      -- In-range ACK that acknowledges nothing new (SEG.ACK ≤ SND.UNA), outside FIN-WAIT-1,
      -- CLOSING and LAST-ACK: the RTT state and the reopen state kept; the retransmission
      -- timer kept or armed by `handle_ece` (RFC 3168 section 6.1.2, cwnd at one segment) at
      -- now + RTO; SND.UNA's time and the outstanding time kept or set to now and the probe
      -- time kept or cleared by `zwp_acked`; the idle timer and its deadlines kept when idle
      -- is off and set by `arm_idle` when it is on.
      (c.state ≠ .FinWait1 → c.state ≠ .Closing → c.state ≠ .LastAck →
        ¬ c.send.una.val < ack.val →
        c'.rtt = c.rtt ∧ c'.reopen = c.reopen ∧
        (c'.send_cold.urgent = c.send_cold.urgent ∧
          c'.send_cold.urgent_active = c.send_cold.urgent_active) ∧
        ((c'.timers.retransmit = c.timers.retransmit ∨
           c'.timers.retransmit = core.num.U64.saturating_add c.now (TcpEffect.rtoMs c)) ∧
          (c.timers.retransmit ≠ seq.FAR →
            c.timers.retransmit.val ≤ c'.timers.retransmit.val)) ∧
        (ackClocks c'.retrans = ackClocks c.retrans ∨ ackClocks c'.retrans = (c.now, c.now)) ∧
        (c'.retrans.probe_since = c.retrans.probe_since ∨ c'.retrans.probe_since = seq.FAR) ∧
        (c'.outstanding_since = c.outstanding_since ∨ c'.outstanding_since = c.now) ∧
        (c.idle = .Off → c'.timers.idle = c.timers.idle ∧ c'.keep_alive_at = c.keep_alive_at ∧
          c'.user_timeout_at = c.user_timeout_at) ∧
        (c.idle = .On → c'.keep_alive_at = keepAliveVal c' ∧ c'.user_timeout_at = userTimeoutVal c' ∧
          c'.timers.idle.val = min (keepAliveVal c').val (userTimeoutVal c').val)) ∧
      (c.state ≠ .FinWait1 → c.state ≠ .Closing → c.state ≠ .LastAck →
        ¬ c.send.una.val < ack.val →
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
          AckDuplicateOutcome before c' seg ack
            ((match c.agreed.ecn with | .Off => false | .On => true) &&
              ((seg.flags &&& arrive.ECE) != 0#u8))) ∧
      (c.state = .Established → c.send.iss.val < c.send.una.val →
        c.send.una.val < ack.val → AckAdvancingKarn c c' ack ∧
          AckRttObservation iR iM eR eM c seg.stamps ack c'.rtt hvalid) ∧
      (c.state = .Established → c.send.una.val < ack.val → ack = c.send.max →
        ((((match c.agreed.ecn with | .Off => false | .On => true) &&
          ((seg.flags &&& arrive.ECE) != 0#u8)) = false ∧ c.ecn.timer_hold = true) ∨
          c'.ecn.timer_hold = true) →
        (core.num.U64.saturating_add c'.now (TcpEffect.rtoMs c')).val ≤ c'.timers.retransmit.val) ∧
      (c.state = .Established → c.send.una.val < ack.val →
        AckAdvancingTimers c c' ack ((match c.agreed.ecn with | .Off => false | .On => true) &&
          ((seg.flags &&& arrive.ECE) != 0#u8))) ∧
      (c.state = .Established → c'.timers.persist = c.timers.persist) ∧
      AckProbeAnswer c c' ∧
      (c.send.una.val < ack.val → AckKarnKept c c' ack) ∧
      (c'.state ≠ .Closed → c'.state ≠ .TimeWait →
        AckHoldSource c c') ∧
      c'.congestion.repair = c.congestion.repair ∧ c'.congestion.mss = c.congestion.mss := by
    obtain ⟨step, c', r, ⟨hrun_all, h3_st, -, flightStage, h3_ao, h3_rep, h3_fin, h3_kao, baseAck,
        basePersist, ⟨baseTw, h3_twf, baseWake⟩, stageSame, stageDuplicate, stageObservation,
        stageHeld, stageTimers, -⟩,
      haa, ⟨sackStage, _⟩, -, h6_cms, h5_def, h3_wf, h3_bd, ⟨h3_rcfg, h3_nrtt⟩,
      h3_bwf, h3_bcap, h3_sk, h3_skcap, h3_iss, h3_una, h3_max, h3_nxt, h_mw,
      h3_rcv, h3_now, h3_en, h3_ag, h3_tbs, h3_tml, h3_na, h3_id, h3_tsr,
      h3_las, h3_ls, h3_ad, h3_op, h3_isn, h3_pu, h3_bnd, h3_rst, h3_kam, h3_utm,
      h3_lh, h3_kaf, h3_se, h3_gen, h3_tos, h3_hl, h3_ch, h3_rcold, h3_alg, h3_ots,
      h3_r1m, h3_r2m, h5_r2sm, h5_ps, h5_nao, h3_scu, h3_scpm, h3_sctba, h3_sctb, h3_scto,
      h3_e1, h3_e2, h_rx1, h_rx2,
      ⟨h4_upd, h4_low, h3_buf_adv, h3_buf_keep⟩,
      stageArmed, stageProbe, stageKept, -, bufferStorage, earlyStorage, stageHold, stageRepair, stageMss,
      -⟩ :=
      accept_ack_stage_core iR iM eR eM lwB lwE c seg sack sack_len ack hir hstate hcms hsend_buf
        flightWf hsacked hiss_lo hiss_hi huna_ge _huna_le_max hmax_lim huna_lim hrx_lim hsh hwf hvalid hbound
        hflight_usize
    obtain ⟨_, _, _, stage⟩ := sackStage
    obtain ⟨_, _, _, _, _, _, _, owner, _⟩ := after_ack_congestion_frame iR iM eR eM r haa
    have keptOwner : c'.orphaned = c.orphaned := owner.trans stage.row_owner
    have recvStorage := And.intro bufferStorage earlyStorage
    obtain ⟨step', c'', haa', hna, hfa⟩ := after_ack_spec iR iM eR eM r
    rw [haa] at haa'
    obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj haa')
    subst sameStep
    subst sameRow
    have h6_st : r.state = c.state := h3_st
    have h6_una_val : r.send.una.val = (if c.send.una.val < ack.val then ack.val else c.send.una.val) := by
      rw [h3_una]; split <;> rfl
    have hfa_iff : (match r.send.fin with | .Sent at' => decide (r.send.una.val > at'.val) | _ => false) =
        (match c.send.fin with | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val) | _ => false) := by
      rw [h3_fin, h6_una_val]
    have persists : c'.timers.persist = c.timers.persist ∨ c'.timers.persist = seq.FAR := by
      by_cases fin : (match r.send.fin with
          | .Sent at' => r.send.una.val > at'.val | _ => false)
      · obtain ⟨wait, closing, last, other⟩ := hfa fin
        by_cases isWait : r.state = .FinWait1
        · obtain ⟨_, idleOff, idleOn⟩ := wait isWait
          cases idle : r.idle with
          | Off =>
            have same := idleOff idle
            exact Or.inl (by rw [same]; unfold TcpEffect.armedFinWait2; split <;> exact basePersist)
          | On =>
            obtain ⟨timer, wake, same, _, _⟩ := idleOn idle
            exact Or.inl (by rw [same]; unfold TcpEffect.armedFinWait2; split <;> exact basePersist)
        · by_cases isClosing : r.state = .Closing
          · obtain ⟨_, timers, same, _, _, cleared, _⟩ := closing isClosing
            exact Or.inr (by rw [same]; exact cleared)
          · by_cases isLast : r.state = .LastAck
            · obtain ⟨_, same⟩ := last isLast
              exact Or.inr (by rw [same]; change conn.Timers.NONE.persist = seq.FAR; rw [conn.Timers.NONE_eq])
            · obtain ⟨_, same⟩ := other isWait isClosing isLast
              exact Or.inl (by rw [same]; exact basePersist)
      · obtain ⟨_, same⟩ := hna fin
        exact Or.inl (by rw [same]; exact basePersist)
    have ackKept : c.state ≠ .Closing → c.state ≠ .LastAck → c'.timers.ack = c.timers.ack := by
      intro hnc hnl
      by_cases fin : (match r.send.fin with
          | .Sent at' => r.send.una.val > at'.val | _ => false)
      · obtain ⟨wait, -, -, other⟩ := hfa fin
        by_cases isWait : r.state = .FinWait1
        · obtain ⟨_, idleOff, idleOn⟩ := wait isWait
          cases idle : r.idle with
          | Off => rw [idleOff idle]; unfold TcpEffect.armedFinWait2; split <;> exact baseAck
          | On =>
            obtain ⟨_, _, same, _, _⟩ := idleOn idle
            rw [same]; unfold TcpEffect.armedFinWait2; split <;> exact baseAck
        · obtain ⟨_, same⟩ := other isWait (fun state => hnc (h6_st.symm.trans state)) (fun state => hnl (h6_st.symm.trans state))
          rw [same]; exact baseAck
      · obtain ⟨_, same⟩ := hna fin
        rw [same]; exact baseAck
    have twKept : c.state ≠ .Closing → c.state ≠ .LastAck →
        ((c.state ≠ .FinWait1 ∨ c'.state ≠ .FinWait2 ∨ c'.orphaned = false) →
          c'.timers.time_wait = c.timers.time_wait ∧ c'.incarnation.tw_at_far = c.incarnation.tw_at_far) ∧
        (c'.timers.wake.val = min c'.timers.retransmit.val
          (min c'.timers.ack.val (min c'.timers.time_wait.val
            (min c'.timers.persist.val c'.timers.idle.val))) ∨
         c'.timers = c.timers) := by
      intro hnc hnl
      by_cases fin : (match r.send.fin with
          | .Sent at' => r.send.una.val > at'.val | _ => false)
      · obtain ⟨wait, -, -, other⟩ := hfa fin
        by_cases isWait : r.state = .FinWait1
        · obtain ⟨_, idleOff, idleOn⟩ := wait isWait
          cases idle : r.idle with
          | Off =>
            rw [idleOff idle]
            cases owner : r.orphaned with
            | false => simpa only [TcpEffect.armedFinWait2, owner, Bool.false_eq_true, ↓reduceIte]
                using And.intro (fun _ => And.intro baseTw h3_twf) baseWake
            | true =>
              have start : c.state = .FinWait1 := h6_st.symm.trans isWait
              refine ⟨fun noArm => ?_, Or.inl ?_⟩
              · simp [start, TcpEffect.armedFinWait2, owner] at noArm
              · simp only [TcpEffect.armedFinWait2, owner, ↓reduceIte]
                exact TcpEffect.wakeOf_val _
          | On =>
            obtain ⟨_, _, same, _, hw⟩ := idleOn idle
            rw [same]
            refine ⟨fun noArm => ?_, Or.inl hw⟩
            cases owner : r.orphaned with
            | false =>
              simp only [TcpEffect.armedFinWait2, owner, Bool.false_eq_true, ↓reduceIte]
              exact ⟨baseTw, h3_twf⟩
            | true =>
              have start : c.state = .FinWait1 := h6_st.symm.trans isWait
              simp [start, TcpEffect.armedFinWait2, owner] at noArm
        · obtain ⟨_, same⟩ := other isWait (fun state => hnc (h6_st.symm.trans state)) (fun state => hnl (h6_st.symm.trans state))
          rw [same]; exact ⟨fun _ => ⟨baseTw, h3_twf⟩, baseWake⟩
      · obtain ⟨_, same⟩ := hna fin
        rw [same]; exact ⟨fun _ => ⟨baseTw, h3_twf⟩, baseWake⟩
    have ordinaryAfterAckRow (hn1 : c.state ≠ .FinWait1) (hnc : c.state ≠ .Closing)
        (hnl : c.state ≠ .LastAck) : c' = r := by
      by_cases fin : (match r.send.fin with
          | .Sent at' => r.send.una.val > at'.val | _ => false)
      · obtain ⟨-, -, -, other⟩ := hfa fin
        exact (other (fun state => hn1 (h6_st.symm.trans state)) (fun state => hnc (h6_st.symm.trans state))
          (fun state => hnl (h6_st.symm.trans state))).2
      · exact (hna fin).2
    -- `after_ack` keeps the Karn marker: FIN-WAIT-1 whose FIN this ACK covers moves to
    -- FIN-WAIT-2 with the idle deadlines rewritten, CLOSING to TIME-WAIT with its timers set,
    -- LAST-ACK to CLOSED, and every other row is kept; none of them writes the marker.
    have karnSame : c'.karn = r.karn :=
      (after_ack_sender_frame iR iM eR eM r haa).1
    have establishedPersist (established : c.state = .Established) :
        c'.timers.persist = c.timers.persist := by
      rw [ordinaryAfterAckRow (by simp [established]) (by simp [established])
        (by simp [established])]
      exact basePersist
    have establishedRow (established : c.state = .Established) : c' = r :=
      ordinaryAfterAckRow (by simp [established]) (by simp [established]) (by simp [established])
    have sendAfter : c'.send.window = r.send.window ∧ c'.send.wl1 = r.send.wl1 ∧
        c'.send.wl2 = r.send.wl2 ∧ c'.send_buffer = r.send_buffer ∧
        c'.send.iss = r.send.iss ∧ c'.send.una = r.send.una := by
      by_cases fin : (match r.send.fin with
          | .Sent at' => r.send.una.val > at'.val | _ => false)
      · obtain ⟨wait, closing, last, other⟩ := hfa fin
        by_cases isWait : r.state = .FinWait1
        · obtain ⟨_, idleOff, idleOn⟩ := wait isWait
          cases idle : r.idle with
          | Off => rw [idleOff idle]; unfold TcpEffect.armedFinWait2; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          | On =>
            obtain ⟨_, _, same, _, _⟩ := idleOn idle
            rw [same]; unfold TcpEffect.armedFinWait2; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · by_cases isClosing : r.state = .Closing
          · obtain ⟨_, _, same, _⟩ := closing isClosing
            rw [same]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          · by_cases isLast : r.state = .LastAck
            · obtain ⟨_, same⟩ := last isLast
              rw [same]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
            · obtain ⟨_, same⟩ := other isWait isClosing isLast
              rw [same]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · obtain ⟨_, same⟩ := hna fin
        rw [same]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have armedFinal (adv : c.send.una.val < ack.val) (notFull : ack.val < c.send.max.val)
        (notClosed : c'.state ≠ .Closed) (notWait : c'.state ≠ .TimeWait) :
        AckRtoArmed c c' := by
      obtain ⟨timer, clock, rtt, hold⟩ := after_ack_retransmit_frame iR iM eR eM r haa notClosed notWait
      unfold AckRtoArmed
      rw [timer, clock, rtt, hold]
      exact stageArmed adv notFull
    have holdFinal
        (notClosed : c'.state ≠ .Closed) (notWait : c'.state ≠ .TimeWait) :
        AckHoldSource c c' := by
      obtain ⟨timer, clock, rtt, hold⟩ := after_ack_retransmit_frame iR iM eR eM r haa notClosed notWait
      unfold AckHoldSource
      rw [timer, clock, rtt, hold]
      exact stageHold
    have afterAckFields : c'.probe_answered = r.probe_answered ∧
        c'.congestion.repair = r.congestion.repair ∧ c'.congestion.mss = r.congestion.mss := by
      by_cases fin : (match r.send.fin with
          | .Sent at' => r.send.una.val > at'.val | _ => false)
      · obtain ⟨wait, closing, last, other⟩ := hfa fin
        by_cases isWait : r.state = .FinWait1
        · obtain ⟨_, idleOff, idleOn⟩ := wait isWait
          cases idle : r.idle with
          | Off => rw [idleOff idle]; unfold TcpEffect.armedFinWait2; split <;> exact ⟨rfl, rfl, rfl⟩
          | On =>
            obtain ⟨_, _, same, _, _⟩ := idleOn idle
            rw [same]; unfold TcpEffect.armedFinWait2; split <;> exact ⟨rfl, rfl, rfl⟩
        · by_cases isClosing : r.state = .Closing
          · obtain ⟨_, _, same, _⟩ := closing isClosing
            rw [same]; exact ⟨rfl, rfl, rfl⟩
          · by_cases isLast : r.state = .LastAck
            · obtain ⟨_, same⟩ := last isLast
              rw [same]; exact ⟨rfl, rfl, rfl⟩
            · obtain ⟨_, same⟩ := other isWait isClosing isLast
              rw [same]; exact ⟨rfl, rfl, rfl⟩
      · obtain ⟨_, same⟩ := hna fin
        rw [same]; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨probeAfter, repairAfter, mssAfter⟩ := afterAckFields
    have probeAnswer : AckProbeAnswer c c' := by
      obtain ⟨kept, zero⟩ := stageProbe
      obtain ⟨window, _, _, _, iss, una⟩ := sendAfter
      refine ⟨?_, fun acked hw hs => ?_⟩
      · rw [probeAfter]; exact kept
      · rw [iss, una] at acked
        rw [probeAfter]
        exact zero acked (window.symm.trans hw) hs
    obtain ⟨hw', hl1', hl2', hb', _, _⟩ := sendAfter
    refine ⟨step, c', hrun_all, ?_, armedFinal, persists, ackKept, twKept,
      ⟨fun hle => ?winUp, fun hlt => ?winLow, fun hadv => ?bufAdv, fun hn => ?bufKeep⟩,
      (fun hn1 hnc hnl hnadv => by rw [ordinaryAfterAckRow hn1 hnc hnl]; exact stageSame hnadv),
      (fun hn1 hnc hnl hnadv => by rw [ordinaryAfterAckRow hn1 hnc hnl]; exact stageDuplicate hnadv),
      (fun established data adv => by rw [establishedRow established]; exact stageObservation data adv),
      (fun established adv full hold => by
        rw [establishedRow established] at hold ⊢; exact stageHeld adv full hold),
      (fun established adv => by rw [establishedRow established]; exact stageTimers adv),
      establishedPersist, probeAnswer,
      (fun adv off active below => by
        rw [karnSame]; exact stageKept adv off active below), holdFinal, repairAfter.trans stageRepair,
      mssAfter.trans stageMss⟩
    case winUp =>
      obtain ⟨pos, hpos, hT, hF⟩ := h4_upd hle
      refine ⟨pos, hpos, fun h => ?_, fun h => ?_⟩
      · obtain ⟨a, b, d⟩ := hT h
        exact ⟨by rw [hw']; exact a, hl1'.trans b, hl2'.trans d⟩
      · obtain ⟨a, b, d⟩ := hF h
        exact ⟨by rw [hw']; exact a, hl1'.trans b, hl2'.trans d⟩
    case winLow =>
      obtain ⟨a, b, d⟩ := h4_low hlt
      exact ⟨hw'.trans a, hl1'.trans b, hl2'.trans d⟩
    case bufAdv => rw [hb']; exact h3_buf_adv hadv
    case bufKeep => rw [hb']; exact h3_buf_keep hn
    set finAcked := (match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false) with hfinAcked
    cases hfinb : finAcked with
    | false =>
      have hna' : ¬ (match r.send.fin with | .Sent at' => r.send.una.val > at'.val | _ => false) := by
        have h1 : (match r.send.fin with | .Sent at' => decide (r.send.una.val > at'.val) | _ => false) = false :=
          hfa_iff.trans hfinb
        cases hf : r.send.fin with
        | None => simp
        | Queued => simp
        | Sent at' => simpa [hf] using h1
      obtain ⟨rfl, rfl⟩ := hna hna'
      exact {
        cold_mask_sound := h6_cms
        deferred_mask := (by rw [h6_st]; rcases hstate with h | h | h | h | h | h <;> (rw [h]; exact h5_def))
        congestion_wf := h3_wf, rtt_bounded := h3_bd, rtt_config_kept := h3_rcfg, next_rtt_config_kept := h3_nrtt, send_ring := h3_bwf
        send_storage_length := h3_bcap, sacked_runs := h3_sk, sack_storage_length := h3_skcap
        iss_kept := h3_iss, una_after := h3_una, max_kept := h3_max, next_after := h3_nxt
        max_window_after := h_mw, recv_kept := h3_rcv, clock_kept := h3_now, ends_kept := h3_en
        agreed_kept := h3_ag, tx_base_sum_kept := h3_tbs, tx_max_len_kept := h3_tml, nagle_kept := h3_na
        idle_kept := h3_id, ts_recent_kept := h3_tsr, last_ack_sent_kept := h3_las, last_send_kept := h3_ls
        ack_delay_kept := h3_ad, opened_kept := h3_op, isn_kept := h3_isn, probes_unanswered_kept := h3_pu
        bound_kept := h3_bnd, reset_kept := h3_rst, keep_alive_ms_kept := h3_kam
        user_timeout_ms_kept := h3_utm, last_heard_kept := h3_lh, keep_alive_from_kept := h3_kaf
        soft_error_kept := h3_se, generation_kept := h3_gen, tos_kept := h3_tos, hop_limit_kept := h3_hl
        challenge_kept := h3_ch, recv_cold_kept := h3_rcold, algorithm_kept := h3_alg
        offer_timestamps_kept := h3_ots, settings_kept := h3_r1m, orphaned_kept := keptOwner, r2_ms_kept := h3_r2m
        r2_syn_ms_kept := h5_r2sm, probe_seen_kept := h5_ps, negative_advice_kept := h5_nao
        urgent_send_kept := h3_scu, path_mss_kept := h3_scpm, ts_bytes_at_kept := h3_sctba
        ts_bytes_kept := h3_sctb, ts_bytes_offset_kept := h3_scto, ecn_enabled_kept := h3_e1
        ece_owed_kept := h3_e2, has_rx_ack_window := h_rx1, last_rx_ack_window := h_rx2
        flight_stage := ⟨_, flightStage, fun _ => ⟨rfl, rfl⟩⟩
        receive_storage := recvStorage
        fin_transition := by
          dsimp only
          rw [← hfinAcked, hfinb]
          exact ⟨fun _ => ⟨rfl, h3_st, h3_ao, h3_rep, h3_fin, h3_kao⟩, fun h => by cases h⟩
      }
    | true =>
      have hfa' : match r.send.fin with | .Sent at' => r.send.una.val > at'.val | _ => false := by
        have h1 : (match r.send.fin with | .Sent at' => decide (r.send.una.val > at'.val) | _ => false) = true :=
          hfa_iff.trans hfinb
        cases hf : r.send.fin with
        | None => simp [hf] at h1
        | Queued => simp [hf] at h1
        | Sent at' => simpa [hf] using h1
      obtain ⟨hfw1, hcl, hla, hoth⟩ := hfa hfa'
      have unchangedState (notFinWait1 : c.state ≠ .FinWait1)
          (notClosing : c.state ≠ .Closing) (notLastAck : c.state ≠ .LastAck)
          (notClosed : c.state ≠ .Closed) : AckInRange iR iM eR eM lwB lwE c c' seg ack step := by
        obtain ⟨rfl, rfl⟩ := hoth (fun h => notFinWait1 (h6_st.symm.trans h))
          (fun h => notClosing (h6_st.symm.trans h)) (fun h => notLastAck (h6_st.symm.trans h))
        exact {
          cold_mask_sound := h6_cms, deferred_mask := (by
            rw [h6_st]
            cases state : c.state <;> first | exact h5_def | exact (notClosed state).elim)
          congestion_wf := h3_wf, rtt_bounded := h3_bd, rtt_config_kept := h3_rcfg, next_rtt_config_kept := h3_nrtt, send_ring := h3_bwf
          send_storage_length := h3_bcap, sacked_runs := h3_sk, sack_storage_length := h3_skcap
          iss_kept := h3_iss, una_after := h3_una, max_kept := h3_max, next_after := h3_nxt
          max_window_after := h_mw, recv_kept := h3_rcv, clock_kept := h3_now, ends_kept := h3_en
          agreed_kept := h3_ag, tx_base_sum_kept := h3_tbs, tx_max_len_kept := h3_tml, nagle_kept := h3_na
          idle_kept := h3_id, ts_recent_kept := h3_tsr, last_ack_sent_kept := h3_las
          last_send_kept := h3_ls, ack_delay_kept := h3_ad, opened_kept := h3_op, isn_kept := h3_isn
          probes_unanswered_kept := h3_pu, bound_kept := h3_bnd, reset_kept := h3_rst
          keep_alive_ms_kept := h3_kam, user_timeout_ms_kept := h3_utm, last_heard_kept := h3_lh
          keep_alive_from_kept := h3_kaf, soft_error_kept := h3_se, generation_kept := h3_gen
          tos_kept := h3_tos, hop_limit_kept := h3_hl, challenge_kept := h3_ch, recv_cold_kept := h3_rcold
          algorithm_kept := h3_alg, offer_timestamps_kept := h3_ots, settings_kept := h3_r1m, orphaned_kept := keptOwner
          r2_ms_kept := h3_r2m, r2_syn_ms_kept := h5_r2sm, probe_seen_kept := h5_ps
          negative_advice_kept := h5_nao, urgent_send_kept := h3_scu, path_mss_kept := h3_scpm
          ts_bytes_at_kept := h3_sctba, ts_bytes_kept := h3_sctb, ts_bytes_offset_kept := h3_scto
          ecn_enabled_kept := h3_e1, ece_owed_kept := h3_e2, has_rx_ack_window := h_rx1
          last_rx_ack_window := h_rx2
          flight_stage := ⟨_, flightStage, fun _ => ⟨rfl, rfl⟩⟩
          receive_storage := recvStorage
          fin_transition := by
            dsimp only
            rw [← hfinAcked, hfinb]
            exact ⟨(fun h => by cases h), fun _ => ⟨(fun h => (notFinWait1 h).elim),
            (fun h => (notClosing h).elim), (fun h => (notLastAck h).elim),
            fun _ _ _ => ⟨rfl, h3_st, h3_ao, h3_rep, h3_fin, h3_kao⟩⟩⟩
        }
      rcases hstate with hst | hst | hst | hst | hst | hst
      · exact unchangedState (by simp [hst]) (by simp [hst]) (by simp [hst]) (by simp [hst])
      · -- FinWait1 -> FinWait2
        obtain ⟨rfl, hoff_fw, hon_fw⟩ := hfw1 (h6_st.trans hst)
        let entered := TcpEffect.afterAckFinWait2 r
        let armed := TcpEffect.armedFinWait2 entered
        obtain ⟨tm, marker, armedEq⟩ := TcpEffect.armedFinWait2_row_shape entered
        have hc'_shape : ∃ (timers : conn.Timers) (ka ut : U64),
            c' = { entered with
              changed := true
              incarnation.timers := timers
              incarnation.keep_alive_at := ka
              incarnation.user_timeout_at := ut
              incarnation.tw_at_far := marker } := by
          cases hid : r.idle with
          | Off => exact ⟨tm, r.keep_alive_at, r.user_timeout_at, by rw [hoff_fw hid, armedEq]⟩
          | On =>
            obtain ⟨idl, w, heq, _, _⟩ := hon_fw hid
            exact ⟨{ tm with idle := idl, wake := w }, keepAliveVal armed, userTimeoutVal armed,
              by
                dsimp only [armed]
                rw [heq, armedEq]⟩
        obtain ⟨tm', ka', ut', hc'_eq⟩ := hc'_shape
        have hcms' : ColdMaskSound c' := by
          rw [hc'_eq]
          exact coldMaskSound_of_state_change h6_cms rfl rfl rfl rfl rfl rfl rfl
            (fun _ => by rw [h6_st, hst]) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        exact {
          cold_mask_sound := hcms', deferred_mask := (by rw [hc'_eq]; exact h5_def)
          congestion_wf := (by rw [hc'_eq]; exact h3_wf), rtt_bounded := (by rw [hc'_eq]; exact h3_bd)
          rtt_config_kept := (by rw [hc'_eq]; exact h3_rcfg), next_rtt_config_kept := (by rw [hc'_eq]; exact h3_nrtt), send_ring := (by rw [hc'_eq]; exact h3_bwf)
          send_storage_length := (by rw [hc'_eq]; exact h3_bcap)
          sacked_runs := (by rw [hc'_eq]; exact h3_sk)
          sack_storage_length := (by rw [hc'_eq]; exact h3_skcap)
          iss_kept := (by rw [hc'_eq]; exact h3_iss), una_after := (by rw [hc'_eq]; exact h3_una)
          max_kept := (by rw [hc'_eq]; exact h3_max), next_after := (by rw [hc'_eq]; exact h3_nxt)
          max_window_after := (by rw [hc'_eq]; exact h_mw), recv_kept := (by rw [hc'_eq]; exact h3_rcv)
          clock_kept := (by rw [hc'_eq]; exact h3_now), ends_kept := (by rw [hc'_eq]; exact h3_en)
          agreed_kept := (by rw [hc'_eq]; exact h3_ag), tx_base_sum_kept := (by rw [hc'_eq]; exact h3_tbs)
          tx_max_len_kept := (by rw [hc'_eq]; exact h3_tml), nagle_kept := (by rw [hc'_eq]; exact h3_na)
          idle_kept := (by rw [hc'_eq]; exact h3_id), ts_recent_kept := (by rw [hc'_eq]; exact h3_tsr)
          last_ack_sent_kept := (by rw [hc'_eq]; exact h3_las)
          last_send_kept := (by rw [hc'_eq]; exact h3_ls), ack_delay_kept := (by rw [hc'_eq]; exact h3_ad)
          opened_kept := (by rw [hc'_eq]; exact h3_op), isn_kept := (by rw [hc'_eq]; exact h3_isn)
          probes_unanswered_kept := (by rw [hc'_eq]; exact h3_pu)
          bound_kept := (by rw [hc'_eq]; exact h3_bnd), reset_kept := (by rw [hc'_eq]; exact h3_rst)
          keep_alive_ms_kept := (by rw [hc'_eq]; exact h3_kam)
          user_timeout_ms_kept := (by rw [hc'_eq]; exact h3_utm)
          last_heard_kept := (by rw [hc'_eq]; exact h3_lh)
          keep_alive_from_kept := (by rw [hc'_eq]; exact h3_kaf)
          soft_error_kept := (by rw [hc'_eq]; exact h3_se)
          generation_kept := (by rw [hc'_eq]; exact h3_gen), tos_kept := (by rw [hc'_eq]; exact h3_tos)
          hop_limit_kept := (by rw [hc'_eq]; exact h3_hl), challenge_kept := (by rw [hc'_eq]; exact h3_ch)
          recv_cold_kept := (by rw [hc'_eq]; exact h3_rcold)
          algorithm_kept := (by rw [hc'_eq]; exact h3_alg)
          offer_timestamps_kept := (by rw [hc'_eq]; exact h3_ots)
          settings_kept := (by rw [hc'_eq]; exact h3_r1m), orphaned_kept := keptOwner, r2_ms_kept := (by rw [hc'_eq]; exact h3_r2m)
          r2_syn_ms_kept := (by rw [hc'_eq]; exact h5_r2sm)
          probe_seen_kept := (by rw [hc'_eq]; exact h5_ps)
          negative_advice_kept := (by rw [hc'_eq]; exact h5_nao)
          urgent_send_kept := (by rw [hc'_eq]; exact h3_scu)
          path_mss_kept := (by rw [hc'_eq]; exact h3_scpm)
          ts_bytes_at_kept := (by rw [hc'_eq]; exact h3_sctba)
          ts_bytes_kept := (by rw [hc'_eq]; exact h3_sctb)
          ts_bytes_offset_kept := (by rw [hc'_eq]; exact h3_scto)
          ecn_enabled_kept := (by rw [hc'_eq]; exact h3_e1), ece_owed_kept := (by rw [hc'_eq]; exact h3_e2)
          has_rx_ack_window := (by rw [hc'_eq]; exact h_rx1)
          last_rx_ack_window := (by rw [hc'_eq]; exact h_rx2)
          flight_stage := ⟨r, flightStage, fun _ => by rw [hc'_eq]; exact ⟨rfl, rfl⟩⟩
          receive_storage := by rw [hc'_eq]; exact recvStorage
          fin_transition := by
            dsimp only
            rw [← hfinAcked, hfinb]
            exact ⟨(fun h => by cases h), fun _ =>
            ⟨fun _ => ⟨rfl, by rw [hc'_eq], by rw [hc'_eq],
                by rw [hc'_eq]; exact h3_ao, by rw [hc'_eq]; exact h3_rep,
                by rw [hc'_eq]; exact h3_fin, by rw [hc'_eq]; exact h3_kao⟩,
             (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
             fun h _ _ => absurd hst h⟩⟩
        }
      · exact unchangedState (by simp [hst]) (by simp [hst]) (by simp [hst]) (by simp [hst])
      · exact unchangedState (by simp [hst]) (by simp [hst]) (by simp [hst]) (by simp [hst])
      · -- Closing -> TimeWait
        obtain ⟨rfl, tm', hc'_eq, hrt, ha, hp, hi, htwv, hwk⟩ := hcl (h6_st.trans hst)
        have hcms' : ColdMaskSound c' := by
          rw [hc'_eq]
          exact coldMaskSound_of_state_change h6_cms rfl rfl rfl rfl rfl rfl rfl
            (fun _ => by rw [h6_st, hst]) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        exact {
          cold_mask_sound := hcms', deferred_mask := (by rw [hc'_eq]; exact h5_def)
          congestion_wf := (by rw [hc'_eq]; exact h3_wf), rtt_bounded := (by rw [hc'_eq]; exact h3_bd)
          rtt_config_kept := (by rw [hc'_eq]; exact h3_rcfg), next_rtt_config_kept := (by rw [hc'_eq]; exact h3_nrtt), send_ring := (by rw [hc'_eq]; exact h3_bwf)
          send_storage_length := (by rw [hc'_eq]; exact h3_bcap)
          sacked_runs := (by rw [hc'_eq]; exact h3_sk)
          sack_storage_length := (by rw [hc'_eq]; exact h3_skcap)
          iss_kept := (by rw [hc'_eq]; exact h3_iss), una_after := (by rw [hc'_eq]; exact h3_una)
          max_kept := (by rw [hc'_eq]; exact h3_max), next_after := (by rw [hc'_eq]; exact h3_nxt)
          max_window_after := (by rw [hc'_eq]; exact h_mw), recv_kept := (by rw [hc'_eq]; exact h3_rcv)
          clock_kept := (by rw [hc'_eq]; exact h3_now), ends_kept := (by rw [hc'_eq]; exact h3_en)
          agreed_kept := (by rw [hc'_eq]; exact h3_ag), tx_base_sum_kept := (by rw [hc'_eq]; exact h3_tbs)
          tx_max_len_kept := (by rw [hc'_eq]; exact h3_tml), nagle_kept := (by rw [hc'_eq]; exact h3_na)
          idle_kept := (by rw [hc'_eq]; exact h3_id), ts_recent_kept := (by rw [hc'_eq]; exact h3_tsr)
          last_ack_sent_kept := (by rw [hc'_eq]; exact h3_las)
          last_send_kept := (by rw [hc'_eq]; exact h3_ls), ack_delay_kept := (by rw [hc'_eq]; exact h3_ad)
          opened_kept := (by rw [hc'_eq]; exact h3_op), isn_kept := (by rw [hc'_eq]; exact h3_isn)
          probes_unanswered_kept := (by rw [hc'_eq]; exact h3_pu)
          bound_kept := (by rw [hc'_eq]; exact h3_bnd), reset_kept := (by rw [hc'_eq]; exact h3_rst)
          keep_alive_ms_kept := (by rw [hc'_eq]; exact h3_kam)
          user_timeout_ms_kept := (by rw [hc'_eq]; exact h3_utm)
          last_heard_kept := (by rw [hc'_eq]; exact h3_lh)
          keep_alive_from_kept := (by rw [hc'_eq]; exact h3_kaf)
          soft_error_kept := (by rw [hc'_eq]; exact h3_se)
          generation_kept := (by rw [hc'_eq]; exact h3_gen), tos_kept := (by rw [hc'_eq]; exact h3_tos)
          hop_limit_kept := (by rw [hc'_eq]; exact h3_hl), challenge_kept := (by rw [hc'_eq]; exact h3_ch)
          recv_cold_kept := (by rw [hc'_eq]; exact h3_rcold)
          algorithm_kept := (by rw [hc'_eq]; exact h3_alg)
          offer_timestamps_kept := (by rw [hc'_eq]; exact h3_ots)
          settings_kept := (by rw [hc'_eq]; exact h3_r1m), orphaned_kept := keptOwner, r2_ms_kept := (by rw [hc'_eq]; exact h3_r2m)
          r2_syn_ms_kept := (by rw [hc'_eq]; exact h5_r2sm)
          probe_seen_kept := (by rw [hc'_eq]; exact h5_ps)
          negative_advice_kept := (by rw [hc'_eq]; exact h5_nao)
          urgent_send_kept := (by rw [hc'_eq]; exact h3_scu)
          path_mss_kept := (by rw [hc'_eq]; exact h3_scpm)
          ts_bytes_at_kept := (by rw [hc'_eq]; exact h3_sctba)
          ts_bytes_kept := (by rw [hc'_eq]; exact h3_sctb)
          ts_bytes_offset_kept := (by rw [hc'_eq]; exact h3_scto)
          ecn_enabled_kept := (by rw [hc'_eq]; exact h3_e1), ece_owed_kept := (by rw [hc'_eq]; exact h3_e2)
          has_rx_ack_window := (by rw [hc'_eq]; exact h_rx1)
          last_rx_ack_window := (by rw [hc'_eq]; exact h_rx2)
          flight_stage := ⟨r, flightStage, fun _ => by rw [hc'_eq]; exact ⟨rfl, rfl⟩⟩
          receive_storage := by rw [hc'_eq]; exact recvStorage
          fin_transition := by
            dsimp only
            rw [← hfinAcked, hfinb]
            exact ⟨(fun h => by cases h), fun _ =>
            ⟨(fun h => by rw [hst] at h; cases h),
             fun _ => ⟨rfl, by rw [hc'_eq], by rw [hc'_eq],
               by rw [hc'_eq]; exact h3_ao, by rw [hc'_eq]; exact h3_rep,
               by rw [hc'_eq]; exact h3_fin, by rw [hc'_eq]; exact h3_kao,
               by rw [hc'_eq]; exact hrt, by rw [hc'_eq]; exact ha,
               by rw [hc'_eq]; exact hp, by rw [hc'_eq]; exact hi,
               by rw [hc'_eq]; simpa [show r.now = c.now from h3_now] using htwv,
               by rw [hc'_eq]; exact hwk, by rw [hc'_eq], by rw [hc'_eq],
               by rw [hc'_eq]; simp [show r.now = c.now from h3_now]⟩,
             (fun h => by rw [hst] at h; cases h),
             fun _ h _ => absurd hst h⟩⟩
        }
      · -- LastAck -> Closed
        obtain ⟨rfl, hc'_eq⟩ := hla (h6_st.trans hst)
        have htxrx := mask_tx_rx_of_clear_close_bits r.cold_mask
        have hcms' : ColdMaskSound c' := by
          rw [hc'_eq]
          have htx_c : ColdMaskSound { r with incarnation.state := .Closed, incarnation.cold_mask := r.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW) } :=
            coldMaskSound_of_state_change h6_cms rfl rfl rfl rfl rfl rfl rfl
              (fun h => by cases h) rfl rfl rfl rfl rfl rfl rfl htxrx.1 htxrx.2 rfl
          constructor
          · intro htx; exact htx_c.1 htx
          · intro hrx
            rw [htxrx.2]; apply h6_cms.2
            unfold coldRx at hrx ⊢
            have hftw_f : reopenStateNoneVal.from_tw = false := rfl
            rw [hftw_f] at hrx
            cases hftw : r.reopen.from_tw
            · simpa only [hftw, Bool.or_false, Bool.false_or] using hrx
            · simp only [hftw, Bool.or_true, Bool.true_or]
        have hdef0 : (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
          rw [hc'_eq]
          have h1 : (r.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val =
              r.cold_mask.val &&& (~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val :=
            BitVec.toNat_and r.cold_mask.bv (~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).bv
          have h2 : (~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_DEFERRED.val = 0 := by
            rewrite [conn.COLD_DEFERRED_eq, conn.COLD_IW_eq]; decide
          rw [h1, Nat.and_assoc, h2, Nat.and_zero]
        exact {
          cold_mask_sound := hcms', deferred_mask := (by rw [hdef0, hc'_eq])
          congestion_wf := (by rw [hc'_eq]; exact h3_wf), rtt_bounded := (by rw [hc'_eq]; exact h3_bd)
          rtt_config_kept := (by rw [hc'_eq]; exact h3_rcfg), next_rtt_config_kept := (by rw [hc'_eq]; exact h3_nrtt), send_ring := (by rw [hc'_eq]; exact h3_bwf)
          send_storage_length := (by rw [hc'_eq]; exact h3_bcap)
          sacked_runs := (by rw [hc'_eq]; exact h3_sk)
          sack_storage_length := (by rw [hc'_eq]; exact h3_skcap)
          iss_kept := (by rw [hc'_eq]; exact h3_iss), una_after := (by rw [hc'_eq]; exact h3_una)
          max_kept := (by rw [hc'_eq]; exact h3_max), next_after := (by rw [hc'_eq]; exact h3_nxt)
          max_window_after := (by rw [hc'_eq]; exact h_mw), recv_kept := (by rw [hc'_eq]; exact h3_rcv)
          clock_kept := (by rw [hc'_eq]; exact h3_now), ends_kept := (by rw [hc'_eq]; exact h3_en)
          agreed_kept := (by rw [hc'_eq]; exact h3_ag), tx_base_sum_kept := (by rw [hc'_eq]; exact h3_tbs)
          tx_max_len_kept := (by rw [hc'_eq]; exact h3_tml), nagle_kept := (by rw [hc'_eq]; exact h3_na)
          idle_kept := (by rw [hc'_eq]; exact h3_id), ts_recent_kept := (by rw [hc'_eq]; exact h3_tsr)
          last_ack_sent_kept := (by rw [hc'_eq]; exact h3_las)
          last_send_kept := (by rw [hc'_eq]; exact h3_ls), ack_delay_kept := (by rw [hc'_eq]; exact h3_ad)
          opened_kept := (by rw [hc'_eq]; exact h3_op), isn_kept := (by rw [hc'_eq]; exact h3_isn)
          probes_unanswered_kept := (by rw [hc'_eq]; exact h3_pu)
          bound_kept := (by rw [hc'_eq]; exact h3_bnd), reset_kept := (by rw [hc'_eq]; exact h3_rst)
          keep_alive_ms_kept := (by rw [hc'_eq]; exact h3_kam)
          user_timeout_ms_kept := (by rw [hc'_eq]; exact h3_utm)
          last_heard_kept := (by rw [hc'_eq]; exact h3_lh)
          keep_alive_from_kept := (by rw [hc'_eq]; exact h3_kaf)
          soft_error_kept := (by rw [hc'_eq]; exact h3_se)
          generation_kept := (by rw [hc'_eq]; exact h3_gen), tos_kept := (by rw [hc'_eq]; exact h3_tos)
          hop_limit_kept := (by rw [hc'_eq]; exact h3_hl), challenge_kept := (by rw [hc'_eq]; exact h3_ch)
          recv_cold_kept := (by rw [hc'_eq]; exact h3_rcold)
          algorithm_kept := (by rw [hc'_eq]; exact h3_alg)
          offer_timestamps_kept := (by rw [hc'_eq]; exact h3_ots)
          settings_kept := (by rw [hc'_eq]; exact h3_r1m), orphaned_kept := keptOwner, r2_ms_kept := (by rw [hc'_eq]; exact h3_r2m)
          r2_syn_ms_kept := (by rw [hc'_eq]; exact h5_r2sm)
          probe_seen_kept := (by rw [hc'_eq]; exact h5_ps)
          negative_advice_kept := (by rw [hc'_eq]; exact h5_nao)
          urgent_send_kept := (by rw [hc'_eq]; exact h3_scu)
          path_mss_kept := (by rw [hc'_eq]; exact h3_scpm)
          ts_bytes_at_kept := (by rw [hc'_eq]; exact h3_sctba)
          ts_bytes_kept := (by rw [hc'_eq]; exact h3_sctb)
          ts_bytes_offset_kept := (by rw [hc'_eq]; exact h3_scto)
          ecn_enabled_kept := (by rw [hc'_eq]; exact h3_e1), ece_owed_kept := (by rw [hc'_eq]; exact h3_e2)
          has_rx_ack_window := (by rw [hc'_eq]; exact h_rx1)
          last_rx_ack_window := (by rw [hc'_eq]; exact h_rx2)
          flight_stage := ⟨r, flightStage, fun live => (live (by rw [hc'_eq])).elim⟩
          receive_storage := by rw [hc'_eq]; exact recvStorage
          fin_transition := by
            dsimp only
            rw [← hfinAcked, hfinb]
            exact ⟨(fun h => by cases h), fun _ =>
            ⟨(fun h => by rw [hst] at h; cases h),
             (fun h => by rw [hst] at h; cases h),
             fun _ => ⟨rfl, by rw [hc'_eq], by rw [hc'_eq],
               by rw [hc'_eq]; simp [show r.reset = c.reset from h3_rst],
               by rw [hc'_eq], by rw [hc'_eq], by rw [hc'_eq], by rw [hc'_eq],
               by rw [hc'_eq], by rw [hc'_eq], by rw [hc'_eq],
               by rw [hc'_eq]; simp [show r.reports = c.reports from h3_rep],
               by rw [hc'_eq]; exact recvStorage.1,
               by rw [hc'_eq]; exact recvStorage.2, by rw [hc'_eq]⟩,
             fun _ _ h => absurd hst h⟩⟩
        }

end SyncAck
end TcpLayerTopCloseArriveAckSyncSpec
