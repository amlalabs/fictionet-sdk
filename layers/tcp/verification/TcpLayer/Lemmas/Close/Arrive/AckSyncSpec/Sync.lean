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

/-! # TcpLayerTopCloseArriveAckSyncSpec: accept_ack_sync_detail_spec and the take and total specs of arrive_ack_with on it (one module: the total specs restate its match) -/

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
      (ColdMaskSound c' ∧
        (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
          (match c'.state with | .Closed => 0 | _ => (c.cold_mask.val &&& conn.COLD_DEFERRED.val)) ∧
        CongestionWf c'.congestion c'.cc.cubic ∧
        (RttProofs.tcp c'.rtt).Bounded ∧ c'.rtt_config = c.rtt_config ∧
        RingWf lwB c'.send_buffer ∧
        (lwB.view c'.send_buffer.storage).length = (lwB.view c.send_buffer.storage).length ∧
        TcpLayerSackInv.RunsInv lwE c'.sacked (c'.send.una.val + 1) c'.send.max.val ∧
        (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
        c'.send.iss = c.send.iss ∧
        c'.send.una = (if c.send.una.val < ack.val then ack else c.send.una) ∧
        c'.send.max = c.send.max ∧
        c'.send.next = (if c.send.una.val < ack.val then
          (if c.send.next < ack then ack else c.send.next) else c.send.next) ∧
        c'.send.max_window.val = max c.send.max_window.val (seg.window.val * 2 ^ c.agreed.send_shift.val) ∧
        c'.recv = c.recv ∧
        c'.now = c.now ∧ c'.ends = c.ends ∧ c'.agreed = c.agreed ∧
        c'.tx_base_sum = c.tx_base_sum ∧ c'.tx_max_len = c.tx_max_len ∧
        c'.nagle = c.nagle ∧ c'.idle = c.idle ∧ c'.ts_recent = c.ts_recent ∧
        c'.last_ack_sent = c.last_ack_sent ∧ c'.last_send = c.last_send ∧
        c'.ack_delay_ms = c.ack_delay_ms ∧ c'.opened = c.opened ∧ c'.isn = c.isn ∧
        c'.probes_unanswered = c.probes_unanswered ∧ c'.bound = c.bound ∧ c'.reset = c.reset ∧
        c'.keep_alive_ms = c.keep_alive_ms ∧ c'.user_timeout_ms = c.user_timeout_ms ∧
        c'.last_heard = c.last_heard ∧ c'.keep_alive_from = c.keep_alive_from ∧
        c'.soft_error = c.soft_error ∧ c'.generation = c.generation ∧
        c'.tos = c.tos ∧ c'.hop_limit = c.hop_limit ∧ c'.challenge = c.challenge ∧
        c'.recv_cold = c.recv_cold ∧ c'.settings.algorithm = c.settings.algorithm ∧
        c'.offer_timestamps = c.offer_timestamps ∧
        c'.settings = c.settings ∧ c'.settings.r2_ms = c.settings.r2_ms ∧
        c'.retrans.r2_syn_ms = c.retrans.r2_syn_ms ∧
        c'.retrans.probe_seen = c.retrans.probe_seen ∧
        c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed ∧
        c'.send_cold.urgent = c.send_cold.urgent ∧ c'.send_cold.path_mss = c.send_cold.path_mss ∧
        c'.send_cold.ts_bytes_at = c.send_cold.ts_bytes_at ∧
        c'.send_cold.ts_bytes = c.send_cold.ts_bytes ∧
        c'.send_cold.ts_offset = c.send_cold.ts_offset ∧
        c'.ecn.enabled = c.ecn.enabled ∧ c'.ecn.ece_owed = c.ecn.ece_owed ∧
        c'.has_rx_ack_window = true ∧ c'.last_rx_ack_window = seg.window ∧
        (let finAcked : Bool := match c.send.fin with
           | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
           | _ => false
         (finAcked = false →
           step = .Go ∧ c'.state = c.state ∧ c'.owes = c.owes ∧ c'.ack_owed = c.ack_owed ∧
           c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧ c'.keep_alive_owed = c.keep_alive_owed) ∧
         (finAcked = true →
           (c.state = .FinWait1 →
             step = .Go ∧ c'.state = .FinWait2 ∧ c'.changed = true ∧ c'.owes = c.owes ∧
             c'.ack_owed = c.ack_owed ∧ c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧
             c'.keep_alive_owed = c.keep_alive_owed) ∧
           (c.state = .Closing →
             step = .Go ∧ c'.state = .TimeWait ∧ c'.changed = true ∧ c'.owes = c.owes ∧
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
             step = .Go ∧ c'.state = c.state ∧ c'.owes = c.owes ∧ c'.ack_owed = c.ack_owed ∧
             c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧ c'.keep_alive_owed = c.keep_alive_owed)))) ∧
      (c.send.una.val < ack.val → ack.val < c.send.max.val →
        c'.state ≠ .Closed → c'.state ≠ .TimeWait →
        AckRtoArmed c c') ∧
      (c'.timers.persist = c.timers.persist ∨ c'.timers.persist = seq.FAR) ∧
      -- The delayed-ACK timer: kept, except where CLOSING and LAST-ACK clear it above.
      (c.state ≠ .Closing → c.state ≠ .LastAck → c'.timers.ack = c.timers.ack) ∧
      -- The TIME-WAIT timer and its far flag kept, and the wake time exact or the timers as
      -- they were, except where CLOSING and LAST-ACK set them above.
      (c.state ≠ .Closing → c.state ≠ .LastAck →
        c'.timers.time_wait = c.timers.time_wait ∧ c'.incarnation.tw_at_far = c.incarnation.tw_at_far ∧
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
              c'.send.window.val = seg.window.val * 2 ^ c.agreed.send_shift.val ∧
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
           c'.timers.retransmit = core.num.U64.saturating_add c.now (connRtoU64 c)) ∧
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
        (core.num.U64.saturating_add c'.now (connRtoU64 c')).val ≤ c'.timers.retransmit.val) ∧
      (c.state = .Established → c.send.una.val < ack.val →
        AckAdvancingTimers c c' ack ((match c.agreed.ecn with | .Off => false | .On => true) &&
          ((seg.flags &&& arrive.ECE) != 0#u8))) ∧
      (c.state = .Established → c'.timers.persist = c.timers.persist) ∧
      AckProbeAnswer c c' ∧
      (c.send.una.val < ack.val → AckKarnKept c c' ack) ∧
      (c'.state ≠ .Closed → c'.state ≠ .TimeWait →
        AckHoldSource c c') ∧
      c'.congestion.repair = c.congestion.repair ∧ c'.congestion.mss = c.congestion.mss := by
    obtain ⟨step, c', r, ⟨hrun_all, h3_st, -, h3_ow, h3_ao, h3_rep, h3_fin, h3_kao, baseAck,
        basePersist, ⟨baseTw, h3_twf, baseWake⟩, stageSame, stageDuplicate, stageObservation,
        stageHeld, stageTimers, -⟩,
      haa, -, -, h6_cms, h5_def, h3_wf, h3_bd, h3_rcfg,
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
        hsacked hiss_lo hiss_hi huna_ge _huna_le_max hmax_lim huna_lim hrx_lim hsh hwf hvalid hbound
        hflight_usize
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
            exact Or.inl (by rw [same]; exact basePersist)
          | On =>
            obtain ⟨timer, wake, same, _, _⟩ := idleOn idle
            exact Or.inl (by rw [same]; exact basePersist)
        · by_cases isClosing : r.state = .Closing
          · obtain ⟨_, timers, same, _, _, cleared, _⟩ := closing isClosing
            exact Or.inr (by rw [same]; exact cleared)
          · by_cases isLast : r.state = .LastAck
            · obtain ⟨_, same⟩ := last isLast
              exact Or.inr (by rw [same]; simp [conn.Timers.NONE])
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
          | Off => rw [idleOff idle]; exact baseAck
          | On =>
            obtain ⟨_, _, same, _, _⟩ := idleOn idle
            rw [same]; exact baseAck
        · obtain ⟨_, same⟩ := other isWait (fun state => hnc (h6_st.symm.trans state)) (fun state => hnl (h6_st.symm.trans state))
          rw [same]; exact baseAck
      · obtain ⟨_, same⟩ := hna fin
        rw [same]; exact baseAck
    have twKept : c.state ≠ .Closing → c.state ≠ .LastAck →
        c'.timers.time_wait = c.timers.time_wait ∧ c'.incarnation.tw_at_far = c.incarnation.tw_at_far ∧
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
          | Off => rw [idleOff idle]; exact ⟨baseTw, h3_twf, baseWake⟩
          | On =>
            obtain ⟨_, _, same, _, hw⟩ := idleOn idle
            rw [same]; exact ⟨baseTw, h3_twf, Or.inl hw⟩
        · obtain ⟨_, same⟩ := other isWait (fun state => hnc (h6_st.symm.trans state)) (fun state => hnl (h6_st.symm.trans state))
          rw [same]; exact ⟨baseTw, h3_twf, baseWake⟩
      · obtain ⟨_, same⟩ := hna fin
        rw [same]; exact ⟨baseTw, h3_twf, baseWake⟩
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
    have karnSame : c'.karn = r.karn := by
      by_cases fin : (match r.send.fin with
          | .Sent at' => r.send.una.val > at'.val | _ => false)
      · obtain ⟨wait, closing, last, other⟩ := hfa fin
        by_cases isWait : r.state = .FinWait1
        · obtain ⟨_, idleOff, idleOn⟩ := wait isWait
          cases idle : r.idle with
          | Off =>
            have e := congrArg (fun y : conn.Conn B E => y.karn) (idleOff idle)
            exact e
          | On =>
            obtain ⟨_, _, same, _, _⟩ := idleOn idle
            have e := congrArg (fun y : conn.Conn B E => y.karn) same
            exact e
        · by_cases isClosing : r.state = .Closing
          · obtain ⟨_, _, same, _⟩ := closing isClosing
            rw [same]
          · by_cases isLast : r.state = .LastAck
            · obtain ⟨_, same⟩ := last isLast
              rw [same]
            · obtain ⟨_, same⟩ := other isWait isClosing isLast
              rw [same]
      · obtain ⟨_, same⟩ := hna fin
        rw [same]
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
          | Off => rw [idleOff idle]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          | On =>
            obtain ⟨_, _, same, _, _⟩ := idleOn idle
            rw [same]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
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
          | Off => rw [idleOff idle]; exact ⟨rfl, rfl, rfl⟩
          | On =>
            obtain ⟨_, _, same, _, _⟩ := idleOn idle
            rw [same]; exact ⟨rfl, rfl, rfl⟩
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
    set finAcked := match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false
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
      refine ⟨h6_cms, by rw [h6_st]; rcases hstate with h | h | h | h | h | h <;> (rw [h]; exact h5_def), h3_wf, h3_bd, h3_rcfg,
        h3_bwf, h3_bcap, h3_sk, h3_skcap, h3_iss, h3_una, h3_max, h3_nxt,
        h_mw,
        h3_rcv, h3_now, h3_en, h3_ag, h3_tbs, h3_tml, h3_na, h3_id, h3_tsr,
        h3_las, h3_ls, h3_ad, h3_op, h3_isn, h3_pu, h3_bnd, h3_rst, h3_kam, h3_utm,
        h3_lh, h3_kaf, h3_se, h3_gen, h3_tos, h3_hl, h3_ch, h3_rcold, h3_alg, h3_ots,
        h3_r1m, h3_r2m, h5_r2sm, h5_ps, h5_nao, h3_scu, h3_scpm, h3_sctba, h3_sctb, h3_scto,
        h3_e1, h3_e2, h_rx1, h_rx2,
        ⟨fun _ => ⟨rfl, h3_st, h3_ow, h3_ao, h3_rep, h3_fin, h3_kao⟩, fun h => by cases h⟩⟩
    | true =>
      have hfa' : match r.send.fin with | .Sent at' => r.send.una.val > at'.val | _ => false := by
        have h1 : (match r.send.fin with | .Sent at' => decide (r.send.una.val > at'.val) | _ => false) = true :=
          hfa_iff.trans hfinb
        cases hf : r.send.fin with
        | None => simp [hf] at h1
        | Queued => simp [hf] at h1
        | Sent at' => simpa [hf] using h1
      obtain ⟨hfw1, hcl, hla, hoth⟩ := hfa hfa'
      rcases hstate with hst | hst | hst | hst | hst | hst
      · -- Established
        obtain ⟨rfl, rfl⟩ := hoth (fun h => by cases (h6_st.trans hst).symm.trans h)
          (fun h => by cases (h6_st.trans hst).symm.trans h)
          (fun h => by cases (h6_st.trans hst).symm.trans h)
        refine ⟨h6_cms, by rw [h6_st, hst]; exact h5_def, h3_wf, h3_bd, h3_rcfg,
          h3_bwf, h3_bcap, h3_sk, h3_skcap, h3_iss, h3_una, h3_max, h3_nxt,
          h_mw,
          h3_rcv, h3_now, h3_en, h3_ag, h3_tbs, h3_tml, h3_na, h3_id, h3_tsr,
          h3_las, h3_ls, h3_ad, h3_op, h3_isn, h3_pu, h3_bnd, h3_rst, h3_kam, h3_utm,
          h3_lh, h3_kaf, h3_se, h3_gen, h3_tos, h3_hl, h3_ch, h3_rcold, h3_alg, h3_ots,
          h3_r1m, h3_r2m, h5_r2sm, h5_ps, h5_nao, h3_scu, h3_scpm, h3_sctba, h3_sctb, h3_scto,
          h3_e1, h3_e2, h_rx1, h_rx2,
          ⟨(fun h => by cases h), fun _ => ⟨(fun h => by rw [hst] at h; cases h),
            (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
            fun _ _ _ => ⟨rfl, h3_st, h3_ow, h3_ao, h3_rep, h3_fin, h3_kao⟩⟩⟩⟩
      · -- FinWait1 -> FinWait2
        obtain ⟨rfl, hoff_fw, hon_fw⟩ := hfw1 (h6_st.trans hst)
        have hc'_shape : ∃ tm ka ut, c' = { r with
            incarnation.state := .FinWait2, changed := true,
            incarnation.timers := tm, incarnation.keep_alive_at := ka, incarnation.user_timeout_at := ut } := by
          cases hid : r.idle with
          | Off => exact ⟨r.timers, r.keep_alive_at, r.user_timeout_at, by rw [hoff_fw hid]⟩
          | On =>
            obtain ⟨idl, w, heq, _, _⟩ := hon_fw hid
            exact ⟨{ r.timers with idle := idl, wake := w },
              keepAliveVal { r with incarnation.state := .FinWait2 },
              userTimeoutVal { r with incarnation.state := .FinWait2 },
              by rw [heq]⟩
        obtain ⟨tm', ka', ut', hc'_eq⟩ := hc'_shape
        have hcms' : ColdMaskSound c' := by
          rw [hc'_eq]
          exact coldMaskSound_of_state_change h6_cms rfl rfl rfl rfl rfl rfl rfl
            (fun _ => by rw [h6_st, hst]) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        refine ⟨hcms', by rw [hc'_eq]; exact h5_def,
          by rw [hc'_eq]; exact h3_wf, by rw [hc'_eq]; exact h3_bd, by rw [hc'_eq]; exact h3_rcfg,
          by rw [hc'_eq]; exact h3_bwf, by rw [hc'_eq]; exact h3_bcap,
          by rw [hc'_eq]; exact h3_sk, by rw [hc'_eq]; exact h3_skcap,
          by rw [hc'_eq]; exact h3_iss, by rw [hc'_eq]; exact h3_una,
          by rw [hc'_eq]; exact h3_max, by rw [hc'_eq]; exact h3_nxt,
          by rw [hc'_eq]; exact h_mw,
          by rw [hc'_eq]; exact h3_rcv, by rw [hc'_eq]; exact h3_now, by rw [hc'_eq]; exact h3_en,
          by rw [hc'_eq]; exact h3_ag, by rw [hc'_eq]; exact h3_tbs, by rw [hc'_eq]; exact h3_tml,
          by rw [hc'_eq]; exact h3_na, by rw [hc'_eq]; exact h3_id, by rw [hc'_eq]; exact h3_tsr,
          by rw [hc'_eq]; exact h3_las, by rw [hc'_eq]; exact h3_ls, by rw [hc'_eq]; exact h3_ad,
          by rw [hc'_eq]; exact h3_op, by rw [hc'_eq]; exact h3_isn, by rw [hc'_eq]; exact h3_pu,
          by rw [hc'_eq]; exact h3_bnd, by rw [hc'_eq]; exact h3_rst, by rw [hc'_eq]; exact h3_kam,
          by rw [hc'_eq]; exact h3_utm, by rw [hc'_eq]; exact h3_lh, by rw [hc'_eq]; exact h3_kaf,
          by rw [hc'_eq]; exact h3_se, by rw [hc'_eq]; exact h3_gen, by rw [hc'_eq]; exact h3_tos,
          by rw [hc'_eq]; exact h3_hl, by rw [hc'_eq]; exact h3_ch, by rw [hc'_eq]; exact h3_rcold,
          by rw [hc'_eq]; exact h3_alg, by rw [hc'_eq]; exact h3_ots,
          by rw [hc'_eq]; exact h3_r1m, by rw [hc'_eq]; exact h3_r2m, by rw [hc'_eq]; exact h5_r2sm,
          by rw [hc'_eq]; exact h5_ps, by rw [hc'_eq]; exact h5_nao,
          by rw [hc'_eq]; exact h3_scu, by rw [hc'_eq]; exact h3_scpm,
          by rw [hc'_eq]; exact h3_sctba, by rw [hc'_eq]; exact h3_sctb, by rw [hc'_eq]; exact h3_scto,
          by rw [hc'_eq]; exact h3_e1, by rw [hc'_eq]; exact h3_e2,
          by rw [hc'_eq]; exact h_rx1, by rw [hc'_eq]; exact h_rx2,
          ⟨(fun h => by cases h), fun _ =>
            ⟨fun _ => ⟨rfl, by rw [hc'_eq], by rw [hc'_eq], by rw [hc'_eq]; exact h3_ow,
                by rw [hc'_eq]; exact h3_ao, by rw [hc'_eq]; exact h3_rep,
                by rw [hc'_eq]; exact h3_fin, by rw [hc'_eq]; exact h3_kao⟩,
             (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
             fun h _ _ => absurd hst h⟩⟩⟩
      · -- FinWait2
        obtain ⟨rfl, rfl⟩ := hoth (fun h => by cases (h6_st.trans hst).symm.trans h)
          (fun h => by cases (h6_st.trans hst).symm.trans h)
          (fun h => by cases (h6_st.trans hst).symm.trans h)
        refine ⟨h6_cms, by rw [h6_st, hst]; exact h5_def, h3_wf, h3_bd, h3_rcfg,
          h3_bwf, h3_bcap, h3_sk, h3_skcap, h3_iss, h3_una, h3_max, h3_nxt,
          h_mw,
          h3_rcv, h3_now, h3_en, h3_ag, h3_tbs, h3_tml, h3_na, h3_id, h3_tsr,
          h3_las, h3_ls, h3_ad, h3_op, h3_isn, h3_pu, h3_bnd, h3_rst, h3_kam, h3_utm,
          h3_lh, h3_kaf, h3_se, h3_gen, h3_tos, h3_hl, h3_ch, h3_rcold, h3_alg, h3_ots,
          h3_r1m, h3_r2m, h5_r2sm, h5_ps, h5_nao, h3_scu, h3_scpm, h3_sctba, h3_sctb, h3_scto,
          h3_e1, h3_e2, h_rx1, h_rx2,
          ⟨(fun h => by cases h), fun _ => ⟨(fun h => by rw [hst] at h; cases h),
            (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
            fun _ _ _ => ⟨rfl, h3_st, h3_ow, h3_ao, h3_rep, h3_fin, h3_kao⟩⟩⟩⟩
      · -- CloseWait
        obtain ⟨rfl, rfl⟩ := hoth (fun h => by cases (h6_st.trans hst).symm.trans h)
          (fun h => by cases (h6_st.trans hst).symm.trans h)
          (fun h => by cases (h6_st.trans hst).symm.trans h)
        refine ⟨h6_cms, by rw [h6_st, hst]; exact h5_def, h3_wf, h3_bd, h3_rcfg,
          h3_bwf, h3_bcap, h3_sk, h3_skcap, h3_iss, h3_una, h3_max, h3_nxt,
          h_mw,
          h3_rcv, h3_now, h3_en, h3_ag, h3_tbs, h3_tml, h3_na, h3_id, h3_tsr,
          h3_las, h3_ls, h3_ad, h3_op, h3_isn, h3_pu, h3_bnd, h3_rst, h3_kam, h3_utm,
          h3_lh, h3_kaf, h3_se, h3_gen, h3_tos, h3_hl, h3_ch, h3_rcold, h3_alg, h3_ots,
          h3_r1m, h3_r2m, h5_r2sm, h5_ps, h5_nao, h3_scu, h3_scpm, h3_sctba, h3_sctb, h3_scto,
          h3_e1, h3_e2, h_rx1, h_rx2,
          ⟨(fun h => by cases h), fun _ => ⟨(fun h => by rw [hst] at h; cases h),
            (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
            fun _ _ _ => ⟨rfl, h3_st, h3_ow, h3_ao, h3_rep, h3_fin, h3_kao⟩⟩⟩⟩
      · -- Closing -> TimeWait
        obtain ⟨rfl, tm', hc'_eq, hrt, ha, hp, hi, htwv, hwk⟩ := hcl (h6_st.trans hst)
        have hcms' : ColdMaskSound c' := by
          rw [hc'_eq]
          exact coldMaskSound_of_state_change h6_cms rfl rfl rfl rfl rfl rfl rfl
            (fun _ => by rw [h6_st, hst]) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        refine ⟨hcms', by rw [hc'_eq]; exact h5_def,
          by rw [hc'_eq]; exact h3_wf, by rw [hc'_eq]; exact h3_bd, by rw [hc'_eq]; exact h3_rcfg,
          by rw [hc'_eq]; exact h3_bwf, by rw [hc'_eq]; exact h3_bcap,
          by rw [hc'_eq]; exact h3_sk, by rw [hc'_eq]; exact h3_skcap,
          by rw [hc'_eq]; exact h3_iss, by rw [hc'_eq]; exact h3_una,
          by rw [hc'_eq]; exact h3_max, by rw [hc'_eq]; exact h3_nxt,
          by rw [hc'_eq]; exact h_mw,
          by rw [hc'_eq]; exact h3_rcv, by rw [hc'_eq]; exact h3_now, by rw [hc'_eq]; exact h3_en,
          by rw [hc'_eq]; exact h3_ag, by rw [hc'_eq]; exact h3_tbs, by rw [hc'_eq]; exact h3_tml,
          by rw [hc'_eq]; exact h3_na, by rw [hc'_eq]; exact h3_id, by rw [hc'_eq]; exact h3_tsr,
          by rw [hc'_eq]; exact h3_las, by rw [hc'_eq]; exact h3_ls, by rw [hc'_eq]; exact h3_ad,
          by rw [hc'_eq]; exact h3_op, by rw [hc'_eq]; exact h3_isn, by rw [hc'_eq]; exact h3_pu,
          by rw [hc'_eq]; exact h3_bnd, by rw [hc'_eq]; exact h3_rst, by rw [hc'_eq]; exact h3_kam,
          by rw [hc'_eq]; exact h3_utm, by rw [hc'_eq]; exact h3_lh, by rw [hc'_eq]; exact h3_kaf,
          by rw [hc'_eq]; exact h3_se, by rw [hc'_eq]; exact h3_gen, by rw [hc'_eq]; exact h3_tos,
          by rw [hc'_eq]; exact h3_hl, by rw [hc'_eq]; exact h3_ch, by rw [hc'_eq]; exact h3_rcold,
          by rw [hc'_eq]; exact h3_alg, by rw [hc'_eq]; exact h3_ots,
          by rw [hc'_eq]; exact h3_r1m, by rw [hc'_eq]; exact h3_r2m, by rw [hc'_eq]; exact h5_r2sm,
          by rw [hc'_eq]; exact h5_ps, by rw [hc'_eq]; exact h5_nao,
          by rw [hc'_eq]; exact h3_scu, by rw [hc'_eq]; exact h3_scpm,
          by rw [hc'_eq]; exact h3_sctba, by rw [hc'_eq]; exact h3_sctb, by rw [hc'_eq]; exact h3_scto,
          by rw [hc'_eq]; exact h3_e1, by rw [hc'_eq]; exact h3_e2,
          by rw [hc'_eq]; exact h_rx1, by rw [hc'_eq]; exact h_rx2,
          ⟨(fun h => by cases h), fun _ =>
            ⟨(fun h => by rw [hst] at h; cases h),
             fun _ => ⟨rfl, by rw [hc'_eq], by rw [hc'_eq], by rw [hc'_eq]; exact h3_ow,
               by rw [hc'_eq]; exact h3_ao, by rw [hc'_eq]; exact h3_rep,
               by rw [hc'_eq]; exact h3_fin, by rw [hc'_eq]; exact h3_kao,
               by rw [hc'_eq]; exact hrt, by rw [hc'_eq]; exact ha,
               by rw [hc'_eq]; exact hp, by rw [hc'_eq]; exact hi,
               by rw [hc'_eq]; simpa [show r.now = c.now from h3_now] using htwv,
               by rw [hc'_eq]; exact hwk, by rw [hc'_eq], by rw [hc'_eq],
               by rw [hc'_eq]; simp [show r.now = c.now from h3_now]⟩,
             (fun h => by rw [hst] at h; cases h),
             fun _ h _ => absurd hst h⟩⟩⟩
      · -- LastAck -> Closed
        obtain ⟨rfl, hc'_eq⟩ := hla (h6_st.trans hst)
        have htxrx := mask_tx_rx_of_clear_close_bits r.cold_mask
        have hcms' : ColdMaskSound c' := by
          rw [hc'_eq]
          have htx_c : ColdMaskSound { r with incarnation.state := .Closed, incarnation.cold_mask := r.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW) } :=
            coldMaskSound_of_state_change h6_cms rfl rfl rfl rfl rfl rfl rfl
              (fun h => by cases h) rfl rfl rfl rfl rfl rfl rfl htxrx.1 htxrx.2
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
            unfold conn.COLD_DEFERRED conn.COLD_IW; decide
          rw [h1, Nat.and_assoc, h2, Nat.and_zero]
        refine ⟨hcms', by rw [hdef0, hc'_eq],
          by rw [hc'_eq]; exact h3_wf, by rw [hc'_eq]; exact h3_bd, by rw [hc'_eq]; exact h3_rcfg,
          by rw [hc'_eq]; exact h3_bwf, by rw [hc'_eq]; exact h3_bcap,
          by rw [hc'_eq]; exact h3_sk, by rw [hc'_eq]; exact h3_skcap,
          by rw [hc'_eq]; exact h3_iss, by rw [hc'_eq]; exact h3_una,
          by rw [hc'_eq]; exact h3_max, by rw [hc'_eq]; exact h3_nxt,
          by rw [hc'_eq]; exact h_mw,
          by rw [hc'_eq]; exact h3_rcv, by rw [hc'_eq]; exact h3_now, by rw [hc'_eq]; exact h3_en,
          by rw [hc'_eq]; exact h3_ag, by rw [hc'_eq]; exact h3_tbs, by rw [hc'_eq]; exact h3_tml,
          by rw [hc'_eq]; exact h3_na, by rw [hc'_eq]; exact h3_id, by rw [hc'_eq]; exact h3_tsr,
          by rw [hc'_eq]; exact h3_las, by rw [hc'_eq]; exact h3_ls, by rw [hc'_eq]; exact h3_ad,
          by rw [hc'_eq]; exact h3_op, by rw [hc'_eq]; exact h3_isn, by rw [hc'_eq]; exact h3_pu,
          by rw [hc'_eq]; exact h3_bnd, by rw [hc'_eq]; exact h3_rst, by rw [hc'_eq]; exact h3_kam,
          by rw [hc'_eq]; exact h3_utm, by rw [hc'_eq]; exact h3_lh, by rw [hc'_eq]; exact h3_kaf,
          by rw [hc'_eq]; exact h3_se, by rw [hc'_eq]; exact h3_gen, by rw [hc'_eq]; exact h3_tos,
          by rw [hc'_eq]; exact h3_hl, by rw [hc'_eq]; exact h3_ch, by rw [hc'_eq]; exact h3_rcold,
          by rw [hc'_eq]; exact h3_alg, by rw [hc'_eq]; exact h3_ots,
          by rw [hc'_eq]; exact h3_r1m, by rw [hc'_eq]; exact h3_r2m, by rw [hc'_eq]; exact h5_r2sm,
          by rw [hc'_eq]; exact h5_ps, by rw [hc'_eq]; exact h5_nao,
          by rw [hc'_eq]; exact h3_scu, by rw [hc'_eq]; exact h3_scpm,
          by rw [hc'_eq]; exact h3_sctba, by rw [hc'_eq]; exact h3_sctb, by rw [hc'_eq]; exact h3_scto,
          by rw [hc'_eq]; exact h3_e1, by rw [hc'_eq]; exact h3_e2,
          by rw [hc'_eq]; exact h_rx1, by rw [hc'_eq]; exact h_rx2,
          ⟨(fun h => by cases h), fun _ =>
            ⟨(fun h => by rw [hst] at h; cases h),
             (fun h => by rw [hst] at h; cases h),
             fun _ => ⟨rfl, by rw [hc'_eq], by rw [hc'_eq],
               by rw [hc'_eq]; simp [show r.reset = c.reset from h3_rst],
               by rw [hc'_eq], by rw [hc'_eq], by rw [hc'_eq], by rw [hc'_eq],
               by rw [hc'_eq], by rw [hc'_eq], by rw [hc'_eq],
               by rw [hc'_eq]; simp [show r.reports = c.reports from h3_rep],
               by rw [hc'_eq]; exact recvStorage.1,
               by rw [hc'_eq]; exact recvStorage.2, by rw [hc'_eq]⟩,
             fun _ _ h => absurd hst h⟩⟩⟩

/-- Execute the accepted ACK on the row produced by the SYN acknowledgment. -/
theorem accept_ack_after_syn_spec
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sackLen : U8) (ack : U64)
    (advancing : c.send.una.val < ack.val) (ackMax : ack.val ≤ c.send.max.val)
    (opened : c.state = .Established ∨ c.state = .FinWait1)
    (mask : ColdMaskSound c) (ring : RingWf lwB c.send_buffer)
    (board : TcpLayerSackInv.SackBoardInv lwE c)
    (issFloor : seq.CYCLE.val ≤ c.send.iss.val) (unaFloor : c.send.iss.val ≤ c.send.una.val)
    (maxLimit : c.send.max.val < seq.LIMIT.val) (recvLimit : c.recv.next.val < seq.LIMIT.val)
    (shift : c.agreed.send_shift.val ≤ 14) (congestionOk : CongestionWf c.congestion c.cc.cubic)
    (rttConfig : (RttProofs.config c.rtt_config).Valid) (rtt : (RttProofs.tcp c.rtt).Bounded)
    (flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits) :
    ∃ step next, arrive.Conn.accept_ack iR iM eR eM c seg sack sackLen ack = ok (step, next) ∧
      (step = .Go → ColdMaskSound next ∧ next.recv = c.recv ∧ next.state ≠ .SynReceived) := by
  have inRange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
    ⟨le_trans (Nat.sub_le _ _) (Nat.le_of_lt advancing), ackMax⟩
  have state : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases opened with established | waiting
    · exact Or.inl established
    · exact Or.inr (Or.inl waiting)
  have unaMax := (Nat.le_of_lt advancing).trans ackMax
  have unaLimit := unaMax.trans_lt maxLimit
  obtain ⟨step, next, run, frame, _⟩ := accept_ack_sync_detail_spec iR iM eR eM lwB lwE
    c seg sack sackLen ack inRange state mask ring board issFloor (unaFloor.trans_lt unaLimit)
    unaFloor unaMax (Nat.le_of_lt maxLimit) unaLimit recvLimit shift congestionOk rttConfig rtt flight
  obtain ⟨nextMask, _, _, _, _, _, _, _, _, _, _, _, _, _, receiving,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, afterAck⟩ := frame
  let finAcked : Bool := match c.send.fin with
    | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
    | _ => false
  refine ⟨step, next, run, fun _ => ⟨nextMask, receiving, ?_⟩⟩
  cases done : finAcked with
  | false =>
    have same := (afterAck.1 done).2.1
    rw [same]
    rcases opened with established | waiting
    · rw [established]; nofun
    · rw [waiting]; nofun
  | true =>
    rcases opened with established | waiting
    · have same := ((afterAck.2 done).2.2.2 (by rw [established]; nofun)
        (by rw [established]; nofun) (by rw [established]; nofun)).2.1
      rw [same, established]
      nofun
    · have advanced := ((afterAck.2 done).1 waiting).2.1
      rw [advanced]
      nofun

/-- The ACK of our SYN on a synchronized row other than TIME-WAIT (SND.UNA = ISS < SEG.ACK, a
CLOSE in SYN-RECEIVED having moved the row on): `ack_of_syn` takes the window from the
segment (RFC 9293 section 3.10.7.4, SYN-RECEIVED), then `accept_ack` runs on that row. -/
private theorem arrive_ack_with_sync_take_spec
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8)
    (ack low : U64) (hack : seq.lift_seq c.send.una seg.ack = ok ack)
    (hlow : seq.sub0 c.send.una c.send.max_window = ok low)
    (hin : ((ack < low) || (ack > c.send.max)) = false)
    (hir : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val)
    (ht : c.send.una = c.send.iss ∧ c.send.una.val < ack.val)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
              c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits) :
    ∃ (step : arrive.Step) (c' : conn.Conn B E),
      arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c') ∧
      (
        ColdMaskSound c' ∧
        (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
          (match c'.state with | .Closed => 0 | _ => (c.cold_mask.val &&& conn.COLD_DEFERRED.val)) ∧
        CongestionWf c'.congestion c'.cc.cubic ∧
        (RttProofs.tcp c'.rtt).Bounded ∧ c'.rtt_config = c.rtt_config ∧
        RingWf lwB c'.send_buffer ∧
        (lwB.view c'.send_buffer.storage).length = (lwB.view c.send_buffer.storage).length ∧
        TcpLayerSackInv.RunsInv lwE c'.sacked (c'.send.una.val + 1) c'.send.max.val ∧
        (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
        c'.send.iss = c.send.iss ∧
        c'.send.una = (if c.send.una.val < ack.val then ack else c.send.una) ∧
        c'.send.max = c.send.max ∧
        c'.send.next = (if c.send.una.val < ack.val then
          (if c.send.next < ack then ack else c.send.next) else c.send.next) ∧
        c'.send.max_window.val = max c.send.max_window.val (seg.window.val * 2 ^ c.agreed.send_shift.val) ∧
        c'.recv = c.recv ∧
        c'.now = c.now ∧ c'.ends = c.ends ∧ c'.agreed = c.agreed ∧
        c'.tx_base_sum = c.tx_base_sum ∧ c'.tx_max_len = c.tx_max_len ∧
        c'.nagle = c.nagle ∧ c'.idle = c.idle ∧ c'.ts_recent = c.ts_recent ∧
        c'.last_ack_sent = c.last_ack_sent ∧ c'.last_send = c.last_send ∧
        c'.ack_delay_ms = c.ack_delay_ms ∧ c'.opened = c.opened ∧ c'.isn = c.isn ∧
        c'.probes_unanswered = c.probes_unanswered ∧ c'.bound = c.bound ∧ c'.reset = c.reset ∧
        c'.keep_alive_ms = c.keep_alive_ms ∧ c'.user_timeout_ms = c.user_timeout_ms ∧
        c'.last_heard = c.last_heard ∧ c'.keep_alive_from = c.keep_alive_from ∧
        c'.soft_error = c.soft_error ∧ c'.generation = c.generation ∧
        c'.tos = c.tos ∧ c'.hop_limit = c.hop_limit ∧ c'.challenge = c.challenge ∧
        c'.recv_cold = c.recv_cold ∧ c'.settings.algorithm = c.settings.algorithm ∧
        c'.offer_timestamps = c.offer_timestamps ∧
        c'.settings = c.settings ∧ c'.settings.r2_ms = c.settings.r2_ms ∧
        c'.retrans.r2_syn_ms = c.retrans.r2_syn_ms ∧
        c'.retrans.probe_seen = c.retrans.probe_seen ∧
        c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed ∧
        c'.send_cold.urgent = c.send_cold.urgent ∧ c'.send_cold.path_mss = c.send_cold.path_mss ∧
        c'.send_cold.ts_bytes_at = c.send_cold.ts_bytes_at ∧
        c'.send_cold.ts_bytes = c.send_cold.ts_bytes ∧
        c'.send_cold.ts_offset = c.send_cold.ts_offset ∧
        c'.ecn.enabled = c.ecn.enabled ∧ c'.ecn.ece_owed = c.ecn.ece_owed ∧
        c'.has_rx_ack_window = true ∧ c'.last_rx_ack_window = seg.window ∧
        (let finAcked : Bool := match c.send.fin with
           | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
           | _ => false
         (finAcked = false →
           step = .Go ∧ c'.state = c.state ∧ c'.owes = c.owes ∧ c'.ack_owed = c.ack_owed ∧
           c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧ c'.keep_alive_owed = c.keep_alive_owed) ∧
         (finAcked = true →
           (c.state = .FinWait1 →
             step = .Go ∧ c'.state = .FinWait2 ∧ c'.changed = true ∧ c'.owes = c.owes ∧
             c'.ack_owed = c.ack_owed ∧ c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧
             c'.keep_alive_owed = c.keep_alive_owed) ∧
           (c.state = .Closing →
             step = .Go ∧ c'.state = .TimeWait ∧ c'.changed = true ∧ c'.owes = c.owes ∧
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
             step = .Go ∧ c'.state = c.state ∧ c'.owes = c.owes ∧ c'.ack_owed = c.ack_owed ∧
             c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧ c'.keep_alive_owed = c.keep_alive_owed)))) ∧
      (c.send.una.val < ack.val → ack.val < c.send.max.val →
        c'.state ≠ .Closed → c'.state ≠ .TimeWait →
        AckRtoArmed c c') ∧
      (c'.timers.persist = c.timers.persist ∨ c'.timers.persist = seq.FAR) ∧
      (c.state ≠ .Closing → c.state ≠ .LastAck → c'.timers.ack = c.timers.ack) ∧
      -- The TIME-WAIT timer and its far flag kept, and the wake time exact or the timers as
      -- they were, except where CLOSING and LAST-ACK set them above.
      (c.state ≠ .Closing → c.state ≠ .LastAck →
        c'.timers.time_wait = c.timers.time_wait ∧ c'.incarnation.tw_at_far = c.incarnation.tw_at_far ∧
        (c'.timers.wake.val = min c'.timers.retransmit.val
          (min c'.timers.ack.val (min c'.timers.time_wait.val
            (min c'.timers.persist.val c'.timers.idle.val))) ∨
         c'.timers = c.timers)) ∧
      -- In-range ACK: SND.WND, SND.WL1, SND.WL2 (taken from the segment when the ACK
      -- acknowledges our SYN, SND.UNA = ISS < SEG.ACK, as RFC 9293 section 3.10.7.4
      -- SYN-RECEIVED says, or when SND.UNA ≤ SEG.ACK and it is newer than the last
      -- update; else SND.WL1 and SND.WL2 unchanged and SND.WND shrunk by the octets
      -- acknowledged unless they already name this segment, as `take_window` does), and
      -- the send buffer after `advance_una_inner`.
      (
        (c.send.una.val ≤ ack.val →
          ∃ pos : U64, seq.lift_seq c.recv.next seg.seq = ok pos ∧
            ((c.send.una = c.send.iss ∧ c.send.una.val < ack.val) ∨
              (TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
                (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
                 TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = true →
              c'.send.window.val = seg.window.val * 2 ^ c.agreed.send_shift.val ∧
              c'.send.wl1 = pos ∧ c'.send.wl2 = ack) ∧
            (¬ (c.send.una = c.send.iss ∧ c.send.una.val < ack.val) →
              (TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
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
      (c.state = .Established → c'.timers.persist = c.timers.persist) ∧
      AckProbeAnswer c c' ∧ c'.congestion.repair = c.congestion.repair ∧
      c'.congestion.mss = c.congestion.mss := by
  have hlim62 : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  have hns : c.state ≠ .SynReceived := by
    rcases hstate with h | h | h | h | h | h <;> rw [h] <;> intro e <;> cases e
  obtain ⟨-, ht_run⟩ :=
    TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec iR iM eR eM c seg sack sack_len
      ack low hack hlow hin hns
  obtain ⟨pos, hpos, -⟩ := ok_of_spec (lift_seq_spec c.recv.next seg.seq (by omega))
  obtain ⟨wnd, hwnd, hwndv⟩ :=
    TcpLayerTopCloseArriveAckOfSynSpec.window_shift_spec seg.window c.agreed.send_shift hsh
  obtain ⟨cm, -, hdef1, hcms1, hrun⟩ := ht_run ht wnd pos hpos hwnd
  set mw : U64 := if wnd > c.send.max_window then wnd else c.send.max_window with hmw
  have hmwv : mw.val = max c.send.max_window.val wnd.val :=
    TcpLayerTopCloseArriveAckOfSynSpec.max_if_val wnd c.send.max_window
  have hir1 : c.send.una.val - mw.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    have := hir.1; omega
  have hmax_eq : max mw.val (seg.window.val * 2 ^ c.agreed.send_shift.val) =
      max c.send.max_window.val (seg.window.val * 2 ^ c.agreed.send_shift.val) := by
    omega
  have hnot_low : ¬ ack.val < c.send.una.val := Nat.lt_asymm ht.2
  have hnewer : (TcpProtoSpec.lt32 (UInt32.ofNat pos.val) (UInt32.ofNat pos.val) ||
      (decide (UInt32.ofNat pos.val = UInt32.ofNat pos.val) &&
       TcpProtoSpec.le32 (UInt32.ofNat ack.val) (UInt32.ofNat ack.val))) = true := by
    simp [TcpProtoSpec.le32]
  obtain ⟨step, c', hacc, hin', harmed, hpers, hAck, hTimeWait, hwin, _, _, _, _, _, hExactPersist,
      hProbe, _, _, repair, mss⟩ :=
    accept_ack_sync_detail_spec iR iM eR eM lwB lwE
    { c with incarnation.cold_mask := cm, incarnation.send := { c.send with window := wnd, wl1 := pos, wl2 := ack, max_window := mw } }
    seg sack sack_len ack hir1 hstate hcms1 hsend_buf hsacked hiss_lo hiss_hi huna_ge
    huna_le_max hmax_lim huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
  dsimp only at hin'
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, rest⟩ := hin'
  obtain ⟨hup, -, hbadv, hbkeep⟩ := hwin
  have a2' : (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (match c'.state with | .Closed => 0 | _ => (c.cold_mask.val &&& conn.COLD_DEFERRED.val)) := by
    rw [a2, hdef1]
  have a14' : c'.send.max_window.val =
      max c.send.max_window.val (seg.window.val * 2 ^ c.agreed.send_shift.val) := by
    rw [a14, hmax_eq]
  have hwin' : c.send.una.val ≤ ack.val →
      ∃ pos : U64, seq.lift_seq c.recv.next seg.seq = ok pos ∧
        ((c.send.una = c.send.iss ∧ c.send.una.val < ack.val) ∨
          (TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
            (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
             TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = true →
          c'.send.window.val = seg.window.val * 2 ^ c.agreed.send_shift.val ∧
          c'.send.wl1 = pos ∧ c'.send.wl2 = ack) ∧
        (¬ (c.send.una = c.send.iss ∧ c.send.una.val < ack.val) →
          (TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
            (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
             TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = false →
          c'.send.window.val = (if c.send.wl1 = pos ∧ c.send.wl2 = ack then c.send.window.val
            else c.send.window.val - (ack.val - c.send.una.val)) ∧
          c'.send.wl1 = c.send.wl1 ∧ c'.send.wl2 = c.send.wl2) := by
    intro hle
    obtain ⟨pos', hpos', hT, -⟩ := hup hle
    have hpp : pos' = pos := by
      rw [hpos] at hpos'
      exact (Result.ok_injective hpos').symm
    subst hpp
    obtain ⟨a, b, d⟩ := hT hnewer
    exact ⟨pos', hpos, fun _ => ⟨a, b, d⟩, fun hn => absurd ht hn⟩
  exact ⟨step, c', hrun.trans hacc,
    ⟨a1, a2', a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14', rest⟩, harmed, hpers, hAck, hTimeWait,
    ⟨hwin', fun hlt => absurd hlt hnot_low, hbadv, hbkeep⟩, hExactPersist, hProbe, repair, mss⟩

abbrev AckInRange (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c c' : conn.Conn B E) (seg : arrive.Seg) (ack : U64) (step : arrive.Step) : Prop :=
  ColdMaskSound c' ∧
  (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
    (match c'.state with | .Closed => 0 | _ => (c.cold_mask.val &&& conn.COLD_DEFERRED.val)) ∧
  CongestionWf c'.congestion c'.cc.cubic ∧
  (RttProofs.tcp c'.rtt).Bounded ∧ c'.rtt_config = c.rtt_config ∧
  RingWf lwB c'.send_buffer ∧
  (lwB.view c'.send_buffer.storage).length = (lwB.view c.send_buffer.storage).length ∧
  TcpLayerSackInv.RunsInv lwE c'.sacked (c'.send.una.val + 1) c'.send.max.val ∧
  (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
  c'.send.iss = c.send.iss ∧
  c'.send.una = (if c.send.una.val < ack.val then ack else c.send.una) ∧
  c'.send.max = c.send.max ∧
  c'.send.next = (if c.send.una.val < ack.val then
    (if c.send.next < ack then ack else c.send.next) else c.send.next) ∧
  c'.send.max_window.val = max c.send.max_window.val (seg.window.val * 2 ^ c.agreed.send_shift.val) ∧
  c'.recv = c.recv ∧
  c'.now = c.now ∧ c'.ends = c.ends ∧ c'.agreed = c.agreed ∧
  c'.tx_base_sum = c.tx_base_sum ∧ c'.tx_max_len = c.tx_max_len ∧
  c'.nagle = c.nagle ∧ c'.idle = c.idle ∧ c'.ts_recent = c.ts_recent ∧
  c'.last_ack_sent = c.last_ack_sent ∧ c'.last_send = c.last_send ∧
  c'.ack_delay_ms = c.ack_delay_ms ∧ c'.opened = c.opened ∧ c'.isn = c.isn ∧
  c'.probes_unanswered = c.probes_unanswered ∧ c'.bound = c.bound ∧ c'.reset = c.reset ∧
  c'.keep_alive_ms = c.keep_alive_ms ∧ c'.user_timeout_ms = c.user_timeout_ms ∧
  c'.last_heard = c.last_heard ∧ c'.keep_alive_from = c.keep_alive_from ∧
  c'.soft_error = c.soft_error ∧ c'.generation = c.generation ∧
  c'.tos = c.tos ∧ c'.hop_limit = c.hop_limit ∧ c'.challenge = c.challenge ∧
  c'.recv_cold = c.recv_cold ∧ c'.settings.algorithm = c.settings.algorithm ∧
  c'.offer_timestamps = c.offer_timestamps ∧
  c'.settings = c.settings ∧ c'.settings.r2_ms = c.settings.r2_ms ∧
  c'.retrans.r2_syn_ms = c.retrans.r2_syn_ms ∧
  c'.retrans.probe_seen = c.retrans.probe_seen ∧
  c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed ∧
  c'.send_cold.urgent = c.send_cold.urgent ∧ c'.send_cold.path_mss = c.send_cold.path_mss ∧
  c'.send_cold.ts_bytes_at = c.send_cold.ts_bytes_at ∧
  c'.send_cold.ts_bytes = c.send_cold.ts_bytes ∧
  c'.send_cold.ts_offset = c.send_cold.ts_offset ∧
  c'.ecn.enabled = c.ecn.enabled ∧ c'.ecn.ece_owed = c.ecn.ece_owed ∧
  c'.has_rx_ack_window = true ∧ c'.last_rx_ack_window = seg.window ∧
  (let finAcked : Bool := match c.send.fin with
     | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
     | _ => false
   (finAcked = false →
     step = .Go ∧ c'.state = c.state ∧ c'.owes = c.owes ∧ c'.ack_owed = c.ack_owed ∧
     c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧ c'.keep_alive_owed = c.keep_alive_owed) ∧
   (finAcked = true →
     (c.state = .FinWait1 →
       step = .Go ∧ c'.state = .FinWait2 ∧ c'.changed = true ∧ c'.owes = c.owes ∧
       c'.ack_owed = c.ack_owed ∧ c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧
       c'.keep_alive_owed = c.keep_alive_owed) ∧
     (c.state = .Closing →
       step = .Go ∧ c'.state = .TimeWait ∧ c'.changed = true ∧ c'.owes = c.owes ∧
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
       step = .Go ∧ c'.state = c.state ∧ c'.owes = c.owes ∧ c'.ack_owed = c.ack_owed ∧
       c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧ c'.keep_alive_owed = c.keep_alive_owed)))

theorem AckInRange.iss_eq {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {c c' : conn.Conn B E} {seg : arrive.Seg} {ack : U64} {step : arrive.Step}
    (facts : AckInRange iR iM eR eM lwB lwE c c' seg ack step) : c'.send.iss = c.send.iss := by
  iterate 9 (replace facts := facts.2)
  exact facts.1

theorem AckInRange.recv_eq {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {c c' : conn.Conn B E} {seg : arrive.Seg} {ack : U64} {step : arrive.Step}
    (facts : AckInRange iR iM eR eM lwB lwE c c' seg ack step) : c'.recv = c.recv := by
  iterate 14 (replace facts := facts.2)
  exact facts.1

theorem AckInRange.now_eq {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {c c' : conn.Conn B E} {seg : arrive.Seg} {ack : U64} {step : arrive.Step}
    (facts : AckInRange iR iM eR eM lwB lwE c c' seg ack step) : c'.now = c.now := by
  iterate 15 (replace facts := facts.2)
  exact facts.1

theorem AckInRange.agreed_eq {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {c c' : conn.Conn B E} {seg : arrive.Seg} {ack : U64} {step : arrive.Step}
    (facts : AckInRange iR iM eR eM lwB lwE c c' seg ack step) : c'.agreed = c.agreed := by
  iterate 17 (replace facts := facts.2)
  exact facts.1

theorem AckInRange.idle_eq {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {c c' : conn.Conn B E} {seg : arrive.Seg} {ack : U64} {step : arrive.Step}
    (facts : AckInRange iR iM eR eM lwB lwE c c' seg ack step) : c'.idle = c.idle := by
  iterate 21 (replace facts := facts.2)
  exact facts.1

/-- Total 2H spec for `arrive.Conn.arrive_ack_with` on any non-`TimeWait`
synchronized state (`Established`, `FinWait1`, `FinWait2`, `CloseWait`,
`Closing`, `LastAck`). Returns the exact outcome (`Drop` out-of-range vs
in-range `after_ack`) and all preserved `SlotWf`/`RowsInv` invariants. -/
theorem arrive_ack_with_sync_total_detail_spec
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
              c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits) :
    ∃ (ack : U64) (step : arrive.Step) (c' : conn.Conn B E),
      arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c') ∧
      seq.lift_seq c.send.una seg.ack = ok ack ∧
      -- Out-of-range ACK
      ((ack.val < c.send.una.val - c.send.max_window.val ∨ c.send.max.val < ack.val) →
        step = .Drop ∧ c' = { c with incarnation.ack_owed := true }) ∧
      -- In-range ACK: core invariants and exact post-`after_ack` transitions
      (c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val →
        AckInRange iR iM eR eM lwB lwE c c' seg ack step) ∧
      (c.send.una.val < ack.val → ack.val < c.send.max.val →
        c'.state ≠ .Closed → c'.state ≠ .TimeWait →
        AckRtoArmed c c') ∧
      (c'.timers.persist = c.timers.persist ∨ c'.timers.persist = seq.FAR) ∧
      (c.state ≠ .Closing → c.state ≠ .LastAck → c'.timers.ack = c.timers.ack) ∧
      -- The TIME-WAIT timer and its far flag kept, and the wake time exact or the timers as
      -- they were, except where CLOSING and LAST-ACK set them above.
      (c.state ≠ .Closing → c.state ≠ .LastAck →
        c'.timers.time_wait = c.timers.time_wait ∧ c'.incarnation.tw_at_far = c.incarnation.tw_at_far ∧
        (c'.timers.wake.val = min c'.timers.retransmit.val
          (min c'.timers.ack.val (min c'.timers.time_wait.val
            (min c'.timers.persist.val c'.timers.idle.val))) ∨
         c'.timers = c.timers)) ∧
      -- In-range ACK: SND.WND, SND.WL1, SND.WL2 (taken from the segment when the ACK
      -- acknowledges our SYN, SND.UNA = ISS < SEG.ACK, as RFC 9293 section 3.10.7.4
      -- SYN-RECEIVED says, or when SND.UNA ≤ SEG.ACK and it is newer than the last
      -- update; else unchanged), and the send buffer after `advance_una_inner`.
      (c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val →
        (c.send.una.val ≤ ack.val →
          ∃ pos : U64, seq.lift_seq c.recv.next seg.seq = ok pos ∧
            ((c.send.una = c.send.iss ∧ c.send.una.val < ack.val) ∨
              (TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
                (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
                 TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = true →
              c'.send.window.val = seg.window.val * 2 ^ c.agreed.send_shift.val ∧
              c'.send.wl1 = pos ∧ c'.send.wl2 = ack) ∧
            (¬ (c.send.una = c.send.iss ∧ c.send.una.val < ack.val) →
              (TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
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
        c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val →
        ¬ c.send.una.val < ack.val →
        c'.rtt = c.rtt ∧ c'.reopen = c.reopen ∧
        (c'.send_cold.urgent = c.send_cold.urgent ∧
          c'.send_cold.urgent_active = c.send_cold.urgent_active) ∧
        ((c'.timers.retransmit = c.timers.retransmit ∨
           c'.timers.retransmit = core.num.U64.saturating_add c.now (connRtoU64 c)) ∧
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
        c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val →
        ¬ c.send.una.val < ack.val →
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
          AckDuplicateOutcome before c' seg ack
            ((match c.agreed.ecn with | .Off => false | .On => true) &&
              ((seg.flags &&& arrive.ECE) != 0#u8))) ∧
      (c.state = .Established → c.send.iss.val < c.send.una.val →
        c.send.una.val < ack.val → step = .Go → AckAdvancingKarn c c' ack ∧
          AckRttObservation iR iM eR eM c seg.stamps ack c'.rtt hvalid) ∧
      (c.state = .Established → c'.timers.persist = c.timers.persist) ∧
      c'.congestion.repair = c.congestion.repair := by
  have hlim62 : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  obtain ⟨ack, hack, _⟩ := ok_of_spec (lift_seq_spec c.send.una seg.ack (by omega))
  obtain ⟨low, hlow, hlowv⟩ := seq_sub0_spec c.send.una c.send.max_window
  by_cases hoor : (ack < low) || (ack > c.send.max)
  · have hoor_p : ack.val < c.send.una.val - c.send.max_window.val ∨ c.send.max.val < ack.val := by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hoor
      rcases hoor with h | h
      · left; have : ack.val < low.val := h; omega
      · right; exact h
    refine ⟨ack, .Drop, { c with incarnation.ack_owed := true }, ?_, hack,
      fun _ => ⟨rfl, rfl⟩, (fun h => by omega), (by intro ha hb; omega), Or.inl rfl, (fun _ _ => rfl),
      (fun _ _ => ⟨rfl, rfl, Or.inr rfl⟩), (fun h => by omega),
      (fun _ _ _ h _ => by omega), (fun _ _ _ h _ => by omega), (fun _ _ _ go => by cases go), (fun _ => rfl), rfl⟩
    unfold arrive.Conn.arrive_ack_with
    rw [hack, bind_ok, hlow, bind_ok]
    simp only [hoor, ↓reduceIte]
  · have hir : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hoor
      have h1 : ¬ (ack.val < low.val) := hoor.1
      have h2 : ¬ (c.send.max.val < ack.val) := hoor.2
      omega
    have hnot_out : ¬ (ack.val < c.send.una.val - c.send.max_window.val ∨ c.send.max.val < ack.val) := by
      omega
    have hin : ((ack < low) || (ack > c.send.max)) = false := Bool.eq_false_iff.mpr hoor
    by_cases ht : c.send.una = c.send.iss ∧ c.send.una.val < ack.val
    · -- The ACK of our SYN: `ack_of_syn` takes the window, then `accept_ack`.
      obtain ⟨step, c', hrun, hbig, harmed, hpers, hAck, hTimeWait, hwin, hExactPersist, _, repair, _⟩ :=
        arrive_ack_with_sync_take_spec iR iM eR eM
        lwB lwE c seg sack sack_len ack low hack hlow hin hir ht hstate hsend_buf hsacked
        hiss_lo hiss_hi huna_ge huna_le_max hmax_lim huna_lim hrx_lim hsh hwf hvalid hbound
        hflight_usize
      exact ⟨ack, step, c', hrun, hack, (fun h => absurd h hnot_out), fun _ => hbig, harmed, hpers,
        hAck, hTimeWait, (fun _ => hwin),
        (fun _ _ _ _ e => absurd ht.2 e), (fun _ _ _ _ e => absurd ht.2 e),
        (fun _ data _ _ => by rw [ht.1] at data; exact (Nat.lt_irrefl _ data).elim), hExactPersist, repair⟩
    · -- Any other ACK: `accept_ack` on the row as it is.
      have hns : c.state ≠ .SynReceived := by
        rcases hstate with h | h | h | h | h | h <;> rw [h] <;> intro e <;> cases e
      obtain ⟨hnt_run, -⟩ :=
        TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec iR iM eR eM c seg sack
          sack_len ack low hack hlow hin hns
      obtain ⟨step, c', hacc, hin', harmed, hpers, hAck, hTimeWait, hwin, hSame, hDuplicate, hKarn,
          _, _, hExactPersist, _, _, _, repair, _⟩ :=
        accept_ack_sync_detail_spec iR iM eR eM lwB lwE
        c seg sack sack_len ack hir hstate hcms hsend_buf hsacked hiss_lo hiss_hi huna_ge
        huna_le_max hmax_lim huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
      obtain ⟨hup, hlow', hbadv, hbkeep⟩ := hwin
      refine ⟨ack, step, c', (hnt_run ht).trans hacc, hack, (fun h => absurd h hnot_out),
        fun _ => hin', harmed, hpers, hAck, hTimeWait,
        (fun _ => ⟨fun hle => ?_, hlow', hbadv, hbkeep⟩),
        (fun a b d _ e => hSame a b d e), (fun a b d _ e => hDuplicate a b d e),
        (fun established data advancing _ => hKarn established data advancing), hExactPersist, repair⟩
      obtain ⟨pos, hpos, hT, hF⟩ := hup hle
      exact ⟨pos, hpos, fun h => hT (h.resolve_left ht), fun _ hf => hF hf⟩

/-- **The probe answer of `accept_ack`** (RFC 9293 section 3.8.6.1), on an in-range ACK of a
non-`TimeWait` synchronized row (the row `ack_of_syn` leaves from SYN-RECEIVED included): the
stage keeps `probe_answered` or sets it to `Yes` on a row that had seen a zero-window probe,
and with the send window zero after it on such a row the probes are answered. -/
theorem accept_ack_probe_answer_spec
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ack : U64)
    (hir : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
              c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits)
    {step : arrive.Step} {c' : conn.Conn B E}
    (hrun : arrive.Conn.accept_ack iR iM eR eM c seg sack sack_len ack = ok (step, c')) :
    AckProbeAnswer c c' := by
  obtain ⟨step', c'', hacc, _, _, _, _, _, _, _, _, _, _, _, _, hP, _⟩ :=
    accept_ack_sync_detail_spec iR iM eR eM lwB lwE
    c seg sack sack_len ack hir hstate hcms hsend_buf hsacked hiss_lo hiss_hi huna_ge
    huna_le_max hmax_lim huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (hrun.symm.trans hacc))
  exact hP

#print axioms accept_ack_probe_answer_spec

/-- **The probe answer of `arrive_ack_with`** (RFC 9293 section 3.8.6.1). On any
non-`TimeWait` synchronized row, the ACK stage keeps `probe_answered` or sets it to `Yes`
(`zwp_acked`) on a row that had seen a zero-window probe; and when it goes on (`Go`, an
in-range ACK) with the send window zero after it on a row that had seen a probe, the probes
are answered. -/
theorem arrive_ack_with_probe_answer_spec
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
              c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits)
    {step : arrive.Step} {c' : conn.Conn B E}
    (hrun : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c')) :
    (c'.probe_answered = c.probe_answered ∨
      (c'.probe_answered = conn.Answered.Yes ∧ c.retrans.probe_seen = true)) ∧
    (step = .Go → c'.send.iss.val < c'.send.una.val →
      c'.send.window = 0#u64 → c.retrans.probe_seen = true →
      c'.probe_answered = conn.Answered.Yes) ∧
    c'.congestion.mss = c.congestion.mss := by
  have hlim62 : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  obtain ⟨ack, hack, _⟩ := ok_of_spec (lift_seq_spec c.send.una seg.ack (by omega))
  obtain ⟨low, hlow, hlowv⟩ := seq_sub0_spec c.send.una c.send.max_window
  by_cases hoor : (ack < low) || (ack > c.send.max)
  · have hdrop : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len =
        ok (.Drop, { c with incarnation.ack_owed := true }) := by
      unfold arrive.Conn.arrive_ack_with
      rw [hack, bind_ok, hlow, bind_ok]
      simp only [hoor, ↓reduceIte]
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (hrun.symm.trans hdrop))
    exact ⟨Or.inl rfl, (fun h => by cases h), rfl⟩
  · have hir : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hoor
      have h1 : ¬ (ack.val < low.val) := hoor.1
      have h2 : ¬ (c.send.max.val < ack.val) := hoor.2
      omega
    have hin : ((ack < low) || (ack > c.send.max)) = false := Bool.eq_false_iff.mpr hoor
    by_cases ht : c.send.una = c.send.iss ∧ c.send.una.val < ack.val
    · obtain ⟨step', c'', hrun', _, _, _, _, _, _, _, hP, _, hM⟩ := arrive_ack_with_sync_take_spec iR iM eR eM
        lwB lwE c seg sack sack_len ack low hack hlow hin hir ht hstate hsend_buf hsacked
        hiss_lo hiss_hi huna_ge huna_le_max hmax_lim huna_lim hrx_lim hsh hwf hvalid hbound
        hflight_usize
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (hrun.symm.trans hrun'))
      exact ⟨hP.1, fun _ => hP.2, hM⟩
    · have hns : c.state ≠ .SynReceived := by
        rcases hstate with h | h | h | h | h | h <;> rw [h] <;> intro e <;> cases e
      obtain ⟨hnt_run, -⟩ :=
        TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec iR iM eR eM c seg sack
          sack_len ack low hack hlow hin hns
      obtain ⟨step', c'', hacc, _, _, _, _, _, _, _, _, _, _, _, _, hP, _, _, _, hM⟩ :=
        accept_ack_sync_detail_spec iR iM eR eM lwB lwE
        c seg sack sack_len ack hir hstate hcms hsend_buf hsacked hiss_lo hiss_hi huna_ge
        huna_le_max hmax_lim huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (hrun.symm.trans ((hnt_run ht).trans hacc)))
      exact ⟨hP.1, fun _ => hP.2, hM⟩

#print axioms arrive_ack_with_probe_answer_spec

theorem arrive_ack_with_sync_total_retransmit_spec
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
              c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits) :
    ∃ (ack : U64) (step : arrive.Step) (c' : conn.Conn B E),
      arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c') ∧
      seq.lift_seq c.send.una seg.ack = ok ack ∧
      -- Out-of-range ACK
      ((ack.val < c.send.una.val - c.send.max_window.val ∨ c.send.max.val < ack.val) →
        step = .Drop ∧ c' = { c with incarnation.ack_owed := true }) ∧
      -- In-range ACK: core invariants and exact post-`after_ack` transitions
      (c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val →
        ColdMaskSound c' ∧
        (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
          (match c'.state with | .Closed => 0 | _ => (c.cold_mask.val &&& conn.COLD_DEFERRED.val)) ∧
        CongestionWf c'.congestion c'.cc.cubic ∧
        (RttProofs.tcp c'.rtt).Bounded ∧ c'.rtt_config = c.rtt_config ∧
        RingWf lwB c'.send_buffer ∧
        (lwB.view c'.send_buffer.storage).length = (lwB.view c.send_buffer.storage).length ∧
        TcpLayerSackInv.RunsInv lwE c'.sacked (c'.send.una.val + 1) c'.send.max.val ∧
        (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
        c'.send.iss = c.send.iss ∧
        c'.send.una = (if c.send.una.val < ack.val then ack else c.send.una) ∧
        c'.send.max = c.send.max ∧
        c'.send.next = (if c.send.una.val < ack.val then
          (if c.send.next < ack then ack else c.send.next) else c.send.next) ∧
        c'.send.max_window.val = max c.send.max_window.val (seg.window.val * 2 ^ c.agreed.send_shift.val) ∧
        c'.recv = c.recv ∧
        c'.now = c.now ∧ c'.ends = c.ends ∧ c'.agreed = c.agreed ∧
        c'.tx_base_sum = c.tx_base_sum ∧ c'.tx_max_len = c.tx_max_len ∧
        c'.nagle = c.nagle ∧ c'.idle = c.idle ∧ c'.ts_recent = c.ts_recent ∧
        c'.last_ack_sent = c.last_ack_sent ∧ c'.last_send = c.last_send ∧
        c'.ack_delay_ms = c.ack_delay_ms ∧ c'.opened = c.opened ∧ c'.isn = c.isn ∧
        c'.probes_unanswered = c.probes_unanswered ∧ c'.bound = c.bound ∧ c'.reset = c.reset ∧
        c'.keep_alive_ms = c.keep_alive_ms ∧ c'.user_timeout_ms = c.user_timeout_ms ∧
        c'.last_heard = c.last_heard ∧ c'.keep_alive_from = c.keep_alive_from ∧
        c'.soft_error = c.soft_error ∧ c'.generation = c.generation ∧
        c'.tos = c.tos ∧ c'.hop_limit = c.hop_limit ∧ c'.challenge = c.challenge ∧
        c'.recv_cold = c.recv_cold ∧ c'.settings.algorithm = c.settings.algorithm ∧
        c'.offer_timestamps = c.offer_timestamps ∧
        c'.settings = c.settings ∧ c'.settings.r2_ms = c.settings.r2_ms ∧
        c'.retrans.r2_syn_ms = c.retrans.r2_syn_ms ∧
        c'.retrans.probe_seen = c.retrans.probe_seen ∧
        c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed ∧
        c'.send_cold.urgent = c.send_cold.urgent ∧ c'.send_cold.path_mss = c.send_cold.path_mss ∧
        c'.send_cold.ts_bytes_at = c.send_cold.ts_bytes_at ∧
        c'.send_cold.ts_bytes = c.send_cold.ts_bytes ∧
        c'.send_cold.ts_offset = c.send_cold.ts_offset ∧
        c'.ecn.enabled = c.ecn.enabled ∧ c'.ecn.ece_owed = c.ecn.ece_owed ∧
        c'.has_rx_ack_window = true ∧ c'.last_rx_ack_window = seg.window ∧
        (let finAcked : Bool := match c.send.fin with
           | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
           | _ => false
         (finAcked = false →
           step = .Go ∧ c'.state = c.state ∧ c'.owes = c.owes ∧ c'.ack_owed = c.ack_owed ∧
           c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧ c'.keep_alive_owed = c.keep_alive_owed) ∧
         (finAcked = true →
           (c.state = .FinWait1 →
             step = .Go ∧ c'.state = .FinWait2 ∧ c'.changed = true ∧ c'.owes = c.owes ∧
             c'.ack_owed = c.ack_owed ∧ c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧
             c'.keep_alive_owed = c.keep_alive_owed) ∧
           (c.state = .Closing →
             step = .Go ∧ c'.state = .TimeWait ∧ c'.changed = true ∧ c'.owes = c.owes ∧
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
             step = .Go ∧ c'.state = c.state ∧ c'.owes = c.owes ∧ c'.ack_owed = c.ack_owed ∧
             c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧ c'.keep_alive_owed = c.keep_alive_owed)))) ∧
      (c.send.una.val < ack.val → ack.val < c.send.max.val →
        c'.state ≠ .Closed → c'.state ≠ .TimeWait →
        AckRtoArmed c c') ∧
      (c'.timers.persist = c.timers.persist ∨ c'.timers.persist = seq.FAR) ∧
      -- In-range ACK: SND.WND, SND.WL1, SND.WL2 (taken from the segment when the ACK
      -- acknowledges our SYN, SND.UNA = ISS < SEG.ACK, as RFC 9293 section 3.10.7.4
      -- SYN-RECEIVED says, or when SND.UNA ≤ SEG.ACK and it is newer than the last
      -- update; else unchanged), and the send buffer after `advance_una_inner`.
      (c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val →
        (c.send.una.val ≤ ack.val →
          ∃ pos : U64, seq.lift_seq c.recv.next seg.seq = ok pos ∧
            ((c.send.una = c.send.iss ∧ c.send.una.val < ack.val) ∨
              (TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
                (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
                 TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = true →
              c'.send.window.val = seg.window.val * 2 ^ c.agreed.send_shift.val ∧
              c'.send.wl1 = pos ∧ c'.send.wl2 = ack) ∧
            (¬ (c.send.una = c.send.iss ∧ c.send.una.val < ack.val) →
              (TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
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
        (¬ c.send.una.val < ack.val → c'.send_buffer = c.send_buffer)) := by
  obtain ⟨ack, step, final, run, lifted, outside, inside, armed, persist, _, _, window, _, _⟩ :=
    arrive_ack_with_sync_total_detail_spec iR iM eR eM lwB lwE c seg sack sack_len
      hstate hcms hsend_buf hsacked hiss_lo hiss_hi huna_ge huna_le_max hmax_lim
      huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
  exact ⟨ack, step, final, run, lifted, outside, inside, armed, persist, window⟩

theorem arrive_ack_with_sync_total_persist_spec
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
              c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits) :
    ∃ (ack : U64) (step : arrive.Step) (c' : conn.Conn B E),
      arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c') ∧
      seq.lift_seq c.send.una seg.ack = ok ack ∧
      -- Out-of-range ACK
      ((ack.val < c.send.una.val - c.send.max_window.val ∨ c.send.max.val < ack.val) →
        step = .Drop ∧ c' = { c with incarnation.ack_owed := true }) ∧
      -- In-range ACK: core invariants and exact post-`after_ack` transitions
      (c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val →
        ColdMaskSound c' ∧
        (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
          (match c'.state with | .Closed => 0 | _ => (c.cold_mask.val &&& conn.COLD_DEFERRED.val)) ∧
        CongestionWf c'.congestion c'.cc.cubic ∧
        (RttProofs.tcp c'.rtt).Bounded ∧ c'.rtt_config = c.rtt_config ∧
        RingWf lwB c'.send_buffer ∧
        (lwB.view c'.send_buffer.storage).length = (lwB.view c.send_buffer.storage).length ∧
        TcpLayerSackInv.RunsInv lwE c'.sacked (c'.send.una.val + 1) c'.send.max.val ∧
        (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
        c'.send.iss = c.send.iss ∧
        c'.send.una = (if c.send.una.val < ack.val then ack else c.send.una) ∧
        c'.send.max = c.send.max ∧
        c'.send.next = (if c.send.una.val < ack.val then
          (if c.send.next < ack then ack else c.send.next) else c.send.next) ∧
        c'.send.max_window.val = max c.send.max_window.val (seg.window.val * 2 ^ c.agreed.send_shift.val) ∧
        c'.recv = c.recv ∧
        c'.now = c.now ∧ c'.ends = c.ends ∧ c'.agreed = c.agreed ∧
        c'.tx_base_sum = c.tx_base_sum ∧ c'.tx_max_len = c.tx_max_len ∧
        c'.nagle = c.nagle ∧ c'.idle = c.idle ∧ c'.ts_recent = c.ts_recent ∧
        c'.last_ack_sent = c.last_ack_sent ∧ c'.last_send = c.last_send ∧
        c'.ack_delay_ms = c.ack_delay_ms ∧ c'.opened = c.opened ∧ c'.isn = c.isn ∧
        c'.probes_unanswered = c.probes_unanswered ∧ c'.bound = c.bound ∧ c'.reset = c.reset ∧
        c'.keep_alive_ms = c.keep_alive_ms ∧ c'.user_timeout_ms = c.user_timeout_ms ∧
        c'.last_heard = c.last_heard ∧ c'.keep_alive_from = c.keep_alive_from ∧
        c'.soft_error = c.soft_error ∧ c'.generation = c.generation ∧
        c'.tos = c.tos ∧ c'.hop_limit = c.hop_limit ∧ c'.challenge = c.challenge ∧
        c'.recv_cold = c.recv_cold ∧ c'.settings.algorithm = c.settings.algorithm ∧
        c'.offer_timestamps = c.offer_timestamps ∧
        c'.settings = c.settings ∧ c'.settings.r2_ms = c.settings.r2_ms ∧
        c'.retrans.r2_syn_ms = c.retrans.r2_syn_ms ∧
        c'.retrans.probe_seen = c.retrans.probe_seen ∧
        c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed ∧
        c'.send_cold.urgent = c.send_cold.urgent ∧ c'.send_cold.path_mss = c.send_cold.path_mss ∧
        c'.send_cold.ts_bytes_at = c.send_cold.ts_bytes_at ∧
        c'.send_cold.ts_bytes = c.send_cold.ts_bytes ∧
        c'.send_cold.ts_offset = c.send_cold.ts_offset ∧
        c'.ecn.enabled = c.ecn.enabled ∧ c'.ecn.ece_owed = c.ecn.ece_owed ∧
        c'.has_rx_ack_window = true ∧ c'.last_rx_ack_window = seg.window ∧
        (let finAcked : Bool := match c.send.fin with
           | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
           | _ => false
         (finAcked = false →
           step = .Go ∧ c'.state = c.state ∧ c'.owes = c.owes ∧ c'.ack_owed = c.ack_owed ∧
           c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧ c'.keep_alive_owed = c.keep_alive_owed) ∧
         (finAcked = true →
           (c.state = .FinWait1 →
             step = .Go ∧ c'.state = .FinWait2 ∧ c'.changed = true ∧ c'.owes = c.owes ∧
             c'.ack_owed = c.ack_owed ∧ c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧
             c'.keep_alive_owed = c.keep_alive_owed) ∧
           (c.state = .Closing →
             step = .Go ∧ c'.state = .TimeWait ∧ c'.changed = true ∧ c'.owes = c.owes ∧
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
             step = .Go ∧ c'.state = c.state ∧ c'.owes = c.owes ∧ c'.ack_owed = c.ack_owed ∧
             c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧ c'.keep_alive_owed = c.keep_alive_owed)))) ∧
      (c'.timers.persist = c.timers.persist ∨ c'.timers.persist = seq.FAR) ∧
      -- In-range ACK: SND.WND, SND.WL1, SND.WL2 (taken from the segment when the ACK
      -- acknowledges our SYN, SND.UNA = ISS < SEG.ACK, as RFC 9293 section 3.10.7.4
      -- SYN-RECEIVED says, or when SND.UNA ≤ SEG.ACK and it is newer than the last
      -- update; else SND.WL1 and SND.WL2 unchanged and SND.WND shrunk by the octets
      -- acknowledged unless they already name this segment, as `take_window` does), and
      -- the send buffer after `advance_una_inner`.
      (c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val →
        (c.send.una.val ≤ ack.val →
          ∃ pos : U64, seq.lift_seq c.recv.next seg.seq = ok pos ∧
            ((c.send.una = c.send.iss ∧ c.send.una.val < ack.val) ∨
              (TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
                (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
                 TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = true →
              c'.send.window.val = seg.window.val * 2 ^ c.agreed.send_shift.val ∧
              c'.send.wl1 = pos ∧ c'.send.wl2 = ack) ∧
            (¬ (c.send.una = c.send.iss ∧ c.send.una.val < ack.val) →
              (TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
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
        (¬ c.send.una.val < ack.val → c'.send_buffer = c.send_buffer)) := by
  obtain ⟨ack, step, final, run, lifted, outside, inside, _, persist, window⟩ :=
    arrive_ack_with_sync_total_retransmit_spec iR iM eR eM lwB lwE c seg sack sack_len
      hstate hcms hsend_buf hsacked hiss_lo hiss_hi huna_ge huna_le_max hmax_lim
      huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
  exact ⟨ack, step, final, run, lifted, outside, inside, persist, window⟩

/-- The original total ACK contract, retaining its existing caller interface. -/
theorem arrive_ack_with_sync_total_spec
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
              c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits) :
    ∃ (ack : U64) (step : arrive.Step) (c' : conn.Conn B E),
      arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c') ∧
      seq.lift_seq c.send.una seg.ack = ok ack ∧
      -- Out-of-range ACK
      ((ack.val < c.send.una.val - c.send.max_window.val ∨ c.send.max.val < ack.val) →
        step = .Drop ∧ c' = { c with incarnation.ack_owed := true }) ∧
      -- In-range ACK: core invariants and exact post-`after_ack` transitions
      (c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val →
        ColdMaskSound c' ∧
        (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
          (match c'.state with | .Closed => 0 | _ => (c.cold_mask.val &&& conn.COLD_DEFERRED.val)) ∧
        CongestionWf c'.congestion c'.cc.cubic ∧
        (RttProofs.tcp c'.rtt).Bounded ∧ c'.rtt_config = c.rtt_config ∧
        RingWf lwB c'.send_buffer ∧
        (lwB.view c'.send_buffer.storage).length = (lwB.view c.send_buffer.storage).length ∧
        TcpLayerSackInv.RunsInv lwE c'.sacked (c'.send.una.val + 1) c'.send.max.val ∧
        (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
        c'.send.iss = c.send.iss ∧
        c'.send.una = (if c.send.una.val < ack.val then ack else c.send.una) ∧
        c'.send.max = c.send.max ∧
        c'.send.next = (if c.send.una.val < ack.val then
          (if c.send.next < ack then ack else c.send.next) else c.send.next) ∧
        c'.send.max_window.val = max c.send.max_window.val (seg.window.val * 2 ^ c.agreed.send_shift.val) ∧
        c'.recv = c.recv ∧
        c'.now = c.now ∧ c'.ends = c.ends ∧ c'.agreed = c.agreed ∧
        c'.tx_base_sum = c.tx_base_sum ∧ c'.tx_max_len = c.tx_max_len ∧
        c'.nagle = c.nagle ∧ c'.idle = c.idle ∧ c'.ts_recent = c.ts_recent ∧
        c'.last_ack_sent = c.last_ack_sent ∧ c'.last_send = c.last_send ∧
        c'.ack_delay_ms = c.ack_delay_ms ∧ c'.opened = c.opened ∧ c'.isn = c.isn ∧
        c'.probes_unanswered = c.probes_unanswered ∧ c'.bound = c.bound ∧ c'.reset = c.reset ∧
        c'.keep_alive_ms = c.keep_alive_ms ∧ c'.user_timeout_ms = c.user_timeout_ms ∧
        c'.last_heard = c.last_heard ∧ c'.keep_alive_from = c.keep_alive_from ∧
        c'.soft_error = c.soft_error ∧ c'.generation = c.generation ∧
        c'.tos = c.tos ∧ c'.hop_limit = c.hop_limit ∧ c'.challenge = c.challenge ∧
        c'.recv_cold = c.recv_cold ∧ c'.settings.algorithm = c.settings.algorithm ∧
        c'.offer_timestamps = c.offer_timestamps ∧
        c'.settings = c.settings ∧ c'.settings.r2_ms = c.settings.r2_ms ∧
        c'.retrans.r2_syn_ms = c.retrans.r2_syn_ms ∧
        c'.retrans.probe_seen = c.retrans.probe_seen ∧
        c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed ∧
        c'.send_cold.urgent = c.send_cold.urgent ∧ c'.send_cold.path_mss = c.send_cold.path_mss ∧
        c'.send_cold.ts_bytes_at = c.send_cold.ts_bytes_at ∧
        c'.send_cold.ts_bytes = c.send_cold.ts_bytes ∧
        c'.send_cold.ts_offset = c.send_cold.ts_offset ∧
        c'.ecn.enabled = c.ecn.enabled ∧ c'.ecn.ece_owed = c.ecn.ece_owed ∧
        c'.has_rx_ack_window = true ∧ c'.last_rx_ack_window = seg.window ∧
        (let finAcked : Bool := match c.send.fin with
           | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
           | _ => false
         (finAcked = false →
           step = .Go ∧ c'.state = c.state ∧ c'.owes = c.owes ∧ c'.ack_owed = c.ack_owed ∧
           c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧ c'.keep_alive_owed = c.keep_alive_owed) ∧
         (finAcked = true →
           (c.state = .FinWait1 →
             step = .Go ∧ c'.state = .FinWait2 ∧ c'.changed = true ∧ c'.owes = c.owes ∧
             c'.ack_owed = c.ack_owed ∧ c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧
             c'.keep_alive_owed = c.keep_alive_owed) ∧
           (c.state = .Closing →
             step = .Go ∧ c'.state = .TimeWait ∧ c'.changed = true ∧ c'.owes = c.owes ∧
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
             step = .Go ∧ c'.state = c.state ∧ c'.owes = c.owes ∧ c'.ack_owed = c.ack_owed ∧
             c'.reports = c.reports ∧ c'.send.fin = c.send.fin ∧ c'.keep_alive_owed = c.keep_alive_owed)))) := by
  obtain ⟨ack, step, final, run, lifted, outside, inside, _⟩ :=
    arrive_ack_with_sync_total_persist_spec iR iM eR eM lwB lwE c seg sack sack_len
      hstate hcms hsend_buf hsacked hiss_lo hiss_hi huna_ge huna_le_max hmax_lim
      huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
  exact ⟨ack, step, final, run, lifted, outside, inside⟩

end SyncAck

#print axioms TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec

#print axioms TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_retransmit_spec

#print axioms TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_persist_spec

#print axioms TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec

end TcpLayerTopCloseArriveAckSyncSpec
