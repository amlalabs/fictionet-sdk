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
import TcpLayer.Lemmas.Close.Arrive.Ack.OfSynSpec
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

/-! # TcpLayerTopCloseArriveAckSyncSpec: retransmit, persist and hold-source specs of the synchronized ACK -/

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

theorem accept_ack_sync_retransmit_spec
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
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits) :
    ∃ (step : arrive.Step) (c' : conn.Conn B E),
      arrive.Conn.accept_ack iR iM eR eM c seg sack sack_len ack = ok (step, c') ∧
      -- Core invariants and exact post-`after_ack` transitions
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
      -- In-range ACK: SND.WND, SND.WL1, SND.WL2 after `take_window` (taken from the
      -- segment when SND.UNA ≤ SEG.ACK and it is newer than the last update; else
      -- SND.WL1 and SND.WL2 unchanged and SND.WND shrunk by the octets acknowledged
      -- unless they already name this segment), and the send buffer after
      -- `advance_una_inner`.
      (
        (c.send.una.val ≤ ack.val →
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
      c'.congestion.repair = c.congestion.repair := by
  obtain ⟨step, final, run, facts, armed, persist, _, _, window, _, _, _, _, _, _, _, _, _, repair, _⟩ :=
    accept_ack_sync_detail_spec iR iM eR eM lwB lwE c seg sack sack_len ack hir
      hstate hcms hsend_buf hsacked hiss_lo hiss_hi huna_ge huna_le_max hmax_lim
      huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
  exact ⟨step, final, run, facts, armed, persist, window, repair⟩

/-- The live ACK result records where a saturated held deadline was allocated. -/
theorem accept_ack_sync_hold_source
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
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits) :
    ∃ (step : arrive.Step) (c' : conn.Conn B E),
      arrive.Conn.accept_ack iR iM eR eM c seg sack sack_len ack = ok (step, c') ∧
      (c.send.una.val < ack.val → c'.state ≠ .Closed → c'.state ≠ .TimeWait →
        AckHoldSource c c') := by
  obtain ⟨step, final, run, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hold, _⟩ :=
    accept_ack_sync_detail_spec iR iM eR eM lwB lwE c seg sack sack_len ack hir
      hstate hcms hsend_buf hsacked hiss_lo hiss_hi huna_ge huna_le_max hmax_lim
      huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
  exact ⟨step, final, run, fun _ => hold⟩

/-- The live ACK result records where a saturated held deadline was allocated,
for any in-range ACK (advancing or non-advancing). -/
theorem accept_ack_sync_hold_source_any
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
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits) :
    ∃ (step : arrive.Step) (c' : conn.Conn B E),
      arrive.Conn.accept_ack iR iM eR eM c seg sack sack_len ack = ok (step, c') ∧
      (c'.state ≠ .Closed → c'.state ≠ .TimeWait → AckHoldSource c c') := by
  obtain ⟨step, final, run, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hold, _⟩ :=
    accept_ack_sync_detail_spec iR iM eR eM lwB lwE c seg sack sack_len ack hir
      hstate hcms hsend_buf hsacked hiss_lo hiss_hi huna_ge huna_le_max hmax_lim
      huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
  exact ⟨step, final, run, hold⟩

theorem accept_ack_sync_persist_spec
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
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits) :
    ∃ (step : arrive.Step) (c' : conn.Conn B E),
      arrive.Conn.accept_ack iR iM eR eM c seg sack sack_len ack = ok (step, c') ∧
      -- Core invariants and exact post-`after_ack` transitions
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
      (c'.timers.persist = c.timers.persist ∨ c'.timers.persist = seq.FAR) ∧
      -- In-range ACK: SND.WND, SND.WL1, SND.WL2 after `update_window` (taken from the
      -- segment when SND.UNA ≤ SEG.ACK and it is newer than the last update, else
      -- unchanged), and the send buffer after `advance_una_inner`.
      (
        (c.send.una.val ≤ ack.val →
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
        (¬ c.send.una.val < ack.val → c'.send_buffer = c.send_buffer)) := by
  obtain ⟨step, final, run, facts, _, persist, window, _⟩ :=
    accept_ack_sync_retransmit_spec iR iM eR eM lwB lwE c seg sack sack_len ack hir
      hstate hcms hsend_buf hsacked hiss_lo hiss_hi huna_ge huna_le_max hmax_lim
      huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
  exact ⟨step, final, run, facts, persist, window⟩

/-- The live `arrive_ack_with` result records where a saturated held deadline was allocated,
for any synchronized state and any in-range ACK (advancing or non-advancing, including
the initial ACK of our SYN). -/
theorem arrive_ack_with_sync_hold_source
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ack : U64)
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack)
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
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits) :
    ∃ (step : arrive.Step) (c' : conn.Conn B E),
      arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c') ∧
      (c'.state ≠ .Closed → c'.state ≠ .TimeWait → AckHoldSource c c') := by
  have hlim62 : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  obtain ⟨low, lowRun, lowVal⟩ := seq_sub0_spec c.send.una c.send.max_window
  have inside : ((ack < low) || (ack > c.send.max)) = false := by
    have below : ¬ ack < low := by
      change ¬ ack.val < low.val
      omega
    have above : ¬ ack > c.send.max := by
      change ¬ c.send.max.val < ack.val
      omega
    simp [below, above]
  have notSynReceived : c.state ≠ .SynReceived := by
    rcases hstate with h | h | h | h | h | h <;> rw [h] <;> intro e <;> cases e
  obtain ⟨wrapper, initial⟩ := TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec
    iR iM eR eM c seg sack sack_len ack low lifted lowRun inside notSynReceived
  by_cases synAck : c.send.una = c.send.iss ∧ c.send.una.val < ack.val
  · obtain ⟨pos, hpos, -⟩ := ok_of_spec (lift_seq_spec c.recv.next seg.seq (by omega))
    obtain ⟨wnd, hwnd, -⟩ :=
      TcpLayerTopCloseArriveAckOfSynSpec.window_shift_spec seg.window c.agreed.send_shift hsh
    obtain ⟨cm, -, -, hcms1, hrun⟩ := initial synAck wnd pos hpos hwnd
    set mw : U64 := if wnd > c.send.max_window then wnd else c.send.max_window with hmw
    have hmwv : mw.val = max c.send.max_window.val wnd.val :=
      TcpLayerTopCloseArriveAckOfSynSpec.max_if_val wnd c.send.max_window
    have hir1 : c.send.una.val - mw.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
      have := hir.1; omega
    obtain ⟨step, c', hacc, hold⟩ :=
      accept_ack_sync_hold_source_any iR iM eR eM lwB lwE
        { c with incarnation.cold_mask := cm, incarnation.send := { c.send with window := wnd, wl1 := pos, wl2 := ack, max_window := mw } }
        seg sack sack_len ack hir1 hstate hcms1 hsend_buf hsacked hiss_lo hiss_hi huna_ge
        huna_le_max hmax_lim huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
    exact ⟨step, c', hrun.trans hacc, hold⟩
  · obtain ⟨step, c', hacc, hold⟩ :=
      accept_ack_sync_hold_source_any iR iM eR eM lwB lwE c seg sack sack_len ack hir hstate hcms
        hsend_buf hsacked hiss_lo hiss_hi huna_ge huna_le_max hmax_lim huna_lim hrx_lim hsh hwf
        hvalid hbound hflight_usize
    exact ⟨step, c', (wrapper synAck).trans hacc, hold⟩

#print axioms arrive_ack_with_sync_hold_source

end SyncAck

#print axioms TcpLayerTopCloseArriveAckSyncSpec.accept_ack_sync_persist_spec

#print axioms TcpLayerTopCloseArriveAckSyncSpec.accept_ack_sync_retransmit_spec

end TcpLayerTopCloseArriveAckSyncSpec
