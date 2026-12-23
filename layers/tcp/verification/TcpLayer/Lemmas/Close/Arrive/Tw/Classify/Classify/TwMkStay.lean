import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Facts
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.LiveStep.TakeGeneralTwNoReopenSpec
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rel.SendBufWf
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveRfc TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseHelpers
open TcpLayerTopCloseArriveTwRfc TcpLayerTopCloseArriveTwSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTwClassify

variable {offers : Bool}

theorem tw_mk_stay_gen {Bf Rn : Type}
    {row c1 c2 : conn.Conn Bf Rn} {now1 : U64} {inc : Inc Msg}
    {x : Rx}
    (hc1_pres : TwPreserved row c1 now1)
    (hc1_step : TwLiveStep row c1 now1)
    (hc1_reset : c1.reset = conn.Reset.None)
    (hc1_def : (c1.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (hc1_times : c1.outstanding_since.val ≤ now1.val)
    (hcore : TwCoreW c1 c2)
    (hdef2 : (c2.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c1.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (hlim2 : (c2.cold_mask.val &&& conn.COLD_LIMITED.val) = (c1.cold_mask.val &&& conn.COLD_LIMITED.val))
    (hsound2 : ColdMaskSound c2)
    (hkao2 : c2.keep_alive_owed = conn.KeepAlive.No ∨ c2.keep_alive_owed = row.keep_alive_owed)
    (htimes2 : c2.keep_alive_from.val ≤ now1.val ∧ c2.last_heard.val ≤ now1.val)
    (hmw_eq : c2.send.max_window.val = (sndState inc.agreed (inc.proto ++ [.received x])).maxWnd)
    (hmw_le : c2.send.max_window.val ≤ 1073725440)
    (hch_le : c2.challenge.count.val ≤ c2.settings.challenge_limit.val)
    (he_ec_imp : x.d.ceHonored = false → row.agreed.ecn = conn.Ecn.On → 
      eceOn (inc.proto ++ [.received x]) = true → c2.ecn.ece_owed = true)
    (hts_s : c2.agreed.stamps = conn.Stamps.On →
      ∀ tc, tsState inc.agreed (inc.proto ++ [.received x]) = some tc →
        tc.st.tsRecent = UInt32.ofNat c2.ts_recent.val ∧
        tc.st.lastAckSent = UInt32.ofNat c2.last_ack_sent.val ∧
        tc.lastRecordMs = c2.recv_cold.ts_recent_at.val ∧
        (tc.st.tsRecentValid = false → TcpProtoSpec.tsIdleLimitMs < c2.now.val - c2.recv_cold.ts_recent_at.val))
    (how_m : c1.owes = true → c2.owes = true)
    (how_r : owedReplies inc.agreed (inc.proto ++ [.received x]) ≠ [] →
      (owedReplies inc.agreed inc.proto ≠ [] → RowReadyOrDeferred row) →
      RowReadyOrDeferred c2)
    (hack_m : c1.ack_owed = true → c2.ack_owed = true)
    (hretx_e : c2.timers.retransmit = c1.timers.retransmit ∨ c2.timers.retransmit = seq.FAR)
    (hack_e : c2.timers.ack = c1.timers.ack ∨ (c2.timers.ack = seq.FAR ∧ c2.ack_owed = true ∧ c2.owes = true))
    (hper_e : c2.timers.persist = c1.timers.persist ∨ c2.timers.persist = seq.FAR)
    (htw_e : c2.timers.time_wait.val = min (twAnchor inc.agreed (inc.proto ++ [.received x]) + 2 * mslMs) seq.FAR.val ∧
      c2.incarnation.tw_at_far = decide (twAnchor inc.agreed (inc.proto ++ [.received x]) + 2 * mslMs = seq.FAR.val))
    (hid_f : c2.timers.idle = seq.FAR ∧ c2.keep_alive_at = seq.FAR ∧ c2.user_timeout_at = seq.FAR)
    (hwk : c2.timers.wake.val =
      min c2.timers.retransmit.val (min c2.timers.ack.val
        (min c2.timers.time_wait.val (min c2.timers.persist.val c2.timers.idle.val))))
    (hrx2 : (x.d.action = .process ∧ x.seg.header.flags.ack = true ∧ c2.has_rx_ack_window = true ∧
        UInt16.ofNat c2.last_rx_ack_window.val = x.seg.header.window) ∨
      (x.d.action ≠ .process ∧ c2.has_rx_ack_window = c1.has_rx_ack_window ∧
        c2.last_rx_ack_window = c1.last_rx_ack_window))
    (halive2 : (x.d.action = .process ∧ c1.idle = conn.Idle.On ∧ c2.probes_unanswered = 0#u8 ∧
        c2.last_heard = now1 ∧ c2.keep_alive_from = now1 ∧ c2.keep_alive_owed = conn.KeepAlive.No) ∨
      ((x.d.action = .process → c1.idle = conn.Idle.Off) ∧
        c2.probes_unanswered = c1.probes_unanswered ∧ c2.last_heard = c1.last_heard ∧
        c2.keep_alive_from = c1.keep_alive_from ∧ c2.keep_alive_owed = c1.keep_alive_owed))
    (hao_r : x.d.action = .replyAck → c2.ack_owed = true)
    (hao_t : x.d.action = .process → x.d.verdict = .outsideWindow → x.replyWithheld = false →
      c2.ack_owed = true)
    (hao_w : x.replyWithheld = true → c2.ack_owed = true → c1.ack_owed = true)
    (hecn2 : (x.d.ceHonored = true ∧ c2.ecn.ece_owed = true) ∨
      (x.d.ceHonored = false ∧ x.d.action = .process ∧ x.seg.header.flags.cwr = true ∧
        row.agreed.ecn = conn.Ecn.On ∧ c2.ecn.ece_owed = false) ∨
      (x.d.ceHonored = false ∧
        ¬ (x.d.action = .process ∧ x.seg.header.flags.cwr = true ∧ row.agreed.ecn = conn.Ecn.On) ∧
        c2.ecn.ece_owed = c1.ecn.ece_owed))
    (hchw : TwChallengeWrite deviceMtu row c2 now1 inc x)
    (hinv_s : ∀ (rb : Usize) (k : Std.Array U8 32#usize),
      match TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb deviceMtu k) inc.agreed (inc.proto ++ [.received x]) with
      | none => c2.incarnation.recv_cold.invalid_ack_at = seq.FAR
      | some t => c2.incarnation.recv_cold.invalid_ack_at.val = t) :
    TwStayPre deviceMtu row c2 now1 inc x :=
  { state := hcore.state.trans hc1_pres.state,
    now := hcore.now.trans hc1_pres.now,
    generation := hcore.generation.trans hc1_pres.generation,
    bound := hcore.bound.trans hc1_pres.bound,
    orphaned := hcore.orphaned.trans hc1_pres.orphaned, ended := hcore.ended.trans hc1_pres.ended,
    listener_port := hcore.listener_port.trans hc1_pres.listener_port,
    flight := hcore.flight.trans hc1_pres.flight,
    ends := hcore.ends.trans hc1_pres.ends,
    reports := hcore.reports.trans hc1_pres.reports,
    reset := hcore.reset.trans hc1_reset,
    agreed := hcore.agreed.trans hc1_pres.agreed,
    recv := hcore.recv.trans hc1_pres.recv,
    recv_buffer := hcore.recv_buffer.trans hc1_pres.recv_buffer,
    early := hcore.early.trans hc1_pres.early,
    settings := hcore.settings.trans hc1_pres.settings,
    last_ack_sent := hcore.last_ack_sent.trans hc1_pres.last_ack_sent,
    send_iss := hcore.send_iss.trans (congrArg (fun s => s.iss) hc1_pres.send),
    send_una := hcore.send_una.trans (congrArg (fun s => s.una) hc1_pres.send),
    send_next := hcore.send_next.trans (congrArg (fun s => s.next) hc1_pres.send),
    send_max := hcore.send_max.trans (congrArg (fun s => s.max) hc1_pres.send),
    send_fin := hcore.send_fin.trans (congrArg (fun s => s.fin) hc1_pres.send),
    send_buf := hcore.send_buf.trans hc1_pres.send_buffer,
    send_wl1 := hcore.send_wl1.trans (congrArg (fun s => s.wl1) hc1_pres.send),
    send_wl2 := hcore.send_wl2.trans (congrArg (fun s => s.wl2) hc1_pres.send),
    send_window := hcore.send_window.trans (congrArg (fun s => s.window) hc1_pres.send),
    send_max_window_eq := hmw_eq,
    send_max_window_le := hmw_le,
    sacked := hcore.sacked.trans hc1_pres.sacked,
    nagle := hcore.nagle.trans hc1_pres.nagle,
    cc := hcore.cc.trans hc1_pres.cc,
    retrans := hcore.retrans.trans hc1_pres.retrans,
    user_timeout_ms := hcore.user_timeout_ms.trans hc1_pres.user_timeout_ms,
    keep_alive_ms := hcore.keep_alive_ms.trans hc1_pres.keep_alive_ms,
    tos := hcore.tos.trans hc1_pres.tos,
    hop_limit := hcore.hop_limit.trans hc1_pres.hop_limit,
    opened := hcore.opened.trans hc1_pres.opened,
    idle := hcore.idle.trans hc1_pres.idle,
    ack_delay_ms := hcore.ack_delay_ms.trans hc1_pres.ack_delay_ms,
    challenge_le := hch_le,
    rtt := hcore.rtt.trans hc1_pres.rtt,
    rtt_config := hcore.rtt_config.trans hc1_pres.rtt_config,
    congestion := hcore.congestion.trans hc1_pres.congestion,
    karn := hcore.karn.trans hc1_pres.karn,
    send_cold := hcore.send_cold.trans hc1_pres.send_cold,
    tx_base_sum := hcore.tx_base_sum.trans hc1_pres.tx_base_sum,
    tx_max_len := hcore.tx_max_len.trans hc1_pres.tx_max_len,
    reopen_from_tw := hcore.reopen_from_tw.trans (congrArg (fun r => r.from_tw) hc1_pres.reopen),
    recv_cold_urg := hcore.recv_cold_urg.trans (congrArg (fun r => r.urgent_signaled) hc1_pres.recv_cold),
    recv_cold_cons := hcore.recv_cold_cons.trans (congrArg (fun r => r.consumed) hc1_pres.recv_cold),
    ecn_red := hcore.ecn_red.trans hc1_pres.ecn_red,
    ecn_cwr := hcore.ecn_cwr.trans hc1_pres.ecn_cwr,
    ecn_ece_non_ce := he_ec_imp,
    ts_sync' := hts_s,
    cold_def_eq := hdef2.trans hc1_def,
    cold_lim_eq := hlim2.trans hc1_pres.cold_limited,
    cold_sound := hsound2,
    owes_mono := fun h => how_m (hc1_step.owes_mono h),
    owed_ready := how_r,
    ack_owed_mono := fun h => hack_m (hc1_step.ack_owed_mono h),
    retx_eq_or_far := hretx_e.elim (fun h => hc1_step.retx_eq_or_far.imp (h.trans ·) (h.trans ·)) Or.inr,
    ack_eq_or_owed := hack_e.elim
      (fun h => hc1_step.ack_eq_or_owed.elim
        (fun h0 => Or.inl (h.trans h0))
        (fun ⟨h0, ha, ho⟩ => Or.inr ⟨h.trans h0, hack_m ha, how_m ho⟩))
      Or.inr,
    persist_eq_or_far := hper_e.elim (fun h => hc1_step.persist_eq_or_far.imp (h.trans ·) (h.trans ·)) Or.inr,
    tw_exact := htw_e,
    idle_far := ⟨hid_f.1, hid_f.2.1, hid_f.2.2, hkao2⟩,
    wake_eq := hwk,
    times_le := ⟨htimes2.1, by rw [hcore.outstanding_since]; exact hc1_times, htimes2.2⟩,
    probe_answered := hcore.probe_answered.trans hc1_step.same.2.2.2.2.1,
    rx_ack := hrx2.imp id (fun ⟨h0, h1, h2⟩ =>
      ⟨h0, h1.trans hc1_step.same.2.2.2.2.2.1, h2.trans hc1_step.same.2.2.2.2.2.2⟩),
    alive := halive2.imp
      (fun ⟨h0, h1, h2⟩ => ⟨h0, hc1_pres.idle.symm.trans h1, h2⟩)
      (fun ⟨h0, h1, h2, h3, h4⟩ => ⟨fun hp => hc1_pres.idle.symm.trans (h0 hp),
        h1.trans hc1_step.same.1, h2.trans hc1_step.same.2.1, h3.trans hc1_step.same.2.2.1,
        h4.trans hc1_step.same.2.2.2.1⟩),
    ack_owed_reply := hao_r,
    ack_owed_outside := hao_t,
    ack_owed_withheld := fun held owed => hc1_step.ack_owed_origin (hao_w held owed),
    ecn_ece := hecn2.imp id (Or.imp id (fun ⟨h0, h1, h2⟩ =>
      ⟨h0, h1, h2.trans hc1_pres.ecn_ece⟩)),
    last_send := hcore.last_send.trans hc1_pres.last_send,
    isn := hcore.isn.trans hc1_pres.isn,
    resend := hcore.resend.trans hc1_pres.resend,
    challenge_write := hchw,
    invalid_ack_sync := hinv_s,
    next_rtt_config := hcore.next_rtt_config.trans hc1_pres.next_rtt_config }

theorem tw_mk_stay {Bf Rn : Type}
    {row c1 c2 : conn.Conn Bf Rn} {now1 : U64} {inc : Inc Msg}
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {seg : arrive.Seg} {segSpec : TcpProtoSpec.Segment} {rs : ReceiveState}
    (hc1_pres : TwPreserved row c1 now1)
    (hc1_step : TwLiveStep row c1 now1)
    (hc1_reset : c1.reset = conn.Reset.None)
    (hc1_sound : ColdMaskSound c1)
    (hc1_def : (c1.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (hc1_idle : c1.timers.idle = seq.FAR ∧ c1.keep_alive_at = seq.FAR ∧
      c1.user_timeout_at = seq.FAR ∧
      (c1.keep_alive_owed = conn.KeepAlive.No ∨ c1.keep_alive_owed = row.keep_alive_owed))
    (hc1_times : c1.keep_alive_from.val ≤ now1.val ∧
      c1.outstanding_since.val ≤ now1.val ∧ c1.last_heard.val ≤ now1.val)
    (act : RxAction) (hcore : TwCoreEq c1 c2)
    (hmw_eq : c2.send.max_window.val = (sndState inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers act)])).maxWnd)
    (hmw_le : c2.send.max_window.val ≤ 1073725440)
    (hch_le : c2.challenge.count.val ≤ c2.settings.challenge_limit.val)
    (he_ec_eq : c2.ecn.ece_owed = c1.ecn.ece_owed)
    (he_ec_imp : (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers act).d.ceHonored = false → row.agreed.ecn = conn.Ecn.On → 
      eceOn (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers act)]) = true → c2.ecn.ece_owed = true)
    (hts_s : c2.agreed.stamps = conn.Stamps.On →
      ∀ tc, tsState inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers act)]) = some tc →
        tc.st.tsRecent = UInt32.ofNat c2.ts_recent.val ∧
        tc.st.lastAckSent = UInt32.ofNat c2.last_ack_sent.val ∧
        tc.lastRecordMs = c2.recv_cold.ts_recent_at.val ∧
        (tc.st.tsRecentValid = false → TcpProtoSpec.tsIdleLimitMs < c2.now.val - c2.recv_cold.ts_recent_at.val))
    (how_m : c1.owes = true → c2.owes = true)
    (how_r : owedReplies inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers act)]) ≠ [] →
      (owedReplies inc.agreed inc.proto ≠ [] → RowReadyOrDeferred row) →
      RowReadyOrDeferred c2)
    (hack_m : c1.ack_owed = true → c2.ack_owed = true)
    (hretx_e : c2.timers.retransmit = c1.timers.retransmit ∨ c2.timers.retransmit = seq.FAR)
    (hack_e : c2.timers.ack = c1.timers.ack ∨ (c2.timers.ack = seq.FAR ∧ c2.ack_owed = true ∧ c2.owes = true))
    (hper_e : c2.timers.persist = c1.timers.persist ∨ c2.timers.persist = seq.FAR)
    (htw_e : c2.timers.time_wait.val = min (twAnchor inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers act)]) + 2 * mslMs) seq.FAR.val ∧
      c2.incarnation.tw_at_far = decide (twAnchor inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers act)]) + 2 * mslMs = seq.FAR.val))
    (hid_f : c2.timers.idle = seq.FAR ∧ c2.keep_alive_at = seq.FAR ∧ c2.user_timeout_at = seq.FAR)
    (hwk : c2.timers.wake.val =
      min c2.timers.retransmit.val (min c2.timers.ack.val
        (min c2.timers.time_wait.val (min c2.timers.persist.val c2.timers.idle.val))))
    (hnp : act ≠ .process) (hao_r : act = .replyAck → c2.ack_owed = true)
    (hchw : TwChallengeWrite deviceMtu row c2 now1 inc (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers act))
    (hinv_s : ∀ (rb : Usize) (k : Std.Array U8 32#usize),
      match TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb deviceMtu k) inc.agreed
          (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers act)]) with
      | none => c2.incarnation.recv_cold.invalid_ack_at = seq.FAR
      | some t => c2.incarnation.recv_cold.invalid_ack_at.val = t) :
    TwStayPre deviceMtu row c2 now1 inc (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers act) :=
  tw_mk_stay_gen hc1_pres hc1_step hc1_reset hc1_def hc1_times.2.1 hcore.toW
    (by rw [hcore.cold_mask])
    (by rw [hcore.cold_mask])
    (coldMaskSound_of_fields_eq hc1_sound hcore.cold_mask hcore.tos hcore.hop_limit
      hcore.ecn_en (congrArg conn.Agreed.ecn hcore.agreed)
      (fun h => by rw [hcore.ecn_th] at h; exact h)
      (fun h => he_ec_eq ▸ h) hcore.ecn_cwr (congrArg conn.SendCold.urgent_active hcore.send_cold)
      (congrArg assemble.Runs.len hcore.early) (congrArg conn.Settings.algorithm hcore.settings)
      (congrArg assemble.Runs.len hcore.sacked) hcore.reopen_from_tw
      (congrArg (fun r => r.r1_advised) hcore.retrans) hcore.recv_cold_urg
      (congrArg conn.Agreed.stamps hcore.agreed) (congrArg conn.SendCold.prev_loss_end hcore.send_cold)
      (congrArg (fun g => g.recovery) hcore.congestion) hcore.state hcore.send_window
      (congrArg conn.SendCold.sack_dups hcore.send_cold))
    (hc1_idle.2.2.2.imp (hcore.keep_alive_owed.trans ·) (hcore.keep_alive_owed.trans ·))
    ⟨by rw [hcore.keep_alive_from]; exact hc1_times.1, by rw [hcore.last_heard]; exact hc1_times.2.2⟩
    hmw_eq hmw_le hch_le he_ec_imp hts_s how_m how_r hack_m hretx_e hack_e hper_e htw_e hid_f hwk
    (Or.inr ⟨hnp, hcore.has_rx_ack_window, hcore.last_rx_ack_window⟩)
    (Or.inr ⟨fun h => absurd h hnp, hcore.probes_unanswered, hcore.last_heard, hcore.keep_alive_from,
      hcore.keep_alive_owed⟩)
    hao_r (fun h => absurd h hnp) (fun held => absurd (process_of_replyWithheld held) hnp)
    (Or.inr (Or.inr ⟨by cases act <;> simp_all [twMkRx, twCeHon], fun h => hnp h.1, he_ec_eq⟩))
    hchw hinv_s

end TcpLayerTopCloseArriveTwClassify
