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
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Facts
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.LiveStep.TakeGeneralTwNoReopenSpec
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rel.SendBufWf
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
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

namespace TwStayRel

variable {Bf Rn : Type} {row c' : conn.Conn Bf Rn} {now1 : U64} {inc : Inc Msg} {x : Rx}

theorem recv_buf_byte {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (h : TwStayRel deviceMtu row c' now1 inc x) (k : Nat) :
    ringByteAt lw c'.recv_buffer k = ringByteAt lw row.recv_buffer k := by
  rw [h.recv_buffer]

theorem recv_buf_wf {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (h : TwStayRel deviceMtu row c' now1 inc x)
    (wf : RingWf lw row.recv_buffer) : RingWf lw c'.recv_buffer := by
  rw [h.recv_buffer]; exact wf

/-- A row without ECN keeps its ECN-Echo flag: the CWR clear and the CE set are both gated
on `agreed.ecn = On`. -/
theorem ece_off (h : TwStayRel deviceMtu row c' now1 inc x) (off : row.agreed.ecn = conn.Ecn.Off) :
    c'.ecn.ece_owed = row.ecn.ece_owed := by
  rcases h.ecn_ece with ⟨honored, _⟩ | ⟨_, _, _, on, _⟩ | ⟨_, _, same⟩
  · rw [h.ce_on honored] at off; cases off
  · rw [on] at off; cases off
  · exact same

end TwStayRel

/-- The CE mark is applied inside the arrival (`arrive_open_general_with`), so the
stay summary follows from `TwStayPre` once an honored CE mark is known to have set
`ece_owed`. -/
theorem TwStayPre.to_rel {Bf Rn : Type}
    {row c2 : conn.Conn Bf Rn} {now1 : U64} {inc : Inc Msg} {x : Rx}
    (hp : TwStayPre deviceMtu row c2 now1 inc x)
    (hce : x.d.ceHonored = true → c2.ecn.ece_owed = true)
    (hon : x.d.ceHonored = true → row.agreed.ecn = conn.Ecn.On) :
    TwStayRel deviceMtu row c2 now1 inc x :=
  { state := hp.state, now := hp.now, generation := hp.generation, bound := hp.bound,
    orphaned := hp.orphaned, ended := hp.ended, listener_port := hp.listener_port, flight := hp.flight,
    ends := hp.ends, reports := hp.reports, reset := hp.reset, agreed := hp.agreed,
    recv := hp.recv, recv_buffer := hp.recv_buffer, early := hp.early, settings := hp.settings,
    last_ack_sent := hp.last_ack_sent, send_iss := hp.send_iss,
    send_una := hp.send_una, send_next := hp.send_next, send_max := hp.send_max,
    send_fin := hp.send_fin, send_buf := hp.send_buf, send_wl1 := hp.send_wl1,
    send_wl2 := hp.send_wl2, send_window := hp.send_window,
    send_max_window_eq := hp.send_max_window_eq, send_max_window_le := hp.send_max_window_le,
    sacked := hp.sacked, nagle := hp.nagle, cc := hp.cc, retrans := hp.retrans,
    user_timeout_ms := hp.user_timeout_ms, keep_alive_ms := hp.keep_alive_ms,
    tos := hp.tos, hop_limit := hp.hop_limit, opened := hp.opened, idle := hp.idle,
    ack_delay_ms := hp.ack_delay_ms, challenge_le := hp.challenge_le,
    rtt := hp.rtt, rtt_config := hp.rtt_config, congestion := hp.congestion,
    karn := hp.karn, send_cold := hp.send_cold, tx_base_sum := hp.tx_base_sum,
    tx_max_len := hp.tx_max_len, reopen_from_tw := hp.reopen_from_tw,
    recv_cold_urg := hp.recv_cold_urg, recv_cold_cons := hp.recv_cold_cons,
    ecn_red := hp.ecn_red, ecn_cwr := hp.ecn_cwr,
    ecn_ece_imp := fun on hece => by
      cases hh : x.d.ceHonored
      · exact hp.ecn_ece_non_ce hh on hece
      · exact hce hh,
    ts_sync' := hp.ts_sync', cold_def_eq := hp.cold_def_eq, cold_lim_eq := hp.cold_lim_eq,
    cold_sound := hp.cold_sound, owes_mono := hp.owes_mono,
    owed_ready := hp.owed_ready, ack_owed_mono := hp.ack_owed_mono,
    retx_eq_or_far := hp.retx_eq_or_far, ack_eq_or_owed := hp.ack_eq_or_owed,
    persist_eq_or_far := hp.persist_eq_or_far, tw_exact := hp.tw_exact,
    idle_far := hp.idle_far, wake_eq := hp.wake_eq, times_le := hp.times_le,
    probe_answered := hp.probe_answered, rx_ack := hp.rx_ack, alive := hp.alive,
    ack_owed_reply := hp.ack_owed_reply, ack_owed_outside := hp.ack_owed_outside,
    ack_owed_withheld := hp.ack_owed_withheld, ecn_ece := hp.ecn_ece, ce_on := hon,
    last_send := hp.last_send, isn := hp.isn, resend := hp.resend,
    challenge_write := hp.challenge_write,
    invalid_ack_sync := hp.invalid_ack_sync,
    next_rtt_config := hp.next_rtt_config }

def TwBranchResult (deviceMtu : Aeneas.Std.U32) {Bf Rn : Type} (config : memory.Config) (key : Std.Array U8 32#usize)
    (row c1 c' : conn.Conn Bf Rn) (now1 : U64) (inc : Inc Msg)
    (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (segSpec : TcpProtoSpec.Segment) (offers : Bool) : Prop :=
  ∃ x : Rx,
    x.t = now1.val ∧
    x.bytes = tcpOcts bytes.val ∧
    x.arrival = dgArrival dg net segSpec ∧
    (x.seg.isSyn = false ∨ x.d.action ≠ .process) ∧
    RecvOk (netSwap (TcpSegmentRfc.netOf net)) (tcpLocalConfigOf config.receive_bytes deviceMtu key)
      inc.agreed inc.proto x ∧
    AgreedOk (netSwap (TcpSegmentRfc.netOf net)).version
      (tcpLocalConfigOf config.receive_bytes deviceMtu key).rcvShiftWanted
      (inc.proto ++ [.received x]) inc.agreed ∧
    (∃ rs, receiveState inc.agreed inc.proto = some rs ∧ x.d.queued = rs.queued ∧ rs.finDone = true) ∧
    (x.d.timestampOffer = twOffer row segSpec offers x.d.action ∧ x.d.hostThrottled = false ∧
      (x.d.throttled = true → TcpLayerTopCloseArriveSyncSpec.challengeAckAvailable c1 = false)) ∧
    (((x.d.action = .dropSilent ∨ x.d.action = .replyAck ∨ x.d.action = .process) ∧
      TwStayRel deviceMtu row c' now1 inc x) ∨
     (x.d.action = .reset ∧ TwResetRel row c' now1))

variable {M Bf Rn Rw Ow : Type}

variable {offers : Bool}

structure TwBranchEnv (deviceMtu : Aeneas.Std.U32)
    (mem : memory.Memory M Bf Rn Rw Ow) (config : memory.Config) (key : Std.Array U8 32#usize)
    (row c1 c2 c' : conn.Conn Bf Rn) (now1 : U64) (inc : Inc Msg)
    (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (seg : arrive.Seg) (segSpec : TcpProtoSpec.Segment) (rs : ReceiveState) (offers : Bool) : Prop where
  h2g : TwPre2GHyp row inc seg segSpec
  hB : 4294967296 ≤ row.recv.next.val
  hrx_lim : row.recv.next.val < seq.LIMIT.val
  huna_lim : row.send.una.val < seq.LIMIT.val
  hW_le : row.recv.edge.val - row.recv.next.val ≤ 1073741824
  hnxt_edge : row.recv.next.val ≤ row.recv.edge.val
  hmaxw_le : row.send.max_window.val ≤ 1073725440
  hsh_snd : row.agreed.send_shift.val ≤ 14
  hch_le0 : row.challenge.count.val ≤ row.settings.challenge_limit.val
  huna_max : row.send.una = row.send.max
  hiss_lo : seq.CYCLE.val ≤ row.send.iss.val
  hiss_una : row.send.iss.val ≤ row.send.una.val
  hiss_lt_una : row.send.iss.val < row.send.una.val
  htext_le : seg.text.val ≤ 65535
  hph_sync : phase inc.agreed inc.proto = .synchronized
  htw_proto : timeWait inc.agreed inc.proto = true
  hnow1_lt_far : now1.val < seq.FAR.val
  hinv_sync : ∀ (rb : Usize) (k : Std.Array U8 32#usize),
    match TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb deviceMtu k) inc.agreed inc.proto with
    | none => row.incarnation.recv_cold.invalid_ack_at = seq.FAR
    | some t => row.incarnation.recv_cold.invalid_ack_at.val = t
  hpf_eq : peerFinSeq inc.agreed inc.proto = some (UInt32.ofNat row.recv.next.val - 1)
  hsnd_iss : (sndState inc.agreed inc.proto).iss = some (UInt32.ofNat row.send.iss.val)
  hsnd_una : (sndState inc.agreed inc.proto).una = UInt32.ofNat row.send.una.val
  hsnd_nxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat row.send.max.val
  hsnd_mw : (sndState inc.agreed inc.proto).maxWnd = row.send.max_window.val
  hreach : ackReach (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed inc.proto =
    row.send.una.val - TcpEffect.ackLow row
  huna_nxt_p : (sndState inc.agreed inc.proto).una = (sndState inc.agreed inc.proto).nxt
  hsnd_sh_eq : sndShiftNow inc.agreed inc.proto = inc.agreed.sndShift
  hag_snd : inc.agreed.sndShift = row.agreed.send_shift.val
  hseq_s : segSpec.header.seq = UInt32.ofNat seg.seq.val
  hack_s : segSpec.header.ack = UInt32.ofNat seg.ack.val
  hwin_s : segSpec.header.window = UInt16.ofNat seg.window.val
  htxt_s : seg.text.val = segSpec.data.length
  hfl_fin : segSpec.header.flags.fin = ((seg.flags &&& arrive.FIN) != 0#u8)
  hfl_syn : segSpec.header.flags.syn = ((seg.flags &&& arrive.SYN) != 0#u8)
  hfl_rst : segSpec.header.flags.rst = ((seg.flags &&& arrive.RST) != 0#u8)
  hfl_ack : segSpec.header.flags.ack = ((seg.flags &&& arrive.ACK) != 0#u8)
  hfl_cwr : segSpec.header.flags.cwr = ((seg.flags &&& arrive.CWR) != 0#u8)
  hsegLen_eq : segSpec.segLen =
    seg.text.val + (if ((seg.flags &&& arrive.SYN) != 0#u8) then 1 else 0) +
      (if ((seg.flags &&& arrive.FIN) != 0#u8) then 1 else 0)
  hc1_st : c1.state = conn.State.TimeWait
  hc1_rfin : c1.recv.fin = true
  hc1_fin : ∃ at', c1.send.fin = conn.Fin.Sent at'
  hc1_rxl : c1.recv.next.val < seq.LIMIT.val
  hc1_una : c1.send.una.val < seq.LIMIT.val
  hc1_sh : c1.agreed.send_shift.val ≤ 14
  hc1_pres : TwPreserved row c1 now1
  hc1_step : TwLiveStep row c1 now1
  hc1_idle : c1.timers.idle = seq.FAR ∧ c1.keep_alive_at = seq.FAR ∧
    c1.user_timeout_at = seq.FAR ∧
    (c1.keep_alive_owed = conn.KeepAlive.No ∨ c1.keep_alive_owed = row.keep_alive_owed)
  hc1_def : (c1.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val)
  hc1_reset : c1.reset = conn.Reset.None
  hc1_sound : ColdMaskSound c1
  hc1_times : c1.keep_alive_from.val ≤ now1.val ∧
    c1.retrans.retry_since.val ≤ now1.val ∧ c1.last_heard.val ≤ now1.val
  hrs : receiveState inc.agreed inc.proto = some rs
  hrs_fd : rs.finDone = true
  hAg0 : AgreedOk (netSwap (TcpSegmentRfc.netOf net)).version
    (tcpLocalConfigOf config.receive_bytes deviceMtu key).rcvShiftWanted inc.proto inc.agreed
  hecn_ece0 : row.agreed.ecn = conn.Ecn.On → eceOn inc.proto = true → row.ecn.ece_owed = true
  hce_f : c' = c2
  hseg_isSyn_f : ((seg.flags &&& arrive.SYN) != 0#u8) = false → segSpec.isSyn = false
  hseg_isInitSyn_f : ((seg.flags &&& arrive.SYN) != 0#u8) = false → segSpec.isInitialSyn = false
  hts_las_sync : row.agreed.stamps = conn.Stamps.On →
    ∀ tc0, tsState inc.agreed inc.proto = some tc0 →
      row.last_ack_sent.val ≤ row.recv.next.val ∧
      row.recv.edge.val - row.last_ack_sent.val ≤ 1073741824
  hpaws_rxEff : ∀ act,
    (rxEffect inc.agreed (tsState inc.agreed inc.proto) inc.proto
      (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers act)).1 = twVerdW row c1 seg segSpec ∧
    (row.agreed.stamps = conn.Stamps.On →
      ∀ tc, tsState inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers act)]) = some tc →
        match seg.stamps with
        | none =>
          tc.st.tsRecent = UInt32.ofNat row.ts_recent.val ∧
          tc.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧
          tc.lastRecordMs = row.recv_cold.ts_recent_at.val ∧
          (tc.st.tsRecentValid = false → tsIdleLimitMs < now1.val - row.recv_cold.ts_recent_at.val)
        | some (v, _) =>
          if ((seg.flags &&& arrive.RST) != 0#u8) = false ∧ act = .process ∧
              segSpec.header.flags.ack = true ∧
              twInWin row segSpec = true ∧
              le32 (UInt32.ofNat seg.seq.val) (UInt32.ofNat row.last_ack_sent.val) = true ∧
              (le32 (UInt32.ofNat row.ts_recent.val) (UInt32.ofNat v.val) = true ∨
                tsIdleLimitMs < now1.val - row.recv_cold.ts_recent_at.val)
          then
            tc.st.tsRecent = UInt32.ofNat v.val ∧
            tc.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧
            tc.lastRecordMs = now1.val ∧
            tc.st.tsRecentValid = true
          else
            tc.st.tsRecent = UInt32.ofNat row.ts_recent.val ∧
            tc.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧
            tc.lastRecordMs = row.recv_cold.ts_recent_at.val ∧
            (tc.st.tsRecentValid = false → tsIdleLimitMs < now1.val - row.recv_cold.ts_recent_at.val))
  hmk_recvOk : ∀ act,
    (segSpec.isSyn = false ∨ act ≠ .process) →
    (act = .process → segSpec.header.flags.rst = false) →
    ActionOk (netSwap (TcpSegmentRfc.netOf net)) (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed inc.proto
      (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers act) →
    RecvOk (netSwap (TcpSegmentRfc.netOf net)) (tcpLocalConfigOf config.receive_bytes deviceMtu key)
      inc.agreed inc.proto (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers act)
  hrst_echo_acc : ∀ act,
    rstEchoAccepted (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed inc.proto
      (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers act) = true
  hmw_non_proc : ∀ act, act ≠ .process →
    (sndState inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers act)])).maxWnd =
      row.send.max_window.val
  hece_non_proc : ∀ act, act ≠ .process →
    (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers act).d.ceHonored = false → row.agreed.ecn = conn.Ecn.On → 
    eceOn (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers act)]) = true →
    row.ecn.ece_owed = true
  hfinish_stay : ∀ act,
    (act = .dropSilent ∨ act = .replyAck ∨ act = .process) →
    (segSpec.isSyn = false ∨ act ≠ .process) →
    (act = .process → segSpec.header.flags.rst = false) →
    ActionOk (netSwap (TcpSegmentRfc.netOf net)) (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed inc.proto
      (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers act) →
    TwStayPre deviceMtu row c2 now1 inc (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers act) →
    (act = .process → (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers act).d.ceHonored = true →
      c2.ecn.ece_owed = true) →
    TwBranchResult deviceMtu config key row c1 c' now1 inc dg net bytes segSpec offers
  hmk_stay : ∀ (act : RxAction) (_ : TwCoreEq c1 c2)
    (_ : c2.send.max_window.val = (sndState inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers act)])).maxWnd)
    (_ : c2.send.max_window.val ≤ 1073725440)
    (_ : c2.challenge.count.val ≤ c2.settings.challenge_limit.val)
    (_ : c2.ecn.ece_owed = c1.ecn.ece_owed)
    (_ : (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers act).d.ceHonored = false → row.agreed.ecn = conn.Ecn.On → 
      eceOn (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers act)]) = true → c2.ecn.ece_owed = true)
    (_ : c2.agreed.stamps = conn.Stamps.On →
      ∀ tc, tsState inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers act)]) = some tc →
        tc.st.tsRecent = UInt32.ofNat c2.ts_recent.val ∧
        tc.st.lastAckSent = UInt32.ofNat c2.last_ack_sent.val ∧
        tc.lastRecordMs = c2.recv_cold.ts_recent_at.val ∧
        (tc.st.tsRecentValid = false → TcpProtoSpec.tsIdleLimitMs < c2.now.val - c2.recv_cold.ts_recent_at.val))
    (_ : c1.owes = true → c2.owes = true)
    (_ : owedReplies inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers act)]) ≠ [] →
      (owedReplies inc.agreed inc.proto ≠ [] → RowReadyOrDeferred row) →
      RowReadyOrDeferred c2)
    (_ : c1.ack_owed = true → c2.ack_owed = true)
    (_ : c2.timers.retransmit = c1.timers.retransmit ∨ c2.timers.retransmit = seq.FAR)
    (_ : c2.timers.ack = c1.timers.ack ∨ (c2.timers.ack = seq.FAR ∧ c2.ack_owed = true ∧ c2.owes = true))
    (_ : c2.timers.persist = c1.timers.persist ∨ c2.timers.persist = seq.FAR)
    (_ : c2.timers.time_wait.val = min (twAnchor inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers act)]) + 2 * mslMs) seq.FAR.val ∧
      c2.incarnation.tw_at_far = decide (twAnchor inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers act)]) + 2 * mslMs = seq.FAR.val))
    (_ : c2.timers.idle = seq.FAR ∧ c2.keep_alive_at = seq.FAR ∧ c2.user_timeout_at = seq.FAR)
    (_ : c2.timers.wake.val =
      min c2.timers.retransmit.val (min c2.timers.ack.val
        (min c2.timers.time_wait.val (min c2.timers.persist.val c2.timers.idle.val))))
    (_ : act ≠ .process) (_ : act = .replyAck → c2.ack_owed = true)
    (_ : TwChallengeWrite deviceMtu row c2 now1 inc (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers act))
    (_ : ∀ (rb : Usize) (k : Std.Array U8 32#usize),
      match TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb deviceMtu k) inc.agreed
          (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers act)]) with
      | none => c2.incarnation.recv_cold.invalid_ack_at = seq.FAR
      | some t => c2.incarnation.recv_cold.invalid_ack_at.val = t),
    TwStayPre deviceMtu row c2 now1 inc (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers act)
  hts_unchanged : ∀ act, act ≠ .process →
    row.agreed.stamps = conn.Stamps.On →
    ∀ tc, tsState inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers act)]) = some tc →
      tc.st.tsRecent = UInt32.ofNat row.ts_recent.val ∧
      tc.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧
      tc.lastRecordMs = row.recv_cold.ts_recent_at.val ∧
      (tc.st.tsRecentValid = false → TcpProtoSpec.tsIdleLimitMs < now1.val - row.recv_cold.ts_recent_at.val)
  howed_of_owes_true : ∀ (act : RxAction), c2.owes = true →
    owedReplies inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers act)]) ≠ [] →
    (owedReplies inc.agreed inc.proto ≠ [] → RowReadyOrDeferred row) →
    RowReadyOrDeferred c2
  howed_of_dropSilent : (row.owes = true → c2.owes = true) →
    (c2.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val) →
    owedReplies inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers .dropSilent)]) ≠ [] →
    (owedReplies inc.agreed inc.proto ≠ [] → RowReadyOrDeferred row) →
    RowReadyOrDeferred c2
  htw_unchanged : ∀ act, (segSpec.isSyn = false ∨ act ≠ .process) →
    restartsTimeWait inc.agreed inc.proto (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers act) = false →
    c1.timers.time_wait.val = min (twAnchor inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers act)]) + 2 * mslMs) seq.FAR.val ∧
    c1.incarnation.tw_at_far = decide (twAnchor inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers act)]) + 2 * mslMs = seq.FAR.val)
  htw_restarted : ∀ act (tm : conn.Timers), (segSpec.isSyn = false ∨ act ≠ .process) →
    restartsTimeWait inc.agreed inc.proto (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers act) = true →
    tm.retransmit = seq.FAR → tm.ack = seq.FAR → tm.persist = seq.FAR → tm.idle = seq.FAR →
    tm.time_wait.val = min (now1.val + 2 * mslMs) seq.FAR.val → tm.wake = tm.time_wait →
    (tm.time_wait.val = min (twAnchor inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers act)]) + 2 * mslMs) seq.FAR.val ∧
     decide (now1.val + 2 * mslMs = seq.FAR.val) =
       decide (twAnchor inc.agreed (inc.proto ++ [.received (twMkRx row c1 now1 inc dg net bytes seg segSpec rs offers act)]) + 2 * mslMs = seq.FAR.val)) ∧
    tm.wake.val = min tm.retransmit.val (min tm.ack.val (min tm.time_wait.val (min tm.persist.val tm.idle.val)))

end TcpLayerTopCloseArriveTwClassify
