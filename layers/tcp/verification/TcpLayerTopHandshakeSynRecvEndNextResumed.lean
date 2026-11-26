import TcpLayerTopHandshakeSynRecvResumed
import TcpLayerTopHandshakeSynSentSpecs

/-! # A SYN-RECEIVED reopened from TIME-WAIT back to TIME-WAIT: the TIME-WAIT row

RFC 9293 §3.6.1 (MAY-2, condition (2)) and RFC 6191: the reopened connection
is reset (or takes an in-window SYN) and the row goes back to the TIME-WAIT
it was reopened from. `arrive.Conn.restore_time_wait` puts the saved
TIME-WAIT state back; `restoredRow` is that row (`restore_time_wait_spec`).
The record's next log is `resumedNext`: the TIME-WAIT log without the SYN that
reopened it.

* `SavedTw`: what `RowsInv.reopen_saved_sync` keeps of the TIME-WAIT log and
  the saved state (its body, read at one slot).
* `restoredRow_match`: the TIME-WAIT row matches the resumed log
  (`RowMatchesInc`).

It takes as hypotheses the facts the invariant and the Rust do not give yet
(board, Worker 2, 18:05 and 18:27): the TIME-WAIT log's phase and SYN
acknowledged, no reply owed, its sent bytes fixed after `row.now`, the saved
MSS bound, its SYNs' window scale, and of the row the Karn sample off, the
unacknowledged count, the keep-alive state and (v2.1) `last_send`.
-/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopHandshakeSynRecvToListen TcpLayerTopHandshakeSynRecvResumed

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvEndNextResumed

/-- `RowsInv.reopen_saved_sync`'s facts about the TIME-WAIT log `prev` before
the reopened log `inc` and the state the row saved, as the field states them. -/
def SavedTw {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)
    (row : conn.Conn Bf Rn) (inc prev : Inc Msg) : Prop :=
      let pProto := prev.proto.dropLast
      let pTr := entries prev.log.dropLast
      let sv := row.reopen.saved
      prev.pair = inc.pair ∧
      TcpProtoSpec.timeWait prev.agreed pProto = true ∧
      TcpProtoSpec.ended pProto = false ∧
      TcpProtoSpec.awaitingRstClose pProto = false ∧
      TcpProtoSpec.pendingAbort prev.agreed pProto = false ∧
      pTr.any TcpProtoSpec.Entry.abortCall = false ∧
      TcpProtoSpec.owedReplies prev.agreed pProto = [] ∧
      TcpProtoSpec.NoPendingEndpointObligations tcpEndpointConfig prev.agreed
        pTr prev.start.isReopened ∧
      TcpProtoSpec.connectionLive prev.agreed pTr prev.start.isReopened = true ∧
      (∃ net, network prev.pair = some net ∧
        EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
          prev.agreed pTr prev.start.isReopened) ∧
      TcpProtoSpec.closing prev.agreed pProto = false ∧
      TcpProtoSpec.lastAck prev.agreed pProto = false ∧
      TcpProtoSpec.ourFinAcked prev.agreed pProto = true ∧
      pTr.any TcpProtoSpec.Entry.closeCall = true ∧
      (∃ at' : U64, sv.send_fin = conn.Fin.Sent at' ∧
        ourFinSeq pProto = some (UInt32.ofNat at'.val) ∧
        at'.val < sv.send_max.val) ∧
      row.reopen.prev_max = sv.send_max ∧
      seq.CYCLE.val ≤ sv.send_iss.val ∧
      sv.send_iss.val < sv.send_max.val ∧
      sv.send_max.val < seq.LIMIT.val ∧
      sv.send_max_window.val ≤ 1073725440 ∧
      sv.send_window.val ≤ 1073741824 ∧
      (TcpProtoSpec.sndState prev.agreed pProto).iss = some (UInt32.ofNat sv.send_iss.val) ∧
      (TcpProtoSpec.sndState prev.agreed pProto).una = UInt32.ofNat sv.send_max.val ∧
      (TcpProtoSpec.sndState prev.agreed pProto).nxt = UInt32.ofNat sv.send_max.val ∧
      (TcpProtoSpec.sndState prev.agreed pProto).maxWnd = sv.send_max_window.val ∧
      seq.CYCLE.val ≤ sv.recv_irs.val ∧
      sv.recv_irs.val < sv.recv_next.val ∧
      sv.recv_next.val ≤ sv.recv_edge.val ∧
      sv.recv_edge.val - sv.recv_next.val ≤ 1073741824 ∧
      sv.recv_edge.val - sv.recv_next.val ≤ 65535 * 2 ^ sv.agreed.receive_shift.val ∧
      sv.recv_edge.val - sv.recv_next.val ≤ ((bufLaw laws).view row.recv.buffer.storage).length ∧
      sv.recv_edge.val < seq.LIMIT.val - 1 ∧
      sv.recv_next.val - 1 = sv.recv_irs.val + 1 + rcvdData prev.agreed pProto ∧
      (receivedStream pTr).length = rcvdData prev.agreed pProto ∧
      (sendStream pTr).length = sv.send_max.val - (sv.send_iss.val + 1) - 1 ∧
      TcpProtoSpec.written pTr = TcpProtoSpec.sentNew prev.agreed pTr ∧
      (∃ rs, TcpProtoSpec.receiveState prev.agreed pProto = some rs ∧
        rs.next = UInt32.ofNat sv.recv_next.val ∧
        rs.finDone = true ∧
        rs.queued = [] ∧
        (peerFinSeq prev.agreed pProto).isSome = true ∧
        (∀ w ∈ sentAcks prev.agreed pProto, ∀ y,
          le32 (UInt32.ofNat sv.recv_next.val) y = true →
          inRange32 w.1 w.2 y = true →
          inRange32 (UInt32.ofNat sv.recv_next.val) (sv.recv_edge.val - sv.recv_next.val) y = true) ∧
        (∀ sa ∈ TcpProtoSpec.sentAcks prev.agreed pProto, ∀ w,
          TcpProtoSpec.remainingWindow (UInt32.ofNat sv.recv_next.val) sa = some w →
          w.1 = UInt32.ofNat sv.recv_next.val ∧ w.2 ≤ sv.recv_edge.val - sv.recv_next.val)) ∧
      (if sv.has_rx_ack_window then some (UInt16.ofNat sv.last_rx_ack_window.val) else none) =
        ((rxs pProto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)).getLast?.map
          (·.seg.header.window) ∧
      sv.time_wait_at.val =
        min (TcpProtoSpec.twAnchor prev.agreed pProto + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
      sv.tw_at_far =
        decide (TcpProtoSpec.twAnchor prev.agreed pProto + 2 * TcpProtoSpec.mslMs = seq.FAR.val) ∧
      (sv.agreed.stamps = conn.Stamps.On →
        (TcpProtoSpec.tsState prev.agreed pProto).isSome = true ∧
        sv.send_cold.ts_bytes.val < 2147483648 ∧
        sv.send_cold.ts_bytes_at.val ≤ row.now.val ∧
        (∀ t, bytesSent pProto t - (if t = 0 then 0 else bytesSent pProto (t - 1)) < 2147483648) ∧
        (bytesSent pProto sv.send_cold.ts_bytes_at.val -
          (if sv.send_cold.ts_bytes_at.val = 0 then 0
            else bytesSent pProto (sv.send_cold.ts_bytes_at.val - 1)) ≤
          sv.send_cold.ts_bytes.val) ∧
        (∀ t, sv.send_cold.ts_bytes_at.val < t →
          bytesSent pProto t = (if t = 0 then 0 else bytesSent pProto (t - 1))) ∧
        (∀ tc, TcpProtoSpec.tsState prev.agreed pProto = some tc →
          tc.st.tsRecent = UInt32.ofNat sv.ts_recent.val ∧
          tc.st.lastAckSent = UInt32.ofNat sv.last_ack_sent.val ∧
          tc.lastRecordMs = sv.ts_recent_at.val ∧
          (tc.st.tsRecentValid = false →
            TcpProtoSpec.tsIdleLimitMs < row.now.val - sv.ts_recent_at.val) ∧
          sv.last_ack_sent.val ≤ sv.recv_next.val ∧
          sv.recv_edge.val - sv.last_ack_sent.val ≤ 1073741824)) ∧
      sv.agreed.send_mss.val ≤
        min prev.agreed.sendMss (match row.ends.network with | .V4 _ _ => 1460 | .V6 _ _ => 1220) -
          (match sv.agreed.stamps with | .On => 12 | .Off => 0) ∧
      prev.agreed.rcvShift = sv.agreed.receive_shift.val ∧
      prev.agreed.sndShift = sv.agreed.send_shift.val ∧
      prev.agreed.tsOk = (match sv.agreed.stamps with | .On => true | .Off => false) ∧
      prev.agreed.pawsEnabled = true ∧
      (sv.agreed.scaling = conn.Scaling.On ↔
        (TcpProtoSpec.peerSyns pProto).any (fun s => !s.wsValues.isEmpty) = true) ∧
      (TcpProtoSpec.established prev.agreed pProto = true →
        TcpProtoSpec.crossingSyns pProto = true →
        TcpProtoSpec.crossingOptionsSettled pProto = true) ∧
      (∃ c, congestionNow pTr = some c ∧
        c.cwnd = sv.cc_state.cwnd.val ∧
        c.ssthresh = sv.cc_state.ssthresh.val ∧
        c.smss = sv.cc_state.mss.val) ∧
      CongestionWf sv.cc_state (congestion.Cubic.INITIAL) ∧
      sv.agreed.send_mss.val ≤ sv.cc_state.mss.val ∧
      sv.cc_state.mss.val ≤
        min prev.agreed.sendMss (match row.ends.network with | .V4 _ _ => 1460 | .V6 _ _ => 1220) -
          (match sv.agreed.stamps with | .On => 12 | .Off => 0) ∧
      (sv.cc_state.duplicate_acks.val ≥ 3 ↔ dupAcks prev.agreed pTr ≥ 3) ∧
      (sv.cc_state.duplicate_acks.val < 3 → sv.cc_state.duplicate_acks.val = dupAcks prev.agreed pTr) ∧
      (sv.cc_state.recovery = .Fast ↔
        (inRecovery prev.agreed pTr = true ∨ (lossEpisode prev.agreed pTr).1.isSome = true)) ∧
      (inRecovery prev.agreed pTr = true → (lossEpisode prev.agreed pTr).1.isSome = true) ∧
      (∀ ep, (lossEpisode prev.agreed pTr).1 = some ep →
        ep.recover = UInt32.ofNat (sv.cc_state.recover.val + 1) ∧
        ep.flight = sv.send_cold.loss_flight.val ∧
        sv.send_max.val ≤ sv.cc_state.recover.val + 1 ∧
        sv.cc_state.recover.val + 1 ≤ sv.send_max.val ∧
        sv.send_cold.ep_seg_budget.val ≤ max (ep.segments / 2) 1 ∧
        sv.send_cold.ep_seg_sent.val ≤ sv.send_cold.ep_seg_budget.val ∧
        sv.send_max.val ≤ sv.send_cold.ep_round_end.val ∧
        sv.send_cold.ep_round_end.val ≤ sv.send_max.val ∧
        ∀ i s n, i < pTr.length →
          pTr[i]? = some (.sent s n) →
          streamSend prev.agreed (proj (pTr.take i)) s.seg = true →
          (lossEpisode prev.agreed (pTr.take i)).1 = some ep →
          (∃ y : Nat, sv.send_max.val ≤ y ∧ y < sv.send_max.val ∧
            occupies s.seg (UInt32.ofNat y) = true) →
          (((List.range pTr.length).filter fun k =>
            decide (i ≤ k) &&
            (match pTr[k]? with
             | some (.sent z _) =>
                 streamSend prev.agreed (proj (pTr.take k)) z.seg &&
                 decide (0 < z.seg.segLen) &&
                 (lossEpisode prev.agreed (pTr.take k)).1.isSome
             | _ => false)).length) ≤ sv.send_cold.ep_seg_sent.val) ∧
      ((rtoRecoveryPoint prev.agreed pTr ≠ none →
          sv.send_max.val ≤ sv.cc_state.recover.val + 1) ∧
        (∀ rp, rtoRecoveryPoint prev.agreed pTr = some rp →
          rp = UInt32.ofNat (sv.cc_state.recover.val + 1) ∧
          sv.cc_state.recover.val + 1 ≤ sv.send_max.val)) ∧
      (sv.send_cold.prev_loss_end = 0#u64 ∧ (lossEpisode prev.agreed pTr).2 = none ∨
        ∃ w, (lossEpisode prev.agreed pTr).2 = some w ∧ sv.send_cold.prev_loss_end ≠ 0#u64 ∧
          UInt32.ofNat sv.send_cold.prev_loss_start.val = w.start ∧
          UInt32.ofNat sv.send_cold.prev_loss_end.val = w.windowEnd ∧
          sv.send_cold.prev_loss_start.val < sv.send_cold.prev_loss_end.val ∧
          sv.send_max.val < sv.send_cold.prev_loss_end.val ∧
          sv.send_cold.prev_loss_end.val - sv.send_cold.prev_loss_start.val < 2147483648 ∧
          sv.send_cold.prev_loss_start.val - sv.send_max.val < 2147483648) ∧
      (ectEver pProto = true → sv.agreed.ecn = .On) ∧
      (ecnMayMark pProto = true → sv.agreed.ecn = .On) ∧
      (ecnRequired pProto = true → sv.agreed.ecn = .On) ∧
      (eceOn pProto = true ↔ sv.ecn.ece_owed = true) ∧
      (cwrPending prev.agreed pProto = true → sv.ecn.cwr_owed = true) ∧
      (sv.ecn.cwr_owed = true → ectEver pProto = true → cwrPending prev.agreed pProto = true) ∧
      (sv.send_max.val ≤ sv.ecn.reduced_until.val → reducedThisWindow prev.agreed pTr = true) ∧
      (match urgentEndOffset pTr with
       | none => sv.send_cold.urgent_active = false
       | some off =>
           sv.send_cold.urgent.val = sv.send_iss.val + 1 + off ∧
           (sv.send_cold.urgent_active = true ↔ ackedStreamOffset prev.agreed pProto < off)) ∧
      ((sv.send_window = 0#u64 ∧ sv.probe_answered = conn.Answered.Yes) ↔
        probesAnswered prev.agreed pProto = true) ∧
      (RttProofs.tcp sv.rtt).Bounded ∧
      1000 ≤ sv.rtt.rto.val ∧ sv.rtt.rto.val ≤ 60000 ∧
      (rtoAfter tcpEndpointConfig.rto prev.agreed pTr).rto ≤ (sv.rtt.rto.val : Rat) ∧
      sv.rtt.short_syn_timeout = (rtoAfter tcpEndpointConfig.rto prev.agreed pTr).shortSyn ∧
      TcpProtoSpec.nagleOn tcpEndpointConfig pTr =
        (match sv.nagle with | .On => true | .Off => false) ∧
      TcpProtoSpec.cubicOn pTr =
        (match sv.algorithm with | .Cubic => true | .Reno => false) ∧
      TcpProtoSpec.r2AboveR1 tcpEndpointConfig.r1 (TcpProtoSpec.r2Now tcpEndpointConfig pTr) =
        (if sv.r2_ms = seq.FAR then none else some (.elapsed sv.r2_ms.val)) ∧
      (sv.r2_ms = seq.FAR ∨ 3000 < sv.r2_ms.val) ∧
      TcpProtoSpec.userTimeoutNow pTr =
        (if sv.user_timeout_ms = seq.FAR then none else some sv.user_timeout_ms.val) ∧
      (TcpProtoSpec.keepAliveNow tcpEndpointConfig pTr).1 =
        (sv.keep_alive_ms != seq.FAR) ∧
      (sv.keep_alive_ms ≠ seq.FAR →
        (TcpProtoSpec.keepAliveNow tcpEndpointConfig pTr).2 = sv.keep_alive_ms.val) ∧
      TcpProtoSpec.reportsOn tcpEndpointConfig pTr =
        (match sv.reports_enabled with | .On => true | .Off => false) ∧
      TcpProtoSpec.diffservNow tcpEndpointConfig pTr = sv.tos.val / 4 ∧
      TcpProtoSpec.ttlNow tcpEndpointConfig pTr =
        (match sv.hop_limit with | none => tcpEndpointConfig.ttl | some v => v.val) ∧
      TcpProtoSpec.openedPassively pTr =
        (match sv.opened with | .Passive => true | .Active => false) ∧
      (let net := match row.ends.network with
        | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
        | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv
       sv.send_cold.ts_offset.val =
        (tcpTsOffset key net (UInt16.ofNat row.ends.local_port.val)
          (UInt16.ofNat row.ends.remote_port.val)) % 4294967296) ∧
      sv.agreed.receive_shift.val =
        (match sv.agreed.scaling with
         | .On => tcpShiftFor config.receive_bytes.val
         | .Off => 0) ∧
      TcpProtoSpec.phase prev.agreed pProto = .synchronized ∧
      (TcpProtoSpec.sndState prev.agreed pProto).synAcked = true ∧
      (∀ idx rx, pProto[idx]? = some (.received rx) →
        TcpProtoSpec.needsAck prev.agreed (pProto.take idx) rx = true →
        ∃ k tx, idx < k ∧ pProto[k]? = some (.sent tx) ∧
          TcpProtoSpec.acksRx prev.agreed (pProto.take idx) rx tx = true) ∧
      (∀ t, row.now.val ≤ t → bytesSent pProto t = bytesSent pProto row.now.val) ∧
      sv.agreed.receive_mss.val + 20 ≤ 1480 ∧
      sv.agreed.send_shift.val ≤ 14 ∧
      sv.agreed.receive_shift.val ≤ 14 ∧
      (sv.keep_alive_ms = seq.FAR ∨
        (1 ≤ sv.keep_alive_ms.val ∧ sv.keep_alive_ms.val ≤ seq.FAR.val / 4)) ∧
      (sv.user_timeout_ms = seq.FAR ∨
        (1 ≤ sv.user_timeout_ms.val ∧ sv.user_timeout_ms.val ≤ seq.FAR.val / 4)) ∧
      (TcpProtoSpec.crossingSyns pProto = false →
        (∀ s1 ∈ TcpProtoSpec.ourSyns pProto, ∀ s2 ∈ TcpProtoSpec.ourSyns pProto,
          s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
        (∀ s1 ∈ TcpProtoSpec.peerSyns pProto, ∀ s2 ∈ TcpProtoSpec.peerSyns pProto,
          s1.wsValues.isEmpty = s2.wsValues.isEmpty)) ∧
      (∀ e ∈ pProto, ∀ t n,
        (e = .pathMtuReduced t n ∨ e = .pathMtuConfirmed t n) →
          TcpProtoSpec.fixedHeaderLen + 12 ≤ n)

theorem savedTw_of_rowsInv {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hRows : RowsInv mem laws config key s cs l) {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hact : ActiveRowInc mem laws s cs l i row inc) (hftw : row.reopen.from_tw = true) :
    row.state = .SynReceived ∧ row.reopen.saved.active = true ∧ inc.start = .reopened ∧
    ∃ pre prev, cs (slotRecordId i row) = pre ++ [prev, inc] ∧ SavedTw laws config key row inc prev :=
  hRows.reopen_saved_sync i row inc hact hftw

/-- The row `arrive.Conn.restore_time_wait` makes (`restore_time_wait_spec`). -/
def restoredRow {Bf Rn : Type} (row : conn.Conn Bf Rn) (tws : conn.TimeWaitSaved) (mask : U8)
    (wake_t : U64) : conn.Conn Bf Rn :=
  let sv := row.reopen.saved
  { row with
    state := conn.State.TimeWait,
    ack_owed := false,
    changed := true,
    cold_mask := mask,
    nagle := sv.nagle,
    idle := if (sv.keep_alive_ms &&& sv.user_timeout_ms) = seq.FAR
      then conn.Idle.Off else conn.Idle.On,
    ts_recent := sv.ts_recent,
    has_rx_ack_window := sv.has_rx_ack_window,
    last_rx_ack_window := sv.last_rx_ack_window,
    last_ack_sent := sv.last_ack_sent,
    agreed := sv.agreed,
    timers := { conn.Timers.NONE with time_wait := sv.time_wait_at, wake := wake_t },
    send := {
      iss := sv.send_iss,
      una := sv.send_max,
      next := sv.send_max,
      max := sv.send_max,
      window := sv.send_window,
      wl1 := sv.send_wl1,
      wl2 := sv.send_wl2,
      max_window := sv.send_max_window,
      buffer := { row.send.buffer with start := 0#usize, len := 0#usize },
      fin := sv.send_fin },
    recv := { row.recv with
      next := sv.recv_next,
      edge := sv.recv_edge,
      buffer := { row.recv.buffer with start := 0#usize, len := 0#usize },
      irs := sv.recv_irs,
      urgent := sv.recv_urgent,
      fin := true,
      unacknowledged := 0#u8,
      early := { row.recv.early with len := 0#usize } },
    congestion := sv.cc_state,
    rtt := sv.rtt,
    opened := sv.opened,
    probe_answered := sv.probe_answered,
    keep_alive_ms := sv.keep_alive_ms,
    user_timeout_ms := sv.user_timeout_ms,
    keep_alive_at := seq.FAR,
    user_timeout_at := seq.FAR,
    keep_alive_owed := conn.KeepAlive.No,
    probes_unanswered := 0#u8,
    last_heard := row.now,
    keep_alive_from := row.now,
    sacked := { row.sacked with len := 0#usize },
    retrans := { row.retrans with r2_ms := sv.r2_ms },
    karn := conn.KarnRtt.OFF,
    tos := sv.tos,
    hop_limit := sv.hop_limit,
    reports := { row.reports with enabled := sv.reports_enabled },
    reopen := { row.reopen with saved := tws, from_tw := false, tw_at_far := sv.tw_at_far },
    ecn := sv.ecn,
    send_cold := sv.send_cold,
    recv_cold := { row.recv_cold with ts_recent_at := sv.ts_recent_at },
    cc := { row.cc with algorithm := sv.algorithm } }

/-- The actual restoration copies the saved estimator back into the row. -/
theorem restore_time_wait_rtt {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row restored : conn.Conn B E)
    (run : arrive.Conn.restore_time_wait bR bM eR eM row = Result.ok restored) :
    restored.rtt = row.reopen.saved.rtt := by
  obtain ⟨mask, saved, _, actual, _, _, _⟩ :=
    TcpLayerTopHandshakeSynSentSpecs.restore_time_wait_spec bR bM eR eM row
  have same := TcpLayerArrive.ok_inj (actual.symm.trans run)
  exact (congrArg (fun c : conn.Conn B E => c.rtt) same).symm

/-- Saved estimator evidence belongs to the previous TIME-WAIT prefix and
returns with that exact prefix when the reopened incarnation is abandoned. -/
theorem restore_time_wait_estimate_containment {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row restored : conn.Conn B E) (prev inc : Inc Msg)
    (run : arrive.Conn.restore_time_wait bR bM eR eM row = Result.ok restored)
    (saved : RttSpec.Precision.ContainsEstimate (RttProofs.tcp row.reopen.saved.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto prev.agreed (entries prev.log.dropLast)).estimate) :
    RttSpec.Precision.ContainsEstimate (RttProofs.tcp restored.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto (resumedNext prev inc).agreed
        (entries (resumedNext prev inc).log)).estimate := by
  have owner : entries (resumedNext prev inc).log = entries prev.log.dropLast := by
    change entries (prev.log.dropLast ++ []) = _
    rw [List.append_nil]
  rw [restore_time_wait_rtt bR bM eR eM row restored run, owner]
  exact saved

#print axioms restore_time_wait_rtt
#print axioms restore_time_wait_estimate_containment

theorem if_getLast_iff {α β : Type} (b : Bool) (v : β) (L : List α) (f : α → β)
    (h : (if b then some v else none) = L.getLast?.map f) :
    (b = true ↔ L.isEmpty = false) ∧ (∀ r, L.getLast? = some r → v = f r) := by
  cases b <;> cases hL : L.getLast? <;> simp_all [List.getLast?_eq_none_iff]
  · intro hnil; rw [hnil] at hL; simp at hL

/-- A log in `Phase.synchronized` has the peer's SYN. -/
theorem peerSyn_isSome_of_synchronized (a : Agreed) (p : List Event)
    (h : phase a p = .synchronized) : (peerSyn p).isSome = true := by
  unfold phase at h
  cases hps : (peerSyn p).isSome with
  | true => rfl
  | false => simp [hps, established] at h; split at h <;> cases h

/-- The TIME-WAIT row matches the resumed log. -/
theorem restoredRow_match {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc prev : Inc Msg}
    (tws : conn.TimeWaitSaved) (mask : U8) (w : U64)
    (hsv : SavedTw laws config key row inc prev)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc)
    (hst : row.state = .SynReceived)
    (hr1 : row.retrans.r1_ms.val = 3000)
    (y : Rx) (my : RecvMore) (hlast : prev.log.getLast? = some (.entry (.received y my)))
    (hnames : nm ∈ names (toHostLog l'))
    -- The TIME-WAIT log's path MTU events (`RowMatchesInc.path_room` of the row
    -- before the reopening SYN; v2.2 `reopen_saved_sync` does not carry it yet).
    (hpath : ∀ e ∈ prev.proto.dropLast, ∀ t n,
      (e = .pathMtuReduced t n ∨ e = .pathMtuConfirmed t n) → TcpProtoSpec.fixedHeaderLen + 12 ≤ n)
    -- The TIME-WAIT log's arrivals and keep-alive probes came before the row's clock
    -- (`restore_time_wait` sets last_heard and keep_alive_from to it).
    (hrx_t : ∀ r ∈ rxs prev.proto.dropLast, r.t ≤ row.now.val)
    (hka_t : ∀ t0, lastKeepAliveTime prev.agreed prev.proto.dropLast = some t0 → t0 ≤ row.now.val) :
    RowMatchesInc (bufLaw laws) (runsLaw laws) l' nm (restoredRow row tws mask w)
      (resumedNext prev inc) := by
  unfold SavedTw at hsv
  dsimp only at hsv
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20,
    s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36, s37, s38, s39,
    s40, s41, s42, s43, s44, s45, s46, s47, s48, s49, s50, s51, s52, s53, s54, s55, s56, s57, s58,
    s59, s60, s61, s62, s63, s64, s65, s66, s67, s68, s69, s70, s71, s72, s73, s74, s75, s76, s77,
    s78, s79, s80, s81, s82, s83, s84, _, _, hphase, hsynAcked, _, hsent, hmss, _, _, _, _,
    hsyns2, _⟩ := hsv
  have howed : owedReplies prev.agreed prev.proto.dropLast = [] := s7
  have hsyns := fun h => (hsyns2 h).1
  have hP : (resumedNext prev inc).proto = prev.proto.dropLast := resumedNext_proto prev inc y my hlast
  have hE : entries (resumedNext prev inc).log = entries prev.log.dropLast := by
    show entries (prev.log.dropLast ++ []) = _
    rw [List.append_nil]
  have hJ : proj (entries prev.log.dropLast) = prev.proto.dropLast :=
    proj_entries_dropLast_rx prev.log y my hlast
  have hA : (resumedNext prev inc).agreed = prev.agreed := rfl
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  obtain ⟨at', hfin, hfinseq, hat_lt⟩ := s15
  obtain ⟨hiff38, hval38⟩ := if_getLast_iff _ _ _ _ s38
  set R := restoredRow row tws mask w with hR
  have hRst : R.state = .TimeWait := rfl
  refine
    { in_names := hnames
      not_ended := by rw [hP]; exact s3
      not_awaiting_rst := by rw [hP]; exact s4
      not_pending_abort := by rw [hP]; exact s5
      no_abort_call := by rw [hE]; exact s6
      no_owed_rst := by rw [hP, hA, howed]; intro o ho; cases ho
      no_pending_obl := by rw [hE]; exact s8
      sent_le_now := by rw [hP]; exact hsent
      pair_eq := fun _ => hm.pair_eq hft
      phase_eq := by rw [hP]; exact hphase
      listening_eq := ?_
      listen_sync := fun h => by cases h
      syn_sent_syns := fun h => by cases h
      syn_recv_passive := fun h => by cases h
      syn_recv_reopened := fun h => by cases h
      syn_recv_not_resumed := fun h => by cases h
      syn_recv_listen_carried := fun h => by cases h
      agreed_scaling_sync := fun _ _ => by rw [hP]; exact s47
      live_sync := fun _ => ⟨by rw [hE]; exact s9, fun h => by cases h⟩
      state_sync := fun _ => by rw [hP]; exact ⟨s2, s11, s12, s13⟩
      fin_called_iff := fun _ => by
        rw [hE]
        refine ⟨fun _ => s14, fun _ => ?_⟩
        show row.reopen.saved.send_fin ≠ conn.Fin.None
        rw [hfin]; intro h; cases h
      fin_in_closing := fun _ => by
        show row.reopen.saved.send_fin ≠ conn.Fin.None
        rw [hfin]; intro h; cases h
      fin_sent_iff := fun _ => ?_
      snd_sync := fun _ _ => ?_
      unsent_syn_no_syns := fun _ h => absurd h (Nat.ne_of_gt s18)
      rcv_sync := fun _ _ => ?_
      rx_ack_window_sync := fun _ => by rw [hP]; exact s38
      rx_urgent_sync := fun _ _ h => by cases h
      early_above_next := fun _ r hr => by simp [R, restoredRow, TcpLayerSackInv.boardOf] at hr
      rx_urgent_floor := fun _ _ h => by cases h
      agreed_sync := fun _ _ => by rw [hP]; exact ⟨s42, s43, s44, s45, s46, s48⟩
      our_syns_ws := by rw [hP]; exact hsyns
      ts_sync := fun _ hon => by rw [hP]; have h := s41 hon; exact ⟨fun _ => h.1, h.2⟩
      settings_sync := by
        rw [hE]
        exact ⟨s74, s75, s76, hr1, s78, s79, s80, s81, s82, s83, s84⟩
      cong_sync := fun _ _ => ?_
      ecn_sync := fun _ => ?_
      owed_sync := fun _ => by rw [hP, hA, howed]; intro r hr; cases hr
      receive_mss_ok := fun _ => hmss
      path_room := by rw [hP]; exact hpath
      syn_unacked_no_text := fun _ _ h => by cases h
      syn_ack_peer_sync := fun _ h => by rcases h with h | h <;> cases h
      ecn_setup_syn_ack := fun _ _ h => absurd (congrArg UScalar.val h) (Nat.ne_of_gt s18)
      urgent_sync := fun _ => by rw [hE, hP]; exact s67
      alive_sync := fun _ => by
        rw [hP]
        exact ⟨Nat.zero_le _, fun _ => ⟨fun r hr => hrx_t r (List.mem_filter.mp hr).1,
          fun r hr => hrx_t r (List.mem_filter.mp hr).1, hka_t⟩, s68⟩
      ack_allowance_sync := fun _ _ => by
        rw [hP]; exact ⟨Nat.zero_le _, fun _ => rfl, fun h => by cases h⟩
      ack_timer_unacked := fun _ _ h => by
        exfalso; apply h; show conn.Timers.NONE.ack = seq.FAR; unfold conn.Timers.NONE; rfl
      syn_probe_unanswered := fun _ h => absurd (congrArg UScalar.val h) (Nat.ne_of_gt s18)
      tw_una_max := fun _ => rfl
      retrans_sync := fun _ h => absurd h (Nat.lt_irrefl _)
      rto_sync := fun _ => by rw [hE]; exact ⟨s72, s73⟩
      retrans_timer_ge_lastSend := fun _ h => by
        exfalso; apply h; show conn.Timers.NONE.retransmit = seq.FAR; unfold conn.Timers.NONE; rfl
      last_send_rto := fun _ _ y _ _ hout _ => by
        exfalso
        rw [hP, hA] at hout
        unfold outstanding at hout
        rw [s23, s24, UInt32.sub_self] at hout
        simp [TcpLayerAcceptable.inRange32_eq] at hout
      karn_sync := fun _ => ⟨fun h => by simp [R, restoredRow, conn.KarnRtt.OFF] at h,
        fun _ _ i s n _ _ _ _ y hy1 hy2 => absurd (Nat.lt_of_le_of_lt hy1 hy2) (Nat.lt_irrefl _)⟩
      sent_before := fun _ y hy1 hy2 => ?_
      written_eq := fun _ => ?_
      send_buf_bytes := fun _ => ?_
      recv_buf_bytes := fun _ _ => ?_
      recv_early_bytes := fun _ _ r hr => by simp [R, restoredRow, TcpLayerSackInv.boardOf] at hr }
  · -- listening_eq
    show listening (entries (resumedNext prev inc).log) = false
    rw [hE]
    have hps := peerSyn_isSome_of_synchronized _ _ hphase
    have hps' : peerSyn prev.proto.dropLast ≠ none := by
      intro h; rw [h] at hps; cases hps
    unfold listening
    rw [hJ]
    simp only [Bool.and_eq_false_imp, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true, Option.isNone_iff_eq_none, List.isEmpty_iff, and_imp]
    intro _ _ h; exact absurd h hps'
  · -- fin_sent_iff
    rw [hP]
    refine ⟨fun at'' h => ?_, fun h => ?_⟩
    · have h' : row.reopen.saved.send_fin = conn.Fin.Sent at'' := h
      rw [hfin] at h'; cases h'; exact hfinseq
    · have h' : row.reopen.saved.send_fin = conn.Fin.None ∨ row.reopen.saved.send_fin = conn.Fin.Queued := h
      rw [hfin] at h'; rcases h' with h' | h' <;> cases h'
  · -- snd_sync
    rw [hP]
    refine ⟨s22, s23, s24, ?_, s25, fun h => absurd rfl h⟩
    rw [hA, hsynAcked]; exact (decide_eq_true s18).symm
  · -- rcv_sync
    rw [hP]
    obtain ⟨rs, hrs, hnext, hfd, hq, hpf, hw1, hw2⟩ := s37
    refine ⟨rs, hrs, hnext, hfd, (fun h => by cases h), hpf, hw1, hw2, ?_⟩
    rw [hq]; intro z hz; cases hz
  · -- cong_sync
    unfold rowCongestionHistory rowPreviousLoss rowAvoidanceHistory
    rw [hP, hE]
    refine ⟨s49, s51, s52, s53, s54, s55, s56, s57, s58, ?_, ?_, ?_, ?_⟩
    · exact hiff38
    · intro r hr
      show row.reopen.saved.last_rx_ack_window.val = r.seg.header.window.toNat
      rw [← hval38 r hr]
      have hlt : row.reopen.saved.last_rx_ack_window.val < 2 ^ 16 :=
        row.reopen.saved.last_rx_ack_window.hBounds
      simp [UInt16.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    · rw [hA]
      rcases s59 with ⟨h0, h1⟩ | ⟨w0, h1, h2⟩
      · rw [h1]; exact h0
      · rw [h1]; exact h2
    · refine ⟨?_, ?_⟩
      · dsimp only
        intro i s n _ _ _ y hy1 hy2
        exact absurd (Nat.lt_of_le_of_lt hy1 hy2) (Nat.lt_irrefl _)
      · -- the restored row is in TIME-WAIT with nothing outstanding
        unfold rowRepairHistory
        dsimp only
        intro _ _ _ _ _ _ _
        exact ⟨fun h => absurd rfl h,
          fun _ _ _ _ _ _ _ y hy1 hy2 => absurd (Nat.lt_of_le_of_lt hy1 hy2) (Nat.lt_irrefl _)⟩
  · -- ecn_sync
    rw [hP, hE]
    refine ⟨s60, s61, s62, s63, s64, s65, fun h => s66 ?_, fun h => absurd rfl h,
      fun h => absurd rfl h⟩
    rcases h with h | h
    · exact Nat.le_of_lt h
    · exact h
  · -- sent_before
    exfalso
    have h1 : textStart R = row.reopen.saved.send_max.val := by
      show max row.reopen.saved.send_max.val (row.reopen.saved.send_iss.val + 1) = _
      omega
    have h2 : R.send.buffer.len.val = 0 := rfl
    rw [h1] at hy1; rw [h1, h2] at hy2
    omega
  · -- written_eq
    rw [hE]
    have h1 : textStart R = row.reopen.saved.send_max.val := by
      show max row.reopen.saved.send_max.val (row.reopen.saved.send_iss.val + 1) = _
      omega
    have h2 : R.send.buffer.len.val = 0 := rfl
    have h3 : R.send.max.val = row.reopen.saved.send_max.val := rfl
    rw [hA, h1, h2, h3, s36, Nat.max_self]
    simp
  · -- send_buf_bytes
    rw [hE]
    have h1 : textStart R = row.reopen.saved.send_max.val := by
      show max row.reopen.saved.send_max.val (row.reopen.saved.send_iss.val + 1) = _
      omega
    have hfR : R.send.fin = conn.Fin.Sent at' := hfin
    have hunaR : R.send.una.val = row.reopen.saved.send_max.val := rfl
    have hissR : R.send.iss.val = row.reopen.saved.send_iss.val := rfl
    have h2 : R.send.buffer.len.val = 0 := rfl
    dsimp only
    rw [hfR, h1, h2, hissR, hunaR]
    simp only [hat_lt, ↓reduceIte]
    refine ⟨by rw [s35]; omega, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  · -- recv_buf_bytes
    rw [hE, hP]
    have h2 : R.recv.buffer.len.val = 0 := rfl
    refine ⟨by rw [h2, s34]; rfl, ?_, (fun _ h => by cases h), fun k hk => absurd hk (by rw [h2]; omega)⟩
    show row.reopen.saved.recv_next.val - 1 = row.reopen.saved.recv_irs.val + 1 + _
    exact s33

end TcpLayerTopHandshakeSynRecvEndNextResumed
