import TcpLayer.Inv.TopInv.RowDefs.RowMatchesInc

/-! # The saved TIME-WAIT incarnation against its prior trace (`ReopenBody`) -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopTimersTickSlot

open TcpLayerTopInv

/-- Facts of the saved TIME-WAIT incarnation against its prior trace. The
current row supplies the settings, receive storage length and clock. -/
def ReopenBody (config : memory.Config) (key : Std.Array U8 32#usize)
    (inc prev : Inc Msg) (sv : conn.Incarnation) (settings : conn.Settings)
    (prevMax : U64) (ends : conn.Ends) (storLen nowv : Nat) : Prop :=
  let pProto := prev.proto.dropLast
  let pTr := entries prev.log.dropLast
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
  (∃ at' : U64, sv.send.fin = conn.Fin.Sent at' ∧
    ourFinSeq pProto = some (UInt32.ofNat at'.val) ∧
    at'.val < sv.send.max.val) ∧
  prevMax = sv.send.max ∧
  seq.CYCLE.val ≤ sv.send.iss.val ∧
  sv.send.iss.val < sv.send.max.val ∧
  sv.send.max.val + 3 + seq.CYCLE.val ≤ seq.LIMIT.val ∧
  sv.send.max_window.val ≤ 1073725440 ∧
  sv.send.window.val ≤ 1073741824 ∧
  (TcpProtoSpec.sndState prev.agreed pProto).iss = some (UInt32.ofNat sv.send.iss.val) ∧
  (TcpProtoSpec.sndState prev.agreed pProto).una = UInt32.ofNat sv.send.max.val ∧
  (TcpProtoSpec.sndState prev.agreed pProto).nxt = UInt32.ofNat sv.send.max.val ∧
  (TcpProtoSpec.sndState prev.agreed pProto).maxWnd = sv.send.max_window.val ∧
  seq.CYCLE.val ≤ sv.recv.irs.val ∧
  sv.recv.irs.val < sv.recv.next.val ∧
  sv.recv.next.val ≤ sv.recv.edge.val ∧
  sv.recv.edge.val - sv.recv.next.val ≤ 1073741824 ∧
  sv.recv.edge.val - sv.recv.next.val ≤ 65535 * 2 ^ sv.agreed.receive_shift.val ∧
  sv.recv.edge.val - sv.recv.next.val ≤ storLen ∧
  sv.recv.edge.val < seq.LIMIT.val - 1 ∧
  sv.recv.next.val - 1 = sv.recv.irs.val + 1 + rcvdData prev.agreed pProto ∧
  (receivedStream pTr).length = rcvdData prev.agreed pProto ∧
  (sendStream pTr).length = sv.send.max.val - (sv.send.iss.val + 1) - 1 ∧
  TcpProtoSpec.written pTr = TcpProtoSpec.sentNew prev.agreed pTr ∧
  (∃ rs, TcpProtoSpec.receiveState prev.agreed pProto = some rs ∧
    rs.next = UInt32.ofNat sv.recv.next.val ∧
    rs.finDone = true ∧
    rs.queued = [] ∧
    (peerFinSeq prev.agreed pProto).isSome = true ∧
    (∀ w ∈ sentAcks prev.agreed pProto, ∀ y,
      le32 (UInt32.ofNat sv.recv.next.val) y = true →
      inRange32 w.1 w.2 y = true →
      inRange32 (UInt32.ofNat sv.recv.next.val) (sv.recv.edge.val - sv.recv.next.val) y = true) ∧
    (∀ sa ∈ TcpProtoSpec.sentAcks prev.agreed pProto, ∀ w,
      TcpProtoSpec.remainingWindow (UInt32.ofNat sv.recv.next.val) sa = some w →
      w.1 = UInt32.ofNat sv.recv.next.val ∧ w.2 ≤ sv.recv.edge.val - sv.recv.next.val)) ∧
  (if sv.has_rx_ack_window then some (UInt16.ofNat sv.last_rx_ack_window.val) else none) =
    ((rxs pProto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)).getLast?.map
      (·.seg.header.window) ∧
  sv.timers.time_wait.val =
    min (TcpProtoSpec.twAnchor prev.agreed pProto + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
  sv.tw_at_far =
    decide (TcpProtoSpec.twAnchor prev.agreed pProto + 2 * TcpProtoSpec.mslMs = seq.FAR.val) ∧
  (sv.agreed.stamps = conn.Stamps.On →
    (TcpProtoSpec.tsState prev.agreed pProto).isSome = true ∧
    sv.send_cold.ts_bytes.val < 2147483648 ∧
    sv.send_cold.ts_bytes_at.val ≤ nowv ∧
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
      tc.lastRecordMs = sv.recv_cold.ts_recent_at.val ∧
      (tc.st.tsRecentValid = false →
        TcpProtoSpec.tsIdleLimitMs < nowv - sv.recv_cold.ts_recent_at.val) ∧
      sv.last_ack_sent.val ≤ sv.recv.next.val ∧
      sv.recv.edge.val - sv.last_ack_sent.val ≤ 1073741824)) ∧
  sv.agreed.send_mss.val ≤
    min prev.agreed.sendMss (match ends.network with | .V4 _ _ => 1460 | .V6 _ _ => 1220) -
      (match sv.agreed.stamps with | .On => 12 | .Off => 0) ∧
  prev.agreed.rcvShift = sv.agreed.receive_shift.val ∧
  prev.agreed.sndShift = sv.agreed.send_shift.val ∧
  prev.agreed.tsOk = (match sv.agreed.stamps with | .On => true | .Off => false) ∧
  prev.agreed.pawsEnabled = true ∧
  ((sv.agreed.scaling = conn.Scaling.On ↔
    TcpLayerTopInv.peerWsOffered (TcpProtoSpec.peerSyns pProto) = true) ∧
    (sv.agreed.scaling = conn.Scaling.On →
      ∃ ps ∈ TcpProtoSpec.peerSyns pProto, ∃ sc ∈ ps.wsValues,
        sv.agreed.send_shift.val = TcpProtoSpec.effectiveShift sc) ∧
    (sv.agreed.stamps = conn.Stamps.On →
      (TcpProtoSpec.peerSyns pProto).any (fun s => !s.tsValues.isEmpty) = true)) ∧
  (TcpProtoSpec.established prev.agreed pProto = true →
    TcpProtoSpec.crossingSyns pProto = true →
    TcpProtoSpec.crossingOptionsSettled pProto = true) ∧
  (∃ c, congestionNow pTr = some c ∧
    c.cwnd = sv.congestion.cwnd.val ∧
    c.ssthresh = sv.congestion.ssthresh.val ∧
    c.smss = sv.congestion.mss.val) ∧
  CongestionWf sv.congestion (congestion.Cubic.INITIAL) ∧
  sv.agreed.send_mss.val ≤ sv.congestion.mss.val ∧
  sv.congestion.mss.val ≤
    min prev.agreed.sendMss (match ends.network with | .V4 _ _ => 1460 | .V6 _ _ => 1220) -
      (match sv.agreed.stamps with | .On => 12 | .Off => 0) ∧
  (sv.congestion.duplicate_acks.val ≥ 3 ↔ dupAcks prev.agreed pTr ≥ 3) ∧
  (sv.congestion.duplicate_acks.val < 3 → sv.congestion.duplicate_acks.val = dupAcks prev.agreed pTr) ∧
  (sv.congestion.recovery = .Fast ↔
    (inRecovery prev.agreed pTr = true ∨ (lossEpisode prev.agreed pTr).1.isSome = true)) ∧
  (inRecovery prev.agreed pTr = true → (lossEpisode prev.agreed pTr).1.isSome = true) ∧
  (∀ ep, (lossEpisode prev.agreed pTr).1 = some ep →
    ep.recover = UInt32.ofNat (sv.congestion.recover.val + 1) ∧
    ep.flight = sv.send_cold.loss_flight.val ∧
    sv.send.max.val ≤ sv.congestion.recover.val + 1 ∧
    sv.congestion.recover.val + 1 ≤ sv.send.max.val ∧
    sv.send_cold.ep_seg_budget.val ≤ max (ep.segments / 2) 1 ∧
    (sv.send_cold.ep_seg_sent.val > 0 → sv.send_cold.ep_last_seq.val < sv.send.max.val ∧
      RoundLast prev.agreed pTr sv.send_cold.ep_last_seq.val) ∧
    RoundSync prev.agreed pTr ep sv.send.max.val sv.send.max.val
      sv.send_cold.ep_seg_sent.val sv.send_cold.ep_seg_budget.val) ∧
  ((rtoRecoveryPoint prev.agreed pTr ≠ none →
      sv.send.max.val ≤ sv.congestion.recover.val + 1) ∧
    (∀ rp, rtoRecoveryPoint prev.agreed pTr = some rp →
      rp = UInt32.ofNat (sv.congestion.recover.val + 1) ∧
      sv.congestion.recover.val + 1 ≤ sv.send.max.val)) ∧
  (sv.send_cold.prev_loss_end = 0#u64 ∧ (lossEpisode prev.agreed pTr).2 = none ∨
    ∃ w, (lossEpisode prev.agreed pTr).2 = some w ∧ sv.send_cold.prev_loss_end ≠ 0#u64 ∧
      UInt32.ofNat sv.send_cold.prev_loss_start.val = w.start ∧
      UInt32.ofNat sv.send_cold.prev_loss_end.val = w.windowEnd ∧
      sv.send_cold.prev_loss_start.val < sv.send_cold.prev_loss_end.val ∧
      ((lossEpisode prev.agreed pTr).1 = none →
        sv.send.max.val < sv.send_cold.prev_loss_end.val) ∧
      sv.send_cold.prev_loss_end.val - sv.send_cold.prev_loss_start.val < 2147483648 ∧
      sv.send_cold.prev_loss_start.val - sv.send.max.val < 2147483648 ∧
      sv.send_cold.prev_loss_end.val - sv.send.max.val < 2147483648) ∧
  (ectEver pProto = true → sv.agreed.ecn = .On) ∧
  (ecnMayMark pProto = true → sv.agreed.ecn = .On) ∧
  (ecnRequired pProto = true → (peerSyn pProto).isSome = true → sv.agreed.ecn = .On) ∧
  (eceOn pProto = true ↔ sv.ecn.ece_owed = true) ∧
  (cwrPending prev.agreed pProto = true → sv.ecn.cwr_owed = true) ∧
  (sv.ecn.cwr_owed = true → ectEver pProto = true → cwrPending prev.agreed pProto = true) ∧
  (((TcpLayerTier1.eceDataEnd sv.send).val ≤ sv.ecn.reduced_until.val →
      reducedThisWindow prev.agreed pTr = true ∧
    ∃ off, lastReductionOffset prev.agreed pTr = some off ∧ sentNew prev.agreed pTr ≤ off) ∧
    sv.ecn.reduced_until.val ≤ TcpLayerTier1.ecnReductionCeiling sv.send ∧
    MarkerCovers (sv.agreed.ecn = .On) prev.agreed pTr (TcpLayerTier1.eceDataEnd sv.send).val
      sv.send.iss.val sv.ecn.reduced_until.val) ∧
  (match urgentEndOffset pTr with
   | none => sv.send_cold.urgent_active = false
   | some off =>
       (sv.send_cold.urgent_active = true →
         sv.send_cold.urgent.val = sv.send.iss.val + 1 + off) ∧
       (sv.send_cold.urgent_active = true ↔ ackedStreamOffset prev.agreed pProto < off)) ∧
  (RttProofs.tcp sv.rtt).Bounded ∧
  1000 ≤ sv.rtt.rto.val ∧ sv.rtt.rto.val ≤ 60000 ∧
  (rtoAfter tcpEndpointConfig.rto prev.agreed pTr).rto ≤ (sv.rtt.rto.val : Rat) ∧
  sv.rtt.short_syn_timeout = (rtoAfter tcpEndpointConfig.rto prev.agreed pTr).shortSyn ∧
  TcpProtoSpec.nagleOn tcpEndpointConfig (entries inc.log) =
    (match settings.nagle with | .On => true | .Off => false) ∧
  TcpProtoSpec.cubicOn (entries inc.log) =
    (match settings.algorithm with | .Cubic => true | .Reno => false) ∧
  TcpProtoSpec.r2AboveR1 tcpEndpointConfig.r1 (TcpProtoSpec.r2Now tcpEndpointConfig (entries inc.log)) =
    (if settings.r2_ms = seq.FAR then none else some (.timeoutsAndElapsed 4 settings.r2_ms.val)) ∧
  TcpProtoSpec.userTimeoutNow (entries inc.log) =
    (if settings.user_timeout_ms = seq.FAR then none else some settings.user_timeout_ms.val) ∧
  (TcpProtoSpec.keepAliveNow tcpEndpointConfig (entries inc.log)).1 =
    (settings.keep_alive_ms != seq.FAR) ∧
  (settings.keep_alive_ms ≠ seq.FAR →
    (TcpProtoSpec.keepAliveNow tcpEndpointConfig (entries inc.log)).2 = settings.keep_alive_ms.val) ∧
  TcpProtoSpec.reportsOn tcpEndpointConfig (entries inc.log) =
    (match settings.reports with | .On => true | .Off => false) ∧
  TcpProtoSpec.diffservNow tcpEndpointConfig (entries inc.log) = settings.tos.val / 4 ∧
  TcpProtoSpec.ttlNow tcpEndpointConfig (entries inc.log) =
    (match settings.hop_limit with | none => tcpEndpointConfig.ttl | some v => v.val) ∧
  TcpProtoSpec.openedPassively pTr =
    (match sv.opened with | .Passive => true | .Active => false) ∧
  (sv.agreed.stamps = .On →
   let net := match ends.network with
    | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
    | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv
   sv.send_cold.ts_offset.val =
    (tcpTsOffset key net (UInt16.ofNat ends.local_port.val)
      (UInt16.ofNat ends.remote_port.val)) % 4294967296) ∧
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
  (∀ t, nowv ≤ t → bytesSent pProto t = bytesSent pProto nowv) ∧
  sv.agreed.receive_mss = TcpEffect.deviceMss sv.ends.network 0#u32 ∧
  sv.agreed.send_shift.val ≤ 14 ∧
  sv.agreed.receive_shift.val ≤ 14 ∧
  (settings.keep_alive_ms = seq.FAR ∨
    (1 ≤ settings.keep_alive_ms.val ∧ settings.keep_alive_ms.val ≤ seq.FAR.val / 4)) ∧
  (settings.user_timeout_ms = seq.FAR ∨
    (1 ≤ settings.user_timeout_ms.val ∧ settings.user_timeout_ms.val ≤ seq.FAR.val / 4)) ∧
  (TcpProtoSpec.crossingSyns pProto = false →
    (∀ s1 ∈ TcpProtoSpec.ourSyns pProto, ∀ s2 ∈ TcpProtoSpec.ourSyns pProto,
      s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
    (∀ s1 ∈ TcpProtoSpec.peerSyns pProto, ∀ s2 ∈ TcpProtoSpec.peerSyns pProto,
      s1.wsValues.isEmpty = s2.wsValues.isEmpty)) ∧
  (∀ e ∈ pProto, ∀ t n,
    (e = .pathMtuReduced t n ∨ e = .pathMtuConfirmed t n) →
      TcpProtoSpec.fixedHeaderLen + 12 ≤ n) ∧
  sv.state = .TimeWait ∧
  sv.send.una = sv.send.max ∧
  sv.send.next = sv.send.max ∧
  sv.recv.fin = true ∧
  sv.ack_owed = false ∧
  sv.recv.unacknowledged.val ≤ (ackAllowance prev.agreed pProto).1 ∧
  ((ackAllowance prev.agreed pProto).2 = true → sv.recv.unacknowledged = 0#u8) ∧
  sv.probes_unanswered.val ≤ keepAlivesUnanswered prev.agreed pProto ∧
  sv.karn.active = false ∧
  sv.ends = ends ∧
  SavedRestoreWf sv nowv ∧
  (∀ s, (TcpProtoSpec.ourSyns pProto).find? (·.isSynAck) = some s →
    (!s.tsValues.isEmpty) = prev.agreed.tsOk) ∧
  -- the TIME-WAIT log's congestion and CWR closures (`RowMatchesInc.stream_closed` of the
  -- TIME-WAIT row at the reopen)
  TcpLayerTopInv.StreamClosed (network prev.pair) prev.agreed pTr ∧
  -- the TIME-WAIT incarnation's invalid/challenge ACK pacing timestamp
  (∀ (rb : Usize) (k : Std.Array U8 32#usize),
    match TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb k) prev.agreed pProto with
    | none => sv.recv_cold.invalid_ack_at = seq.FAR
    | some t => sv.recv_cold.invalid_ack_at.val = t)

end TcpLayerTopTimersTickSlot
