import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Inv.TopInv.RowDefs.EndsAndIss
import TcpLayer.Effect.Conn.InvalidAckPaced

/-! # The row <-> incarnation refinement map `RowMatchesInc` and its `syn_ack_ts_*` clauses across steps -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopInv

/-- Full row <-> incarnation refinement map between a live row `row` (at record
ID `nm`) and its current `HostForm.Inc` incarnation `inc` across Phases 1–4. -/
structure RowMatchesInc {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (l : List (CallsEv Msg)) (nm : Nat)
    (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop where
  in_names          : nm ∈ names (toHostLog l)
  not_ended         : ended inc.proto = false
  not_awaiting_rst  : awaitingRstClose inc.proto = false
  not_pending_abort : pendingAbort inc.agreed inc.proto = false
  no_abort_call     : (entries inc.log).any TcpProtoSpec.Entry.abortCall = false
  no_owed_rst       : ∀ o, TcpProtoSpec.Reply.rst o ∉ TcpProtoSpec.owedReplies inc.agreed inc.proto
  no_pending_obl    : TcpProtoSpec.NoPendingEndpointObligations tcpEndpointConfig inc.agreed
    (entries inc.log) inc.start.isReopened
  sent_le_now       : ∀ t, row.now.val ≤ t → bytesSent inc.proto t = bytesSent inc.proto row.now.val
  pair_eq           : HasFourTuple row.state → endsToPair row.ends = inc.pair
  phase_eq          : phase inc.agreed inc.proto = rowPhase row
  listening_eq      : listening (entries inc.log) =
    (match row.state with | .Listen => true | _ => false)
  listen_sync       : row.state = .Listen →
    listens inc.log = true ∧
    listening (entries inc.log) = true ∧
    inc.proto = [] ∧
    awaitsAt nm (toHostLog l) =
      some ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩ ∧
    (∀ e ∈ entries inc.log,
      match e with
      | .user _ (.openPassive la) => la = boundToAddr row.bound
      | .user _ .status => True
      | .user _ (.receive []) => True
      | .user _ c => c.isSetting = true
      | .refused _ (.openActive ..) _ => False
      | .refused _ _ _ => True
      | _ => False) ∧
    (∀ x ∈ (subLog nm (toHostLog l)).drop ((subLog nm (toHostLog l)).length - inc.own.length),
      x.pair = none)
  syn_sent_syns     : row.state = .SynSent →
    ∀ s ∈ TcpProtoSpec.ourSyns inc.proto,
      s.wsValues = [row.agreed.receive_shift.val] ∧
      (!s.tsValues.isEmpty) = TcpLayerUser.connSynTimestampOffer row ∧
      s.isEcnSetup = (match row.ecn.enabled with | .On => true | .Off => false) ∧
      s.isNonEcnSetup = (match row.ecn.enabled with | .Off => true | .On => false) ∧
      s.header.window.toNat = min (lwB.view row.recv_buffer.storage).length 65535 ∧
      s.hasSackPermitted = true
  syn_recv_passive  : row.state = .SynReceived →
    (TcpProtoSpec.passiveOpen inc.proto = true ↔
      (row.opened = conn.Opened.Passive ∨ row.reopen.from_tw = true))
  syn_recv_reopened : row.state = .SynReceived → inc.start = .reopened → row.reopen.from_tw = true
  /-- In SYN-RECEIVED, the peer SYN's reopen marker is set exactly when the row reopened from TIME-WAIT. -/
  syn_recv_reopen_log : row.state = .SynReceived → reopenedLog inc.proto = row.reopen.from_tw
  syn_recv_not_resumed : row.state = .SynReceived → inc.start.isResumed = false
  syn_recv_listen_carried : row.state = .SynReceived → row.opened = conn.Opened.Passive →
    row.reopen.from_tw = false →
    let lc := listenCarried inc.agreed inc.log
    inc.start ≠ .reopened ∧
    listens lc = true ∧
    listening (entries lc) = true ∧
    proj (entries lc) = [] ∧
    awaitsAt nm (toHostLog l) =
      some ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩ ∧
    (∀ e ∈ entries lc,
      match e with
      | .user _ (.openPassive la) => la = boundToAddr row.bound
      | .user _ .status => True
      | .user _ (.receive []) => True
      | .user _ c => c.isSetting = true
      | .refused _ (.openActive ..) _ => False
      | .refused _ _ _ => True
      | _ => False) ∧
    (∀ (Secret : Type) (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network)
        (a : TcpProtoSpec.Agreed),
      (cfgOf secret).timestampsForNew = tcpEndpointConfig.timestampsForNew →
      TcpProtoSpec.ValidTraceUntimed cfgOf secret net 0 a [] →
      (∀ l, boundToAddr row.bound = some l → net.localAddress = l) →
      EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig a (entries lc) false ∧
      NoPendingEndpointObligations tcpEndpointConfig a (entries lc) false)
  /-- Outside SYN-SENT, Window Scale is on exactly when the peer's initial SYN offered it, or,
  with no initial SYN of the peer in the log, when a SYN of the peer offered it
  (`peerWsOffered`); then the send shift is that offer clamped to 14 (RFC 7323 section 2.2,
  2.3). A Window Scale option only on a crossed `<SYN,ACK>` is not taken (arrive.rs
  `crossing_syn_ack`; rfc/tcp/DEVIATIONS.md). Timestamps are on only when a SYN of the peer
  carried them (RFC 7323 section 3.2). -/
  agreed_scaling_sync : HasFourTuple row.state → row.state ≠ .SynSent →
    (row.agreed.scaling = conn.Scaling.On ↔
      peerWsOffered (TcpProtoSpec.peerSyns inc.proto) = true) ∧
    (row.agreed.scaling = conn.Scaling.On →
      ∃ ps ∈ TcpProtoSpec.peerSyns inc.proto, ∃ sc ∈ ps.wsValues,
        row.agreed.send_shift.val = TcpProtoSpec.effectiveShift sc) ∧
    (row.agreed.stamps = conn.Stamps.On →
      (TcpProtoSpec.peerSyns inc.proto).any (fun s => !s.tsValues.isEmpty) = true)
  /-- Outside TIME-WAIT, SACK is on exactly when the peer's SYN permitted it
  (RFC 2018 section 2), and once this end has sent a SYN, one of its SYNs
  permitted it. -/
  agreed_sack_sync  : HasFourTuple row.state → row.state ≠ .SynSent → row.state ≠ .TimeWait →
    (row.agreed.sack = conn.Sack.On ↔
      (TcpProtoSpec.peerSyn inc.proto).any (fun r => r.seg.hasSackPermitted) = true) ∧
    (row.agreed.sack = conn.Sack.On → TcpProtoSpec.ourSyns inc.proto ≠ [] →
      (TcpProtoSpec.ourSyns inc.proto).any (·.hasSackPermitted) = true)
  /-- SACK repair is selected only when the connection negotiated SACK. -/
  repair_sack_sync : HasFourTuple row.state → row.congestion.repair = .Sack →
    row.agreed.sack = .On
  live_sync         : HasFourTuple row.state →
    connectionLive inc.agreed (entries inc.log) inc.start.isReopened = true ∧
    (row.state = .SynSent → listens inc.log = false)
  state_sync        : HasFourTuple row.state →
    timeWait inc.agreed inc.proto = (match row.state with | .TimeWait => true | _ => false) ∧
    closing inc.agreed inc.proto = (match row.state with | .Closing => true | _ => false) ∧
    lastAck inc.agreed inc.proto = (match row.state with | .LastAck => true | _ => false) ∧
    ourFinAcked inc.agreed inc.proto =
      (match row.state with | .FinWait2 | .TimeWait => true | _ => false)
  fin_called_iff    : HasFourTuple row.state →
    (row.send.fin ≠ conn.Fin.None ↔ List.any (entries inc.log) TcpProtoSpec.Entry.closeCall = true)
  fin_in_closing    :
    (row.state = .FinWait1 ∨ row.state = .FinWait2 ∨ row.state = .Closing ∨
      row.state = .LastAck ∨ row.state = .TimeWait) →
    row.send.fin ≠ conn.Fin.None
  fin_sent_iff      : HasFourTuple row.state →
    (∀ at' : U64, row.send.fin = conn.Fin.Sent at' →
      ourFinSeq inc.proto = some (UInt32.ofNat at'.val)) ∧
    ((row.send.fin = conn.Fin.None ∨ row.send.fin = conn.Fin.Queued) →
      ourFinSeq inc.proto = none)
  snd_sync          : HasFourTuple row.state → row.send.iss.val < row.send.max.val →
    let st := sndState inc.agreed inc.proto
    st.iss = some (UInt32.ofNat row.send.iss.val) ∧
    st.una = UInt32.ofNat row.send.una.val ∧
    st.nxt = UInt32.ofNat row.send.max.val ∧
    st.synAcked = decide (row.send.iss.val < row.send.una.val) ∧
    st.maxWnd = row.send.max_window.val ∧
    (row.state ≠ .TimeWait →
      ∀ wl1 wl2 wnd, st.wnd = some (wl1, wl2, wnd) →
        wl1 = UInt32.ofNat row.send.wl1.val ∧
        wl2 = UInt32.ofNat row.send.wl2.val ∧
        st.effWnd = row.send.window.val) ∧
    (row.state ≠ .TimeWait → WndUnsetSync row.send.wl1 row.recv.irs row.send.wl2 row.send.iss
      (peerSyn inc.proto) st.wnd)
  unsent_syn_no_syns : HasFourTuple row.state → row.send.max.val = row.send.iss.val →
    TcpProtoSpec.ourSyns inc.proto = [] ∧
      row.send.max_window.val = (peerSyn inc.proto).elim 0 (fun r => peerWindow r.seg 0) ∧
      WndUnsetSync row.send.wl1 row.recv.irs row.send.wl2 row.send.iss (peerSyn inc.proto) none
  rcv_sync          : HasFourTuple row.state → row.state ≠ .SynSent →
    ∃ rs, receiveState inc.agreed inc.proto = some rs ∧
      rs.next = UInt32.ofNat row.recv.next.val ∧
      rs.finDone = row.recv.fin ∧
      (row.recv.fin = false → rs.fin = keptPeerFin row) ∧
      (peerFinSeq inc.agreed inc.proto).isSome = row.recv.fin ∧
      (∀ w ∈ sentAcks inc.agreed inc.proto, ∀ y,
        le32 (UInt32.ofNat row.recv.next.val) y = true →
        inRange32 w.1 w.2 y = true →
        inRange32 (UInt32.ofNat row.recv.next.val) (row.recv.edge.val - row.recv.next.val) y = true) ∧
      (∀ sa ∈ TcpProtoSpec.sentAcks inc.agreed inc.proto, ∀ w,
        TcpProtoSpec.remainingWindow (UInt32.ofNat row.recv.next.val) sa = some w →
        w.1 = UInt32.ofNat row.recv.next.val ∧ w.2 ≤ row.recv.edge.val - row.recv.next.val) ∧
      (∀ y ∈ rs.queued,
        (∃ r ∈ TcpLayerSackInv.boardOf (lwE.view row.early.rows) row.early.len,
          ∃ p, r.1 ≤ p ∧ p < r.2 ∧ y = UInt32.ofNat p) ∨ rs.fin = some y)
  rx_ack_window_sync : HasFourTuple row.state →
    (if row.has_rx_ack_window then some (UInt16.ofNat row.last_rx_ack_window.val) else none) =
      ((rxs inc.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)).getLast?.map
        (·.seg.header.window)
  rx_urgent_sync    : HasFourTuple row.state → row.state ≠ .SynSent → row.recv.fin = false →
    let delivered := (receivedStream (entries inc.log)).length
    (rcvUpOffset inc.agreed inc.proto = none →
      row.recv_cold.urgent_signaled = false ∧ row.recv.urgent.val ≤ row.recv.irs.val + 1) ∧
    (∀ v, rcvUpOffset inc.agreed inc.proto = some v →
      row.recv.urgent.val = row.recv.irs.val + 1 + v ∧
      (v ≤ delivered → row.recv_cold.urgent_signaled = false))
  agreed_sync       : HasFourTuple row.state → row.state ≠ .SynSent →
    row.agreed.send_mss.val ≤
      min inc.agreed.sendMss (match row.ends.network with | .V4 _ _ => 1460 | .V6 _ _ => 1220) -
        (match row.agreed.stamps with | .On => 12 | .Off => 0) ∧
    inc.agreed.rcvShift = row.agreed.receive_shift.val ∧
    inc.agreed.sndShift = row.agreed.send_shift.val ∧
    inc.agreed.tsOk = (match row.agreed.stamps with | .On => true | .Off => false) ∧
    inc.agreed.pawsEnabled = true ∧
    (TcpProtoSpec.established inc.agreed inc.proto = true →
      TcpProtoSpec.crossingSyns inc.proto = true →
      TcpProtoSpec.crossingOptionsSettled inc.proto = true)
  our_syns_ws       : TcpProtoSpec.crossingSyns inc.proto = false →
    ∀ s1 ∈ TcpProtoSpec.ourSyns inc.proto, ∀ s2 ∈ TcpProtoSpec.ourSyns inc.proto,
      s1.wsValues.isEmpty = s2.wsValues.isEmpty
  ts_sync           : HasFourTuple row.state → row.agreed.stamps = conn.Stamps.On →
    (row.state ≠ .SynSent → (tsState inc.agreed inc.proto).isSome = true) ∧
    row.send_cold.ts_bytes.val < 2147483648 ∧
    row.send_cold.ts_bytes_at.val ≤ row.now.val ∧
    (∀ t, bytesSent inc.proto t - (if t = 0 then 0 else bytesSent inc.proto (t - 1)) < 2147483648) ∧
    (bytesSent inc.proto row.send_cold.ts_bytes_at.val -
      (if row.send_cold.ts_bytes_at.val = 0 then 0 else bytesSent inc.proto (row.send_cold.ts_bytes_at.val - 1)) ≤
      row.send_cold.ts_bytes.val) ∧
    (∀ t, row.send_cold.ts_bytes_at.val < t →
      bytesSent inc.proto t = (if t = 0 then 0 else bytesSent inc.proto (t - 1))) ∧
    ∀ tc, tsState inc.agreed inc.proto = some tc →
      tc.st.tsRecent = UInt32.ofNat row.ts_recent.val ∧
      tc.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧
      tc.lastRecordMs = row.recv_cold.ts_recent_at.val ∧
      (tc.st.tsRecentValid = false →
        TcpProtoSpec.tsIdleLimitMs < row.now.val - row.recv_cold.ts_recent_at.val) ∧
      row.last_ack_sent.val ≤ row.recv.next.val ∧
      row.recv.edge.val - row.last_ack_sent.val ≤ 1073741824
  settings_sync     :
    nagleOn tcpEndpointConfig (entries inc.log) =
      (match row.nagle with | .On => true | .Off => false) ∧
    cubicOn (entries inc.log) =
      (match row.settings.algorithm with | .Cubic => true | .Reno => false) ∧
    r2AboveR1 tcpEndpointConfig.r1 (r2Now tcpEndpointConfig (entries inc.log)) =
      (if row.settings.r2_ms = seq.FAR then none else some (.timeoutsAndElapsed 4 row.settings.r2_ms.val)) ∧
    userTimeoutNow (entries inc.log) =
      (if row.user_timeout_ms = seq.FAR then none else some row.user_timeout_ms.val) ∧
    (keepAliveNow tcpEndpointConfig (entries inc.log)).1 =
      (row.keep_alive_ms != seq.FAR) ∧
    (row.keep_alive_ms ≠ seq.FAR →
      (keepAliveNow tcpEndpointConfig (entries inc.log)).2 = row.keep_alive_ms.val) ∧
    reportsOn tcpEndpointConfig (entries inc.log) =
      (match row.settings.reports with | .On => true | .Off => false) ∧
    diffservNow tcpEndpointConfig (entries inc.log) = row.tos.val / 4 ∧
    ttlNow tcpEndpointConfig (entries inc.log) =
      (match row.hop_limit with | none => tcpEndpointConfig.ttl | some v => v.val) ∧
    openedPassively (entries inc.log) =
      (match row.opened with | .Passive => true | .Active => false)
  cong_sync         : HasFourTuple row.state → established inc.agreed inc.proto = true →
    (∃ c, congestionNow (entries inc.log) = some c ∧
      c.cwnd = row.congestion.cwnd.val ∧
      c.ssthresh = row.congestion.ssthresh.val ∧
      c.smss = row.congestion.mss.val) ∧
    row.agreed.send_mss.val ≤ row.congestion.mss.val ∧
    row.congestion.mss.val ≤
      min inc.agreed.sendMss (match row.ends.network with | .V4 _ _ => 1460 | .V6 _ _ => 1220) -
        (match row.agreed.stamps with | .On => 12 | .Off => 0) ∧
    (row.congestion.duplicate_acks.val ≥ 3 ↔ dupAcks inc.agreed (entries inc.log) ≥ 3) ∧
    (row.congestion.duplicate_acks.val < 3 →
      row.congestion.duplicate_acks.val = dupAcks inc.agreed (entries inc.log)) ∧
    (row.congestion.recovery = .Fast ↔
      (inRecovery inc.agreed (entries inc.log) = true ∨
       (lossEpisode inc.agreed (entries inc.log)).1.isSome = true)) ∧
    (inRecovery inc.agreed (entries inc.log) = true →
      (lossEpisode inc.agreed (entries inc.log)).1.isSome = true) ∧
    (∀ ep, (lossEpisode inc.agreed (entries inc.log)).1 = some ep →
      ep.recover = UInt32.ofNat (row.congestion.recover.val + 1) ∧
      ep.flight = row.send_cold.loss_flight.val ∧
      row.send.una.val ≤ row.congestion.recover.val + 1 ∧
      row.congestion.recover.val + 1 ≤ row.send.max.val ∧
      row.send_cold.ep_seg_budget.val ≤ max (ep.segments / 2) 1 ∧
      (row.send_cold.ep_seg_sent.val > 0 → row.send_cold.ep_last_seq.val < row.send.max.val ∧
        RoundLast inc.agreed (entries inc.log) row.send_cold.ep_last_seq.val) ∧
      RoundSync inc.agreed (entries inc.log) ep row.send.una.val row.send.max.val
        row.send_cold.ep_seg_sent.val row.send_cold.ep_seg_budget.val) ∧
    ((rtoRecoveryPoint inc.agreed (entries inc.log) ≠ none →
        row.send.una.val ≤ row.congestion.recover.val + 1) ∧
      (∀ rp, rtoRecoveryPoint inc.agreed (entries inc.log) = some rp →
        rp = UInt32.ofNat (row.congestion.recover.val + 1) ∧
        row.congestion.recover.val + 1 ≤ row.send.max.val)) ∧
    (row.has_rx_ack_window = true ↔
      ((rxs inc.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)).isEmpty = false) ∧
    (∀ r, ((rxs inc.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)).getLast? = some r →
      row.last_rx_ack_window.val = r.seg.header.window.toNat) ∧
    rowCongestionHistory row inc
  cubic_sync        : rowCubicSync row inc
  ecn_sync          : HasFourTuple row.state →
    (ectEver inc.proto = true → row.agreed.ecn = .On) ∧
    (ecnMayMark inc.proto = true → row.agreed.ecn = .On) ∧
    (ecnRequired inc.proto = true → (peerSyn inc.proto).isSome = true → row.agreed.ecn = .On) ∧
    (eceOn inc.proto = true ↔ row.ecn.ece_owed = true) ∧
    (cwrPending inc.agreed inc.proto = true → row.ecn.cwr_owed = true) ∧
    (row.ecn.cwr_owed = true → ectEver inc.proto = true →
      cwrPending inc.agreed inc.proto = true) ∧
    ((row.send.una.val < row.ecn.reduced_until.val ∨
        (TcpLayerTier1.eceDataEnd row.send).val ≤ row.ecn.reduced_until.val) →
      reducedThisWindow inc.agreed (entries inc.log) = true) ∧
    (row.state ≠ .TimeWait →
      let tr := entries inc.log
      ∀ i x m, tr[i]? = some (.received x m) → x.d.action = .process →
        x.seg.header.flags.ece = true → ecnMayMark (proj (tr.take i)) = true →
        reducedThisWindow inc.agreed (tr.take i) = false →
        ∀ c, congestionNow (tr.take i) = some c → c.cwnd ≤ c.smss →
        (∀ j, i < j → j < tr.length → ∀ e', tr[j]? = some e' →
          e'.ecnHoldExpiry? = none) →
        row.ecn.timer_hold = true ∧
        min ((x.t : Rat) + rtoAtReaction tcpEndpointConfig.rto inc.agreed tr i)
          (seq.FAR.val : Rat) ≤ (row.timers.retransmit.val : Rat)) ∧
    ((row.send.una.val < row.ecn.reduced_until.val ∨
        (TcpLayerTier1.eceDataEnd row.send).val ≤ row.ecn.reduced_until.val) →
      ∃ off, lastReductionOffset inc.agreed (entries inc.log) = some off ∧
        (row.send.una.val < row.ecn.reduced_until.val →
          sentNew inc.agreed (entries inc.log) ≤ off ∨
          ackedStreamOffset inc.agreed inc.proto +
            (row.ecn.reduced_until.val - row.send.una.val) ≤ off) ∧
        ((TcpLayerTier1.eceDataEnd row.send).val ≤ row.ecn.reduced_until.val →
          sentNew inc.agreed (entries inc.log) ≤ off)) ∧
    row.ecn.reduced_until.val ≤ TcpLayerTier1.ecnReductionCeiling row.send ∧
    MarkerCovers (row.agreed.ecn = .On ∨ row.state = .SynSent) inc.agreed (entries inc.log)
      (TcpLayerTier1.eceDataEnd row.send).val row.send.iss.val row.ecn.reduced_until.val
  owed_sync         : HasFourTuple row.state →
    ∀ r ∈ TcpProtoSpec.owedReplies inc.agreed inc.proto,
      (∃ n, r = .ack n ∧ row.ack_owed = true ∧ le32 n (UInt32.ofNat row.recv.next.val) = true ∧
        (UInt32.ofNat row.recv.next.val - n).toNat + (row.recv.edge.val - row.recv.next.val) <
          2147483648) ∨
      (r = .ackData ∧ row.ack_owed = true ∧ row.send.next = row.send.max ∧
        row.send.una = row.send.max ∧ row.incarnation.resend = conn.Resend.No ∧
        row.send.iss.val < row.send.una.val) ∨
      (r = .synAck ∧ row.send.next = row.send.iss)
  receive_mss_ok    : HasFourTuple row.state → row.agreed.receive_mss.val + 20 ≤ 1480
  path_room         : ∀ e ∈ inc.proto, ∀ t n,
    (e = .pathMtuReduced t n ∨ e = .pathMtuConfirmed t n) →
    TcpProtoSpec.fixedHeaderLen + 12 ≤ n
  syn_unacked_no_text : HasFourTuple row.state → row.send.una = row.send.iss →
    row.state = .FinWait1 → row.send_buffer.len = 0#usize
  -- SYN-RECEIVED only: the FIN-WAIT-1 row a CLOSE in SYN-RECEIVED left takes text at
  -- SND.UNA = ISS (RFC 9293 section 3.10.7.4), moving RCV.NXT past IRS + 1.
  syn_ack_peer_sync : HasFourTuple row.state →
    row.state = .SynReceived →
    row.send.una = row.send.iss →
    ∃ ps, TcpProtoSpec.peerSyn inc.proto = some ps ∧
      UInt32.ofNat row.recv.next.val = ps.seg.header.seq + 1
  ecn_setup_syn_ack : HasFourTuple row.state →
    row.agreed.ecn = .On →
    row.send.una = row.send.iss →
    (TcpProtoSpec.peerSyns inc.proto).any TcpProtoSpec.Segment.isEcnSetupSyn = true
  urgent_sync       : HasFourTuple row.state →
    match urgentEndOffset (entries inc.log) with
    | none => row.send_cold.urgent_active = false
    | some off =>
        (row.send_cold.urgent_active = true →
          row.send_cold.urgent.val = row.send.iss.val + 1 + off) ∧
        (row.send_cold.urgent_active = true ↔ ackedStreamOffset inc.agreed inc.proto < off)
  /-- TIME-WAIT retains its dormant send window and probe bookkeeping while
  incoming ACKs still record their advertised window. -/
  alive_sync        : HasFourTuple row.state →
    row.probes_unanswered.val ≤ keepAlivesUnanswered inc.agreed inc.proto ∧
    (row.idle = conn.Idle.On →
      (∀ r ∈ (rxs inc.proto).filter (fun r => r.d.action == .process), r.t ≤ row.last_heard.val) ∧
      (∀ r ∈ (rxs inc.proto).filter (fun r => r.d.action == .process), r.t ≤ row.keep_alive_from.val) ∧
      (∀ t0, lastKeepAliveTime inc.agreed inc.proto = some t0 →
        t0 ≤ row.keep_alive_from.val)) ∧
    (row.state ≠ .TimeWait →
      ((row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes) ↔
        probesAnswered inc.agreed inc.proto = true)) ∧
    (row.state ≠ .TimeWait →
      ∀ t0, lastKeepAliveTime inc.agreed inc.proto = some t0 → row.last_keep_alive.val = t0)
  ack_allowance_sync : HasFourTuple row.state → row.state ≠ .SynSent →
    row.recv.unacknowledged.val ≤ (ackAllowance inc.agreed inc.proto).1 ∧
    ((ackAllowance inc.agreed inc.proto).2 = true → row.recv.unacknowledged = 0#u8) ∧
    (row.ack_owed = true →
      0 < (ackAllowance inc.agreed inc.proto).1 ∨
      (owedReplies inc.agreed inc.proto).any Reply.isAck = true ∨
      OfferOpens lwB row)
  /-- An ACK owed with no ACK credit left and no owed acknowledgment is a window update owed
  to a RECEIVE that returned octets since the last ACK-bearing segment sent (user.rs
  `consume` owes one only when it freed octets; RFC 5681 section 4.2). -/
  ack_owed_read : HasFourTuple row.state → row.state ≠ .SynSent → row.ack_owed = true →
    (ackAllowance inc.agreed inc.proto).1 = 0 →
    (owedReplies inc.agreed inc.proto).any Reply.isAck = false →
    ReadSinceAck (entries inc.log)
  /-- A running delayed-ACK timer means received text is not yet acknowledged: the
  timer is armed only after `recv.unacknowledged` was raised (`text_taken_delayed`),
  and every write of `unacknowledged := 0` also stops it. -/
  ack_timer_unacked : HasFourTuple row.state → row.state ≠ .SynSent →
    row.timers.ack ≠ seq.FAR → 0 < row.recv.unacknowledged.val
  /-- While our SYN is unacknowledged no zero-window probe was answered:
  `probe_answered := Yes` only in `zwp_acked` after a text segment was sent
  (`retrans.probe_seen`), and no text is sent while `send.una = send.iss`. -/
  syn_probe_unanswered : HasFourTuple row.state → row.send.una = row.send.iss →
    row.probe_answered = conn.Answered.No
  /-- In TIME-WAIT everything we sent is acknowledged: every entry to TIME-WAIT has our
  FIN acknowledged or is `restore_time_wait` (`una := max`), and TIME-WAIT sends only
  ACKs, so `send.max` does not grow. -/
  tw_una_max : row.state = .TimeWait → row.send.una = row.send.max
  /-- TIME-WAIT keeps no pending keepalive probe. -/
  tw_probe_clear : row.state = .TimeWait → row.keep_alive_owed = .No
  /-- TIME-WAIT runs no retransmission timer: entering and restoring TIME-WAIT
  clear every timer but the 2 MSL one, and TIME-WAIT sends only ACKs. -/
  tw_retransmit_clear : row.state = .TimeWait → row.timers.retransmit = seq.FAR
  /-- The Timestamps offer for a future handshake and the RFC 5961 challenge
  ACK limit and interval follow the connection's SET calls. -/
  settings_reads :
    row.settings.offer_timestamps = tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened ∧
    row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
    row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
    row.settings.fin_timeout_ms.val = (settingsNow tcpEndpointConfig (entries inc.log)).finTimeoutMs
  retrans_sync      : HasFourTuple row.state → row.send.una.val < row.send.max.val →
    stalledSince inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) =
      some row.retrans.una_since.val ∧
    (row.idle = conn.Idle.On → row.outstanding_since = row.retrans.una_since) ∧
    (row.send.window = 0#u64 →
      rtoProbeSince inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) =
        (if row.retrans.probe_since = seq.FAR then none else some row.retrans.probe_since.val)) ∧
    (row.retrans.r1_advised = true →
      reportsOn tcpEndpointConfig (entries inc.log) = true →
      ∃ k t, sameR1Stall inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) k
        (entries inc.log).length ∧
        reached inc.agreed ((entries inc.log).take k) (UInt32.ofNat row.send.una.val) t
          (thresholds tcpEndpointConfig inc.agreed ((entries inc.log).take k)
            (UInt32.ofNat row.send.una.val)).1 = true ∧
        (entries inc.log)[k]? = some (.report t .excessiveRetransmission))
  /-- No persist probe is recorded (`retrans.probe_at = FAR`) in LISTEN, or a recorded one
  (set by `sent_zwp`) lies at or below SND.UNA, and while it names SND.UNA that octet is
  outstanding and the specification's probe latch is set: it was sent as the one-octet probe
  at SND.UNA with nothing else outstanding into a zero effective window, and SND.UNA has not
  moved since. Outside TIME-WAIT, which sends no data. -/
  probe_at_sync     : ProbeAtSync row inc.agreed inc.proto
  rto_sync          : HasFourTuple row.state →
    let rt := rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)
    rt.rto ≤ (row.rtt.rto.val : Rat) ∧
    row.rtt.short_syn_timeout = rt.shortSyn
  retrans_timer_ge_lastSend : HasFourTuple row.state →
    row.timers.retransmit ≠ seq.FAR →
    row.send.una.val < row.send.max.val →
    ∀ t0 r0,
      lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log)
        (UInt32.ofNat row.send.una.val) = some (t0, r0) →
      (t0 : Rat) + r0 ≤ (row.timers.retransmit.val : Rat)
  /-- After establishment the RTO an outstanding position's last send recorded is at most
  the RTO now: the send recorded the RTO in force, a timer expiry only raises it (capped), and
  an RTT sample resets both (RFC 6298 sections 2, 5.5); the drop to 3 s at establishment
  (RFC 6298 section 5.7) comes before any position past the SYN is outstanding. -/
  last_send_rto     : HasFourTuple row.state → established inc.agreed inc.proto = true →
    ∀ y t0 r0, outstanding (sndState inc.agreed inc.proto) y = true →
      lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log) y = some (t0, r0) →
      r0 ≤ (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto
  karn_sync         : HasFourTuple row.state →
    (row.karn.active = true →
      let tr := entries inc.log
      row.send.una.val < row.karn.seq.val ∧ row.karn.seq.val ≤ row.send.max.val ∧
      ∃ i s n, i < tr.length ∧ tr[i]? = some (.sent s n) ∧
        s.t = row.karn.sent_at.val ∧
        streamSend inc.agreed (proj (tr.take i)) s.seg = true ∧
        sentOnce inc.agreed tr i s ∧
        occupies s.seg (UInt32.ofNat (row.karn.seq.val - 1)) = true) ∧
    (row.agreed.stamps = .Off → row.karn.active = false →
      let tr := entries inc.log
      ∀ i s n, i < tr.length → tr[i]? = some (.sent s n) →
        streamSend inc.agreed (proj (tr.take i)) s.seg = true →
        sentOnce inc.agreed tr i s →
        ∀ y : Nat, row.send.una.val ≤ y → y < row.send.max.val →
          occupies s.seg (UInt32.ofNat y) = true →
          (∃ k t r, i < k ∧ k < tr.length ∧ tr[k]? = some (.rtt t r)) ∨
          (∃ k e, i < k ∧ k < tr.length ∧ tr[k]? = some e ∧
            match e with
            | .lossDetected _ _ | .timerExpired _ => True
            | .sent z _ => ∃ y', retransmits inc.agreed (proj (tr.take k)) z.seg y' = true
            | _ => False))
  sent_before       : HasFourTuple row.state →
    ∀ y : Nat, textStart row ≤ y →
      y < min (textStart row + row.send_buffer.len.val) (row.send.una.val + 2147483648) →
      TcpProtoSpec.sentBefore inc.agreed inc.proto (UInt32.ofNat y) =
        decide (y < row.send.max.val)
  written_eq        : HasFourTuple row.state →
    TcpProtoSpec.written (entries inc.log) =
      TcpProtoSpec.sentNew inc.agreed (entries inc.log) +
        (textStart row + row.send_buffer.len.val - max row.send.max.val (textStart row))
  send_buf_bytes    : HasFourTuple row.state →
    let s := sendStream (entries inc.log)
    let finAcked : Nat :=
      match row.send.fin with
      | .Sent at' => if at'.val < row.send.una.val then 1 else 0
      | _ => 0
    let off := textStart row - (row.send.iss.val + 1) - finAcked
    s.length = off + row.send_buffer.len.val ∧
    ∀ k, k < row.send_buffer.len.val →
      s[off + k]? = some (ringByteAt lwB row.send_buffer k)
  recv_buf_bytes    : HasFourTuple row.state → row.state ≠ .SynSent →
    let delivered := (receivedStream (entries inc.log)).length
    rcvdData inc.agreed inc.proto = delivered + row.recv_buffer.len.val ∧
    row.recv.next.val - (if row.recv.fin then 1 else 0) =
      row.recv.irs.val + 1 + rcvdData inc.agreed inc.proto ∧
    (row.recv_cold.urgent_signaled = true → row.recv.fin = false →
      row.recv_cold.consumed.val = row.recv.irs.val + 1 + delivered) ∧
    ∀ k, k < row.recv_buffer.len.val →
      let b := ringByteAt lwB row.recv_buffer k
      (peerOctets inc.agreed inc.proto)[delivered + k]? = some (some b) ∧
      (delivered + k, b) ∈ acceptedBytes inc.agreed inc.proto
  recv_early_bytes  : HasFourTuple row.state → row.state ≠ .SynSent →
    ∀ r ∈ TcpLayerSackInv.boardOf (lwE.view row.early.rows) row.early.len,
      ∀ p, r.1 ≤ p → p < r.2 →
        let k := row.recv_buffer.len.val + (p - row.recv.next.val)
        let b := ringByteAt lwB row.recv_buffer k
        (recvOctets inc.agreed inc.proto).held.lookup (UInt32.ofNat p) = some b ∧
        (p - (row.recv.irs.val + 1), b) ∈ acceptedBytes inc.agreed inc.proto
  /-- Every out-of-order run starts above RCV.NXT: the in-order advance drops
  the runs it reaches, and new runs are held only above RCV.NXT. -/
  early_above_next  : HasFourTuple row.state →
    ∀ r ∈ TcpLayerSackInv.boardOf (lwE.view row.early.rows) row.early.len,
      row.recv.next.val < r.1
  /-- A queued FIN is backed by a retained run ending at its position. -/
  kept_fin_backed : HasFourTuple row.state → (keptPeerFin row).isSome = true →
    ∃ r ∈ TcpLayerSackInv.boardOf (lwE.view row.early.rows) row.early.len,
      r.2 = row.recv_cold.early_fin.val
  /-- RCV.UP never falls below IRS + 1, and while no urgent report is
  outstanding the peer's urgent pointer is within the data already delivered. -/
  rx_urgent_floor   : HasFourTuple row.state → row.state ≠ .SynSent → row.recv.fin = false →
    row.recv.irs.val + 1 ≤ row.recv.urgent.val ∧
    (row.recv_cold.urgent_signaled = false →
      ∀ v, rcvUpOffset inc.agreed inc.proto = some v →
        v ≤ (receivedStream (entries inc.log)).length)
  /-- Before ESTABLISHED, crossing SYNs whose options are not settled yet carry our
  window scale offer (every SYN we send offers it), and with timestamps agreed both
  SYNs offered timestamps (RFC 7323 sections 2.2 and 3.2). -/
  crossing_offers   : HasFourTuple row.state → established inc.agreed inc.proto = false →
    TcpProtoSpec.crossingSyns inc.proto = true → TcpProtoSpec.crossingOptionsSettled inc.proto = false →
    (TcpProtoSpec.ourSyns inc.proto).any (fun s => !s.wsValues.isEmpty) = true ∧
    (row.agreed.stamps = .On →
      (TcpProtoSpec.peerSyns inc.proto).any (fun s => !s.tsValues.isEmpty) = true ∧
      (TcpProtoSpec.ourSyns inc.proto).any (fun s => !s.tsValues.isEmpty) = true)
  /-- In the SYN-RECEIVED of a simultaneous open (our initial SYN was sent), until
  the crossed SYN,ACK settles the options, our SYNs carried a Timestamps option
  exactly when the offer pinned for this handshake is on (RFC 7323 section 3.2). -/
  syn_recv_crossing_offer : row.state = .SynReceived → row.send_cold.crossing ≠ .Settled →
    (TcpProtoSpec.ourSyns inc.proto).any (·.isInitialSyn) = true →
    (TcpProtoSpec.ourSyns inc.proto).any (fun s => !s.tsValues.isEmpty) =
      TcpLayerUser.connSynTimestampOffer row
  /-- FIN-WAIT-1 or CLOSING before our SYN is acknowledged: the FIN has gone.
  CLOSE in SYN-RECEIVED queues the FIN and stays there until it is sent
  (`after_fin_sent`) or the SYN is acknowledged (RFC 9293 section 3.10.4), and
  CLOSING is entered only from FIN-WAIT-1. -/
  syn_unacked_fin_sent : HasFourTuple row.state → row.send.una = row.send.iss →
    (row.state = .FinWait1 ∨ row.state = .Closing) → row.send.fin ≠ conn.Fin.Queued
  /-- Until the peer's FIN is taken, a FIN kept ahead of RCV.NXT lies below the
  right window edge: `hold_fin` keeps one only inside the window, the edge never
  falls, and a new incarnation starts with none kept (RFC 9293 section 3.10.7.4);
  in SYN-SENT no segment is held. -/
  early_fin_below_edge : HasFourTuple row.state → row.recv.fin = false →
    row.recv_cold.early_fin = seq.FAR ∨
      (row.state ≠ .SynSent ∧ row.recv_cold.early_fin.val < row.recv.edge.val)
  /-- Outside SYN-SENT and before our SYN is acknowledged, without crossing SYNs every SYN
  of ours is a `<SYN,ACK>` (SYN-RECEIVED is entered from SYN-SENT only by a crossing `<SYN>`,
  RFC 9293 section 3.10.7.3), and it carries a Window Scale option exactly when scaling is
  agreed on the row (RFC 7323 section 2.2: the `<SYN,ACK>` answers the peer's offer). -/
  syn_unacked_syn_acks : HasFourTuple row.state → row.send.una = row.send.iss →
    row.state ≠ .SynSent → TcpProtoSpec.crossingSyns inc.proto = false →
    ∀ s ∈ TcpProtoSpec.ourSyns inc.proto, s.isSynAck = true ∧
      (s.wsValues.isEmpty = true ↔ row.agreed.scaling = conn.Scaling.Off)
  /-- Our first SYN,ACK went after SYN-SENT and carried a Timestamps option exactly when the
  agreement has them: only `agree` (the accept of a LISTEN SYN, or a SYN in SYN-SENT) sets
  them, before any SYN,ACK of ours, and nothing changes them after (RFC 7323 section 3.2). -/
  syn_ack_ts_stamps : HasFourTuple row.state →
    ∀ s, (TcpProtoSpec.ourSyns inc.proto).find? (·.isSynAck) = some s →
      row.state ≠ .SynSent ∧
      (!s.tsValues.isEmpty) = (match row.agreed.stamps with | .On => true | .Off => false)
  /-- In SYN-SENT RCV.NXT and the right edge are where OPEN put them (`seq.CYCLE`): our SYN
  carries no ACK, so sending it offers no window that moves the edge (output.rs `sent`). -/
  syn_sent_edge : row.state = .SynSent → row.recv.next = seq.CYCLE ∧ row.recv.edge = row.recv.next
  /-- Before any SYN of ours on a passive open, the Timestamps agreement is the offer in
  effect when the first peer SYN was accepted together with that SYN's option (RFC 7323
  section 3.2): `agree` at the listener's accept sets it, and nothing changes it before
  our `<SYN,ACK>`. -/
  syn_ack_ts_offer : HasFourTuple row.state → row.send.una = row.send.iss →
    row.state ≠ .SynSent → TcpProtoSpec.ourSyns inc.proto = [] →
    ∀ syn, TcpProtoSpec.peerInitialSyn inc.proto = some syn →
      ∃ pre e, (prefixes (entries inc.log)).find? synTakenPe = some (pre, e) ∧
        (match row.agreed.stamps with | .On => true | .Off => false) =
          (tsOfferSetting inc.agreed pre inc.start.isReopened && !syn.tsValues.isEmpty)
  /-- The arrivals still waiting for our acknowledgment left RCV.NXT where it has not moved
  back from and less than half a cycle before the right edge (`UnackedRxLe`). -/
  unacked_rx_le : UnackedRxLe row.state row.recv.next.val row.recv.edge.val inc.agreed inc.proto
  /-- Every congestion or CWR response trigger in the log is followed by its record
  (`StreamClosed`). -/
  stream_closed : StreamClosed (network inc.pair) inc.agreed (entries inc.log)
  /-- The run at `early_last` holds every octet of the newest segment at or past RCV.NXT that
  did not advance the Acknowledgment Number: `hold_early` names the run it adds or merges the
  segment into (RFC 2018 section 4, the first SACK block). -/
  early_last_newest : EarlyLastNewest lwE row inc
  /-- A relinquished live name has its release and setting in the incarnation log. -/
  orphan_release : HasFourTuple row.state → row.state ≠ .TimeWait →
    row.send.fin ≠ .None → row.orphaned = true → OrphanReleaseRecorded row (entries inc.log)
  /-- When a keep-alive is owed after unanswered probes, every processed arrival precedes the
  row's clock by at least `keep_alive_ms` (`set_user_timeout` can bump `last_heard`, so this
  holds directly against `rxs` instead of `last_heard`). -/
  ka_owed_rxs_due : HasFourTuple row.state →
    row.keep_alive_owed = conn.KeepAlive.Owed →
    row.send.max = row.send.una →
    0 < row.probes_unanswered.val →
    ∀ r ∈ (rxs inc.proto).filter (fun r => r.d.action == .process),
      r.t + row.keep_alive_ms.val ≤ row.now.val
  /-- The shared per-incarnation invalid/challenge ACK pacing timestamp matches
  `TcpProtoSpec.invalidAckAt` under `tcpLocalConfigOf`. -/
  invalid_ack_sync  : HasFourTuple row.state →
    ∀ (rb : Usize) (k : Std.Array U8 32#usize),
      match TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb k) inc.agreed inc.proto with
      | none => row.incarnation.recv_cold.invalid_ack_at = seq.FAR
      | some t => row.incarnation.recv_cold.invalid_ack_at.val = t

/-- `syn_ack_ts_offer` for a row with the old row's state, SND.UNA, ISS and Timestamps
agreement after a step that appends entries and keeps our SYNs and the first accepted peer SYN. -/
theorem syn_ack_ts_offer_of_append' {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c row : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft0 : HasFourTuple row.state → HasFourTuple c.state)
    (hns0 : row.state ≠ .SynSent → c.state ≠ .SynSent)
    (hag : row.agreed.stamps = c.agreed.stamps) (hu : row.send.una = c.send.una)
    (hi : row.send.iss = c.send.iss)
    (hos : TcpProtoSpec.ourSyns inc'.proto = TcpProtoSpec.ourSyns inc.proto)
    (hpi : TcpProtoSpec.peerInitialSyn inc'.proto = TcpProtoSpec.peerInitialSyn inc.proto)
    (hent : ∃ X, entries inc'.log = entries inc.log ++ X) :
    HasFourTuple row.state → row.send.una = row.send.iss →
    row.state ≠ .SynSent → TcpProtoSpec.ourSyns inc'.proto = [] →
    ∀ syn, TcpProtoSpec.peerInitialSyn inc'.proto = some syn →
      ∃ pre e, (prefixes (entries inc'.log)).find? synTakenPe = some (pre, e) ∧
        (match row.agreed.stamps with | .On => true | .Off => false) =
          (tsOfferSetting inc'.agreed pre inc'.start.isReopened && !syn.tsValues.isEmpty) := by
  intro hft hun hns hnil syn hp
  replace hft := hft0 hft
  replace hns := hns0 hns
  rw [hu, hi] at hun
  rw [hos] at hnil
  rw [hpi] at hp
  obtain ⟨pre, e, hf, hv⟩ := hm.syn_ack_ts_offer hft hun hns hnil syn hp
  obtain ⟨X, hX⟩ := hent
  refine ⟨pre, e, by rw [hX]; exact synTaken_find_append hf, ?_⟩
  rw [hag]
  simpa only [tsOfferSetting] using hv

theorem syn_ack_ts_offer_of_append {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c row : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hst : row.state = c.state)
    (hag : row.agreed.stamps = c.agreed.stamps) (hu : row.send.una = c.send.una)
    (hi : row.send.iss = c.send.iss)
    (hos : TcpProtoSpec.ourSyns inc'.proto = TcpProtoSpec.ourSyns inc.proto)
    (hpi : TcpProtoSpec.peerInitialSyn inc'.proto = TcpProtoSpec.peerInitialSyn inc.proto)
    (hent : ∃ X, entries inc'.log = entries inc.log ++ X) :
    HasFourTuple row.state → row.send.una = row.send.iss →
    row.state ≠ .SynSent → TcpProtoSpec.ourSyns inc'.proto = [] →
    ∀ syn, TcpProtoSpec.peerInitialSyn inc'.proto = some syn →
      ∃ pre e, (prefixes (entries inc'.log)).find? synTakenPe = some (pre, e) ∧
        (match row.agreed.stamps with | .On => true | .Off => false) =
          (tsOfferSetting inc'.agreed pre inc'.start.isReopened && !syn.tsValues.isEmpty) :=
  syn_ack_ts_offer_of_append' hm (fun h => hst ▸ h) (fun h => hst ▸ h) hag hu hi hos hpi hent

/-- `syn_ack_ts_offer` holds while we have sent a SYN. -/
theorem syn_ack_ts_offer_of_ourSyns_ne {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc' : Inc Msg}
    (hne : TcpProtoSpec.ourSyns inc'.proto ≠ []) :
    HasFourTuple row.state → row.send.una = row.send.iss →
    row.state ≠ .SynSent → TcpProtoSpec.ourSyns inc'.proto = [] →
    ∀ syn, TcpProtoSpec.peerInitialSyn inc'.proto = some syn →
      ∃ pre e, (prefixes (entries inc'.log)).find? synTakenPe = some (pre, e) ∧
        (match row.agreed.stamps with | .On => true | .Off => false) =
          (tsOfferSetting inc'.agreed pre inc'.start.isReopened && !syn.tsValues.isEmpty) :=
  fun _ _ _ hnil => absurd hnil hne

/-- `syn_ack_ts_offer` holds before any peer SYN is accepted. -/
theorem syn_ack_ts_offer_of_peer_none {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc' : Inc Msg}
    (hnone : TcpProtoSpec.peerInitialSyn inc'.proto = none) :
    HasFourTuple row.state → row.send.una = row.send.iss →
    row.state ≠ .SynSent → TcpProtoSpec.ourSyns inc'.proto = [] →
    ∀ syn, TcpProtoSpec.peerInitialSyn inc'.proto = some syn →
      ∃ pre e, (prefixes (entries inc'.log)).find? synTakenPe = some (pre, e) ∧
        (match row.agreed.stamps with | .On => true | .Off => false) =
          (tsOfferSetting inc'.agreed pre inc'.start.isReopened && !syn.tsValues.isEmpty) :=
  fun _ _ _ _ syn hp => by rw [hnone] at hp; cases hp

/-- `syn_ack_ts_stamps` for a row with the old row's state and Timestamps agreement after a
step that sends no SYN. -/
theorem syn_ack_ts_stamps_of_same {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c row : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hst : row.state = c.state)
    (hag : row.agreed.stamps = c.agreed.stamps)
    (hsyns : TcpProtoSpec.ourSyns inc'.proto = TcpProtoSpec.ourSyns inc.proto) :
    HasFourTuple row.state →
      ∀ s, (TcpProtoSpec.ourSyns inc'.proto).find? (·.isSynAck) = some s →
        row.state ≠ .SynSent ∧
        (!s.tsValues.isEmpty) = (match row.agreed.stamps with | .On => true | .Off => false) := by
  intro hft s hf
  rw [hsyns] at hf
  rw [hst] at hft ⊢
  rw [hag]
  exact hm.syn_ack_ts_stamps hft s hf

/-- `syn_ack_ts_stamps` for a row past SYN-SENT with the old row's Timestamps agreement after a
step that sends no SYN. -/
theorem syn_ack_ts_stamps_of_live {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c row : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hns : row.state ≠ .SynSent) (hag : row.agreed.stamps = c.agreed.stamps)
    (hsyns : TcpProtoSpec.ourSyns inc'.proto = TcpProtoSpec.ourSyns inc.proto) :
    HasFourTuple row.state →
      ∀ s, (TcpProtoSpec.ourSyns inc'.proto).find? (·.isSynAck) = some s →
        row.state ≠ .SynSent ∧
        (!s.tsValues.isEmpty) = (match row.agreed.stamps with | .On => true | .Off => false) := by
  intro _ s hf
  rw [hsyns] at hf
  rw [hag]
  exact ⟨hns, (hm.syn_ack_ts_stamps hft s hf).2⟩

/-- `syn_ack_ts_stamps` holds while we have sent no SYN. -/
theorem syn_ack_ts_stamps_of_nil {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc' : Inc Msg}
    (hsyns : TcpProtoSpec.ourSyns inc'.proto = []) :
    HasFourTuple row.state →
      ∀ s, (TcpProtoSpec.ourSyns inc'.proto).find? (·.isSynAck) = some s →
        row.state ≠ .SynSent ∧
        (!s.tsValues.isEmpty) = (match row.agreed.stamps with | .On => true | .Off => false) := by
  intro _ s hf
  rw [hsyns] at hf
  cases hf

/-- A SYN-SENT row has sent no SYN,ACK, so `syn_ack_ts_stamps` holds for any row after a step
that sends no SYN. -/
theorem syn_ack_ts_stamps_of_synSent {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn Bf Rn} {row : conn.Conn Bf Rn}
    {inc inc' : Inc Msg}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hst : c.state = .SynSent)
    (hsyns : TcpProtoSpec.ourSyns inc'.proto = TcpProtoSpec.ourSyns inc.proto) :
    HasFourTuple row.state →
      ∀ s, (TcpProtoSpec.ourSyns inc'.proto).find? (·.isSynAck) = some s →
        row.state ≠ .SynSent ∧
        (!s.tsValues.isEmpty) = (match row.agreed.stamps with | .On => true | .Off => false) := by
  intro _ s hf
  rw [hsyns] at hf
  exact ((hm.syn_ack_ts_stamps (by rw [hst]; trivial) s hf).1 hst).elim

section InvalidAckSyncHelpers
variable {Bf Rn : Type}

/-- When `invalid_ack_sync` holds and the row's clock is below `FAR`, the native
500 ms pacing check agrees with `TcpProtoSpec.invalidAckPaced`. -/
theorem invalidAckWithinPace_eq_paced {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hsync : HasFourTuple row.state →
      ∀ (rb : Usize) (key : Std.Array U8 32#usize),
        match TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb key) inc.agreed inc.proto with
        | none => row.incarnation.recv_cold.invalid_ack_at = seq.FAR
        | some t => row.incarnation.recv_cold.invalid_ack_at.val = t)
    (four : HasFourTuple row.state) (hnow : row.now.val < seq.FAR.val)
    (rb : Usize) (key : Std.Array U8 32#usize) {t : Nat} (ht : t = row.now.val) :
    TcpEffect.invalidAckWithinPace row =
      TcpProtoSpec.invalidAckPaced (tcpLocalConfigOf rb key) inc.agreed inc.proto t := by
  have h := hsync four rb key
  unfold TcpEffect.invalidAckWithinPace TcpProtoSpec.invalidAckPaced
  have hcfg : (tcpLocalConfigOf rb key).invalidAckPaceMs = some 500 := rfl
  rw [hcfg, conn.INVALID_RATELIMIT_MS_val, ht]
  cases hat : TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb key) inc.agreed inc.proto with
  | none =>
    rw [hat] at h
    rw [h]
    simp [Nat.not_le.mpr hnow]
  | some u =>
    rw [hat] at h
    rw [h]
    by_cases hle : u ≤ row.now.val <;> by_cases hlt : row.now.val - u < 500 <;> simp [hle, hlt]

/-- `invalid_ack_sync` across an arrival that is not pacing-eligible and keeps
`invalid_ack_at`. -/
theorem invalidAckSync_snoc_ineligible {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Rx}
    (hsync : HasFourTuple row.state →
      ∀ (rb : Usize) (key : Std.Array U8 32#usize),
        match TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb key) inc.agreed inc.proto with
        | none => row.incarnation.recv_cold.invalid_ack_at = seq.FAR
        | some t => row.incarnation.recv_cold.invalid_ack_at.val = t)
    (hfour : HasFourTuple row'.state → HasFourTuple row.state)
    (hat : row'.incarnation.recv_cold.invalid_ack_at = row.incarnation.recv_cold.invalid_ack_at)
    (hag : inc'.agreed = inc.agreed) (hproto : inc'.proto = inc.proto ++ [.received x])
    (hinelig : ∀ (rb : Usize) (key : Std.Array U8 32#usize),
      TcpProtoSpec.invalidAckPaceEligible (tcpLocalConfigOf rb key) inc.agreed inc.proto x = false) :
    HasFourTuple row'.state →
      ∀ (rb : Usize) (key : Std.Array U8 32#usize),
        match TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb key) inc'.agreed inc'.proto with
        | none => row'.incarnation.recv_cold.invalid_ack_at = seq.FAR
        | some t => row'.incarnation.recv_cold.invalid_ack_at.val = t := by
  intro four' rb key
  rw [hag, hproto, hat, TcpProtoSpec.invalidAckAt_snoc _ _ 500 rfl]
  simp only [TcpProtoSpec.invalidAckAtStep, hinelig rb key, Bool.false_eq_true, ↓reduceIte]
  exact hsync (hfour four') rb key

/-- `invalid_ack_sync` across a pacing-eligible arrival that updates
`invalid_ack_at` via `invalid_ack_paced(0)`. -/
theorem invalidAckSync_snoc_eligible {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Rx}
    (hsync : HasFourTuple row.state →
      ∀ (rb : Usize) (key : Std.Array U8 32#usize),
        match TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb key) inc.agreed inc.proto with
        | none => row.incarnation.recv_cold.invalid_ack_at = seq.FAR
        | some t => row.incarnation.recv_cold.invalid_ack_at.val = t)
    (hfour : HasFourTuple row'.state → HasFourTuple row.state)
    (hnow : row.now.val < seq.FAR.val) (ht : x.t = row.now.val)
    (hat : row'.incarnation.recv_cold.invalid_ack_at =
      if TcpEffect.invalidAckWithinPace row then row.incarnation.recv_cold.invalid_ack_at else row.now)
    (hag : inc'.agreed = inc.agreed) (hproto : inc'.proto = inc.proto ++ [.received x])
    (helig : ∀ (rb : Usize) (key : Std.Array U8 32#usize),
      TcpProtoSpec.invalidAckPaceEligible (tcpLocalConfigOf rb key) inc.agreed inc.proto x = true) :
    HasFourTuple row'.state →
      ∀ (rb : Usize) (key : Std.Array U8 32#usize),
        match TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb key) inc'.agreed inc'.proto with
        | none => row'.incarnation.recv_cold.invalid_ack_at = seq.FAR
        | some t => row'.incarnation.recv_cold.invalid_ack_at.val = t := by
  intro four' rb key
  have four := hfour four'
  have hprev := hsync four rb key
  rw [hag, hproto, hat, TcpProtoSpec.invalidAckAt_snoc _ _ 500 rfl]
  simp only [TcpProtoSpec.invalidAckAtStep, helig rb key, ↓reduceIte]
  cases hpre : TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb key) inc.agreed inc.proto with
  | none =>
    rw [hpre] at hprev
    have hwf : TcpEffect.invalidAckWithinPace row = false := by
      unfold TcpEffect.invalidAckWithinPace
      rw [hprev]; simp [Nat.not_le.mpr hnow]
    simp [hwf, ht]
  | some u =>
    rw [hpre] at hprev
    have hw_eq : TcpEffect.invalidAckWithinPace row = (decide (u ≤ x.t) && decide (x.t - u < 500)) := by
      unfold TcpEffect.invalidAckWithinPace
      rw [hprev, conn.INVALID_RATELIMIT_MS_val, ht]
      by_cases h1 : u ≤ row.now.val <;> by_cases h2 : row.now.val - u < 500 <;> simp [h1, h2]
    rw [hw_eq]
    by_cases hcond : (decide (u ≤ x.t) && decide (x.t - u < 500)) = true
    · simp only [hcond, ↓reduceIte]
      exact hprev
    · have hcondF : (decide (u ≤ x.t) && decide (x.t - u < 500)) = false := Bool.eq_false_iff.mpr hcond
      simp only [hcondF, Bool.false_eq_true, ↓reduceIte]
      exact ht.symm

/-- `invalid_ack_sync` across any arrival whose post-step `invalid_ack_at`
follows the pacing-eligibility rule. -/
theorem invalidAckSync_snoc_received {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Rx}
    (hsync : HasFourTuple row.state →
      ∀ (rb : Usize) (key : Std.Array U8 32#usize),
        match TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb key) inc.agreed inc.proto with
        | none => row.incarnation.recv_cold.invalid_ack_at = seq.FAR
        | some t => row.incarnation.recv_cold.invalid_ack_at.val = t)
    (hfour : HasFourTuple row'.state → HasFourTuple row.state)
    (hnow : row.now.val < seq.FAR.val) (ht : x.t = row.now.val)
    (hag : inc'.agreed = inc.agreed) (hproto : inc'.proto = inc.proto ++ [.received x])
    (hat : ∀ (rb : Usize) (key : Std.Array U8 32#usize),
      row'.incarnation.recv_cold.invalid_ack_at =
        if TcpProtoSpec.invalidAckPaceEligible (tcpLocalConfigOf rb key) inc.agreed inc.proto x &&
            !TcpEffect.invalidAckWithinPace row then
          row.now
        else row.incarnation.recv_cold.invalid_ack_at) :
    HasFourTuple row'.state →
      ∀ (rb : Usize) (key : Std.Array U8 32#usize),
        match TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb key) inc'.agreed inc'.proto with
        | none => row'.incarnation.recv_cold.invalid_ack_at = seq.FAR
        | some t => row'.incarnation.recv_cold.invalid_ack_at.val = t := by
  intro four' rb key
  cases hel : TcpProtoSpec.invalidAckPaceEligible (tcpLocalConfigOf rb key) inc.agreed inc.proto x
  · have hat' := hat rb key
    rw [hel, Bool.false_and] at hat'
    simp only [Bool.false_eq_true, ↓reduceIte] at hat'
    rw [hag, hproto, hat', TcpProtoSpec.invalidAckAt_snoc _ _ 500 rfl]
    simp only [TcpProtoSpec.invalidAckAtStep, hel, Bool.false_eq_true, ↓reduceIte]
    exact hsync (hfour four') rb key
  · have hat' := hat rb key
    rw [hel, Bool.true_and] at hat'
    have hat'' : row'.incarnation.recv_cold.invalid_ack_at =
        if TcpEffect.invalidAckWithinPace row then row.incarnation.recv_cold.invalid_ack_at else row.now := by
      rw [hat']
      cases TcpEffect.invalidAckWithinPace row <;> rfl
    have hprev := hsync (hfour four') rb key
    rw [hag, hproto, hat'', TcpProtoSpec.invalidAckAt_snoc _ _ 500 rfl]
    simp only [TcpProtoSpec.invalidAckAtStep, hel, ↓reduceIte]
    cases hpre : TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb key) inc.agreed inc.proto with
    | none =>
      rw [hpre] at hprev
      have hwf : TcpEffect.invalidAckWithinPace row = false := by
        unfold TcpEffect.invalidAckWithinPace
        rw [hprev]; simp [Nat.not_le.mpr hnow]
      simp [hwf, ht]
    | some u =>
      rw [hpre] at hprev
      have hw_eq : TcpEffect.invalidAckWithinPace row = (decide (u ≤ x.t) && decide (x.t - u < 500)) := by
        unfold TcpEffect.invalidAckWithinPace
        rw [hprev, conn.INVALID_RATELIMIT_MS_val, ht]
        by_cases h1 : u ≤ row.now.val <;> by_cases h2 : row.now.val - u < 500 <;> simp [h1, h2]
      rw [hw_eq]
      by_cases hcond : (decide (u ≤ x.t) && decide (x.t - u < 500)) = true
      · simp only [hcond, ↓reduceIte]
        exact hprev
      · have hcondF : (decide (u ≤ x.t) && decide (x.t - u < 500)) = false := Bool.eq_false_iff.mpr hcond
        simp only [hcondF, Bool.false_eq_true, ↓reduceIte]
        exact ht.symm

/-- `invalid_ack_sync` across any arrival appended directly to `inc.proto`. -/
theorem invalidAckSync_snoc_received_proto {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx}
    (hsync : HasFourTuple row.state →
      ∀ (rb : Usize) (key : Std.Array U8 32#usize),
        match TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb key) inc.agreed inc.proto with
        | none => row.incarnation.recv_cold.invalid_ack_at = seq.FAR
        | some t => row.incarnation.recv_cold.invalid_ack_at.val = t)
    (four : HasFourTuple row.state)
    (hnow : row.now.val < seq.FAR.val) (ht : x.t = row.now.val)
    (hat : ∀ (rb : Usize) (key : Std.Array U8 32#usize),
      row'.incarnation.recv_cold.invalid_ack_at =
        if TcpProtoSpec.invalidAckPaceEligible (tcpLocalConfigOf rb key) inc.agreed inc.proto x &&
            !TcpEffect.invalidAckWithinPace row then
          row.now
        else row.incarnation.recv_cold.invalid_ack_at) :
    ∀ (rb : Usize) (key : Std.Array U8 32#usize),
      match TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb key) inc.agreed (inc.proto ++ [.received x]) with
      | none => row'.incarnation.recv_cold.invalid_ack_at = seq.FAR
      | some t => row'.incarnation.recv_cold.invalid_ack_at.val = t := by
  intro rb key
  have hprev := hsync four rb key
  cases hel : TcpProtoSpec.invalidAckPaceEligible (tcpLocalConfigOf rb key) inc.agreed inc.proto x
  · have hat' := hat rb key
    rw [hel, Bool.false_and] at hat'
    simp only [Bool.false_eq_true, ↓reduceIte] at hat'
    rw [hat', TcpProtoSpec.invalidAckAt_snoc _ _ 500 rfl]
    simp only [TcpProtoSpec.invalidAckAtStep, hel, Bool.false_eq_true, ↓reduceIte]
    exact hprev
  · have hat' := hat rb key
    rw [hel, Bool.true_and] at hat'
    have hat'' : row'.incarnation.recv_cold.invalid_ack_at =
        if TcpEffect.invalidAckWithinPace row then row.incarnation.recv_cold.invalid_ack_at else row.now := by
      rw [hat']
      cases TcpEffect.invalidAckWithinPace row <;> rfl
    rw [hat'', TcpProtoSpec.invalidAckAt_snoc _ _ 500 rfl]
    simp only [TcpProtoSpec.invalidAckAtStep, hel, ↓reduceIte]
    cases hpre : TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb key) inc.agreed inc.proto with
    | none =>
      rw [hpre] at hprev
      have hwf : TcpEffect.invalidAckWithinPace row = false := by
        unfold TcpEffect.invalidAckWithinPace
        rw [hprev]; simp [Nat.not_le.mpr hnow]
      simp [hwf, ht]
    | some u =>
      rw [hpre] at hprev
      have hw_eq : TcpEffect.invalidAckWithinPace row = (decide (u ≤ x.t) && decide (x.t - u < 500)) := by
        unfold TcpEffect.invalidAckWithinPace
        rw [hprev, conn.INVALID_RATELIMIT_MS_val, ht]
        by_cases h1 : u ≤ row.now.val <;> by_cases h2 : row.now.val - u < 500 <;> simp [h1, h2]
      rw [hw_eq]
      by_cases hcond : (decide (u ≤ x.t) && decide (x.t - u < 500)) = true
      · simp only [hcond, ↓reduceIte]
        exact hprev
      · have hcondF : (decide (u ≤ x.t) && decide (x.t - u < 500)) = false := Bool.eq_false_iff.mpr hcond
        simp only [hcondF, Bool.false_eq_true, ↓reduceIte]
        exact ht.symm

/-- `invalid_ack_sync` for a non-receive event appended to `inc.proto` with
unchanged `invalid_ack_at`. -/
theorem invalidAckSync_of_nonReceived {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {e : TcpProtoSpec.Event}
    (hsync : HasFourTuple row.state →
      ∀ (rb : Usize) (key : Std.Array U8 32#usize),
        match TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb key) inc.agreed inc.proto with
        | none => row.incarnation.recv_cold.invalid_ack_at = seq.FAR
        | some t => row.incarnation.recv_cold.invalid_ack_at.val = t)
    (hfour : HasFourTuple row'.state → HasFourTuple row.state)
    (hat : row'.incarnation.recv_cold.invalid_ack_at = row.incarnation.recv_cold.invalid_ack_at)
    (hag : inc'.agreed = inc.agreed) (hproto : inc'.proto = inc.proto ++ [e])
    (hne : ∀ x, e ≠ .received x) :
    HasFourTuple row'.state →
      ∀ (rb : Usize) (key : Std.Array U8 32#usize),
        match TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb key) inc'.agreed inc'.proto with
        | none => row'.incarnation.recv_cold.invalid_ack_at = seq.FAR
        | some t => row'.incarnation.recv_cold.invalid_ack_at.val = t := by
  intro four' rb key
  rw [hag, hproto, hat, TcpProtoSpec.invalidAckAt_snoc_nonReceived _ _ _ _ hne]
  exact hsync (hfour four') rb key

/-- When no peer SYN has been processed yet (`peerSyn p = none`), no prefix is in
`synReceived` or `synchronized`, so `invalidAckAt` is `none`. -/
theorem invalidAckAt_of_peerSyn_none (cfg : LocalConfig) (a : Agreed) (p : List Event)
    (h : TcpProtoSpec.peerSyn p = none) :
    TcpProtoSpec.invalidAckAt cfg a p = none := by
  induction p using List.reverseRecOn with
  | nil => exact TcpProtoSpec.invalidAckAt_nil cfg a
  | append_singleton init e ih =>
    have hinit : TcpProtoSpec.peerSyn init = none := by
      unfold TcpProtoSpec.peerSyn at h ⊢
      have hr : TcpProtoSpec.rxs (init ++ [e]) = TcpProtoSpec.rxs init ++ TcpProtoSpec.rxs [e] := by
        simp [TcpProtoSpec.rxs, List.filterMap_append]
      rw [hr, List.find?_append] at h
      cases hf : (TcpProtoSpec.rxs init).find? (fun r => r.seg.isSyn && r.d.action == .process) with
      | none => rfl
      | some v => rw [hf] at h; cases h
    cases hpace : cfg.invalidAckPaceMs with
    | none => unfold TcpProtoSpec.invalidAckAt; rw [hpace]
    | some pace =>
      rw [TcpProtoSpec.invalidAckAt_snoc cfg a pace hpace, ih hinit]
      cases e with
      | received x =>
        have hph : TcpProtoSpec.phase a init ≠ .synReceived ∧ TcpProtoSpec.phase a init ≠ .synchronized := by
          unfold TcpProtoSpec.phase TcpProtoSpec.established
          rw [hinit]
          simp only [Option.isSome_none, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
          split <;> exact ⟨by decide, by decide⟩
        unfold TcpProtoSpec.invalidAckAtStep TcpProtoSpec.invalidAckPaceEligible
        have h1 : (TcpProtoSpec.phase a init == .synReceived || TcpProtoSpec.phase a init == .synchronized) = false := by
          cases hph0 : TcpProtoSpec.phase a init with
          | start | synSent => rfl
          | synReceived => exact absurd hph0 hph.1
          | synchronized => exact absurd hph0 hph.2
        simp [h1]
      | _ => rfl

/-- One event appended after a prefix with `peerSyn p = none` still leaves
`invalidAckAt` at `none`. -/
theorem invalidAckAt_snoc_of_peerSyn_none (cfg : LocalConfig) (a : Agreed) (p : List Event)
    (e : Event) (h : TcpProtoSpec.peerSyn p = none) :
    TcpProtoSpec.invalidAckAt cfg a (p ++ [e]) = none := by
  cases hpace : cfg.invalidAckPaceMs with
  | none => unfold TcpProtoSpec.invalidAckAt; rw [hpace]
  | some pace =>
    rw [TcpProtoSpec.invalidAckAt_snoc cfg a pace hpace, invalidAckAt_of_peerSyn_none cfg a p h]
    cases e with
    | received x =>
      have hph : TcpProtoSpec.phase a p ≠ .synReceived ∧ TcpProtoSpec.phase a p ≠ .synchronized := by
        unfold TcpProtoSpec.phase TcpProtoSpec.established
        rw [h]
        simp only [Option.isSome_none, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        split <;> exact ⟨by decide, by decide⟩
      unfold TcpProtoSpec.invalidAckAtStep TcpProtoSpec.invalidAckPaceEligible
      have h1 : (TcpProtoSpec.phase a p == .synReceived || TcpProtoSpec.phase a p == .synchronized) = false := by
        cases hph0 : TcpProtoSpec.phase a p with
        | start | synSent => rfl
        | synReceived => exact absurd hph0 hph.1
        | synchronized => exact absurd hph0 hph.2
      simp [h1]
    | _ => rfl

/-- `invalidAckAt` of a single received segment (before any peer SYN was
processed) is `none`. -/
theorem invalidAckAt_singleton_received (cfg : LocalConfig) (a : Agreed) (x : Rx) :
    TcpProtoSpec.invalidAckAt cfg a [.received x] = none := by
  cases hpace : cfg.invalidAckPaceMs with
  | none => unfold TcpProtoSpec.invalidAckAt; rw [hpace]
  | some pace =>
    rw [show ([.received x] : List Event) = [] ++ [.received x] from rfl,
      TcpProtoSpec.invalidAckAt_snoc cfg a pace hpace, TcpProtoSpec.invalidAckAt_nil]
    simp [TcpProtoSpec.invalidAckAtStep, TcpProtoSpec.invalidAckPaceEligible,
      TcpProtoSpec.phase, TcpProtoSpec.established, TcpProtoSpec.peerSyn, TcpProtoSpec.rxs,
      TcpProtoSpec.ourSyns, TcpProtoSpec.txs]

/-- Appending events that contain no `.received` leaves `invalidAckAt` unchanged. -/
theorem invalidAckAt_append_nonReceived (cfg : LocalConfig) (a : Agreed)
    (p es : List Event) (hne : ∀ e ∈ es, ∀ x, e ≠ .received x) :
    TcpProtoSpec.invalidAckAt cfg a (p ++ es) = TcpProtoSpec.invalidAckAt cfg a p := by
  induction es generalizing p with
  | nil => simp
  | cons e tl ih =>
    rw [show p ++ e :: tl = (p ++ [e]) ++ tl by simp,
      ih (p ++ [e]) (fun e' he' => hne e' (List.mem_cons_of_mem e he')),
      TcpProtoSpec.invalidAckAt_snoc_nonReceived cfg a p e (hne e (List.mem_cons_self ..))]

/-- A processed arrival (`action = .process`) is never pacing-eligible. -/
theorem invalidAckPaceEligible_of_process (cfg : LocalConfig) (a : Agreed) (p : List Event)
    (x : Rx) (hproc : x.d.action = .process) :
    TcpProtoSpec.invalidAckPaceEligible cfg a p x = false := by
  unfold TcpProtoSpec.invalidAckPaceEligible
  simp [hproc]

/-- Appending a processed arrival and non-received reactions leaves `invalidAckAt` unchanged. -/
theorem invalidAckAt_append_process_nonReceived (cfg : LocalConfig) (a : Agreed)
    (p es : List Event) (x : Rx) (hproc : x.d.action = .process)
    (hne : ∀ e ∈ es, ∀ y, e ≠ .received y) :
    TcpProtoSpec.invalidAckAt cfg a (p ++ [.received x] ++ es) = TcpProtoSpec.invalidAckAt cfg a p := by
  have h1 := invalidAckAt_append_nonReceived cfg a (p ++ [.received x]) es hne
  rw [h1]
  cases hpace : cfg.invalidAckPaceMs with
  | none => simp [TcpProtoSpec.invalidAckAt, hpace]
  | some pace =>
    rw [TcpProtoSpec.invalidAckAt_snoc cfg a pace hpace]
    simp [TcpProtoSpec.invalidAckAtStep, invalidAckPaceEligible_of_process cfg a p x hproc]

end InvalidAckSyncHelpers

end TcpLayerTopInv
