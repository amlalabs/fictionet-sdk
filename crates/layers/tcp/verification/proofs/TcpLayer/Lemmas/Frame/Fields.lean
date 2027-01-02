import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

/-! # The fields of `RowMatchesInc`, one by one (`TcpLayerTopFrameFields`)

`RowMatchesInc lwB lwE l nm row inc` is a structure of 77 fields. A step that
changes a row or appends to its record's log re-proves the structure; most of
its fields read nothing the step changed. The frame (`TcpLayerTopFrame`) lets a
step prove only the fields it touches. For that it needs the fields as data:

* `Fld`: one constructor per field, named as the field;
* `Fld.holds`: each field's statement, word for word as in `RowMatchesInc`
  (`TcpLayerTopInv`; the one change is parentheses around `urgent_sync`'s
  trailing `match`, which a `match` arm needs);
* `rowMatchesInc_iff`: `RowMatchesInc` holds exactly when every field holds.
  Lean checks each direction against the structure itself, so the statements
  cannot drift: a field added to `RowMatchesInc` breaks this module until it
  gets its constructor here.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopFrame

/-- A field of `RowMatchesInc`. -/
inductive Fld where
  | in_names
  | not_ended
  | not_awaiting_rst
  | not_pending_abort
  | no_abort_call
  | no_owed_rst
  | no_pending_obl
  | sent_le_now
  | pair_eq
  | phase_eq
  | listening_eq
  | listen_sync
  | syn_sent_syns
  | syn_recv_passive
  | syn_recv_reopened
  | syn_recv_reopen_log
  | syn_recv_not_resumed
  | syn_recv_listen_carried
  | agreed_scaling_sync
  | agreed_sack_sync
  | repair_sack_sync
  | live_sync
  | state_sync
  | fin_called_iff
  | fin_in_closing
  | fin_sent_iff
  | snd_sync
  | edge_sync
  | unsent_syn_no_syns
  | rcv_sync
  /-- The receive window is one this end has offered. -/
  | window_offered
  | rx_ack_window_sync
  | rx_urgent_sync
  | agreed_sync
  | our_syns_ws
  | ts_sync
  | settings_sync
  | cong_sync
  | cubic_sync
  | ecn_sync
  | owed_sync
  | receive_mss_ok
  /-- The send MSS and the Timestamps room within the device MSS. -/
  | device_mss_sync
  /-- An IPv6 connection's device carries IPv6 (RFC 8200 section 5). -/
  | v6_device
  /-- A live row's SMSS is at most its send MSS. -/
  | smss_le_send_mss
  | path_room
  | syn_unacked_no_text
  | syn_ack_peer_sync
  | ecn_setup_syn_ack
  | urgent_sync
  | alive_sync
  | ack_allowance_sync
  | ack_owed_read
  | ack_timer_unacked
  | syn_probe_unanswered
  /-- The TIME-WAIT row has acknowledged its flight and cleared any owed probe. -/
  | tw_una_max
  /-- TIME-WAIT runs no retransmission timer. -/
  | tw_retransmit_clear
  /-- The Timestamps offer and the challenge ACK limit and interval follow the SET calls. -/
  | settings_reads
  | retrans_sync
  | window_probe_sync
  | rto_sync
  | retrans_timer_ge_lastSend
  | last_send_rto
  | karn_sync
  | sent_before
  | written_eq
  | send_buf_bytes
  | recv_buf_bytes
  | recv_early_bytes
  | early_above_next
  | kept_fin_backed
  | rx_urgent_floor
  /-- Unsettled crossing SYNs carry our window scale offer and, with timestamps, both offers. -/
  | crossing_offers
  /-- Until a crossing settles, our SYNs' Timestamps option is the pinned offer. -/
  | syn_recv_crossing_offer
  | syn_unacked_fin_sent
  | early_fin_below_edge
  | syn_unacked_syn_acks
  | syn_ack_ts_stamps
  | syn_sent_edge
  | syn_ack_ts_offer
  | unacked_rx_le
  | stream_closed
  /-- The run at `early_last` holds the newest segment's octets at or past RCV.NXT. -/
  | early_last_newest
  | orphan_release
  /-- After unanswered probes, an owed keep-alive implies processed arrivals are `keep_alive_ms` old. -/
  | ka_owed_rxs_due
  | invalid_ack_sync
  /-- The listener port and bound address follow the record's last OPEN. -/
  | passive_binding_sync
  /-- A released record is on a released row. -/
  | release_orphaned
  deriving DecidableEq, Repr

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- The statement of field `f` of `RowMatchesInc lwB lwE l nm row inc`. -/
def Fld.holds (deviceMtu : Aeneas.Std.U32) (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (l : List (CallsEv Msg)) (nm : Nat)
    (row : conn.Conn Bf Rn) (inc : Inc Msg) : Fld → Prop
  | .in_names => nm ∈ names (toHostLog l)
  | .not_ended => ended inc.proto = false
  | .not_awaiting_rst => awaitingRstClose inc.proto = false
  | .not_pending_abort => pendingAbort inc.agreed inc.proto = false
  | .no_abort_call => (entries inc.log).any TcpProtoSpec.Entry.abortCall = false
  | .no_owed_rst => ∀ o, TcpProtoSpec.Reply.rst o ∉ TcpProtoSpec.owedReplies inc.agreed inc.proto
  | .no_pending_obl => TcpProtoSpec.NoPendingEndpointObligations tcpEndpointConfig inc.agreed
    (entries inc.log) inc.start.isReopened (inc.own.any Ev.isRebuilt)
  | .sent_le_now => ∀ t, row.now.val ≤ t → bytesSent inc.proto t = bytesSent inc.proto row.now.val
  | .pair_eq => HasFourTuple row.state → endsToPair row.ends = inc.pair
  | .phase_eq => phase inc.agreed inc.proto = rowPhase row
  | .listening_eq => listening (entries inc.log) =
    (match row.state with | .Listen => true | _ => false)
  | .listen_sync => row.state = .Listen →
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
  | .syn_sent_syns => row.state = .SynSent →
    ∀ s ∈ TcpProtoSpec.ourSyns inc.proto,
      s.wsValues = [row.agreed.receive_shift.val] ∧
      (!s.tsValues.isEmpty) = TcpLayerUser.connSynTimestampOffer row ∧
      s.isEcnSetup = (match row.ecn.enabled with | .On => true | .Off => false) ∧
      s.isNonEcnSetup = (match row.ecn.enabled with | .Off => true | .On => false) ∧
      s.header.window.toNat = min row.recv_buffer.size.val 65535 ∧
      s.hasSackPermitted = true
  | .syn_recv_passive => row.state = .SynReceived →
    (TcpProtoSpec.passiveOpen inc.proto = true ↔ row.opened = conn.Opened.Passive)
  | .syn_recv_reopened => row.state = .SynReceived → inc.start = .reopened → row.reopen.from_tw = true
  | .syn_recv_reopen_log => row.state = .SynReceived → reopenedLog inc.proto = false
  | .syn_recv_not_resumed => row.state = .SynReceived → inc.start.isResumed = false
  | .syn_recv_listen_carried => row.state = .SynReceived → row.opened = conn.Opened.Passive →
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
  | .agreed_scaling_sync => HasFourTuple row.state → row.state ≠ .SynSent →
    (row.agreed.scaling = conn.Scaling.On ↔
      peerWsOffered (TcpProtoSpec.peerSyns inc.proto) = true) ∧
    (row.agreed.scaling = conn.Scaling.On →
      ∃ ps ∈ TcpProtoSpec.peerSyns inc.proto,
        (∀ s, (TcpProtoSpec.peerSyns inc.proto).find? (·.isInitialSyn) = some s → ps = s) ∧
        ∃ sc ∈ ps.wsValues, row.agreed.send_shift.val = TcpProtoSpec.effectiveShift sc) ∧
    (row.agreed.stamps = conn.Stamps.On →
      (TcpProtoSpec.peerSyns inc.proto).any (fun s => !s.tsValues.isEmpty) = true)
  | .agreed_sack_sync => HasFourTuple row.state → row.state ≠ .SynSent → row.state ≠ .TimeWait →
    (row.agreed.sack = conn.Sack.On ↔
      (TcpProtoSpec.peerSyn inc.proto).any (fun r => r.seg.hasSackPermitted) = true) ∧
    (row.agreed.sack = conn.Sack.On → TcpProtoSpec.ourSyns inc.proto ≠ [] →
      (TcpProtoSpec.ourSyns inc.proto).any (·.hasSackPermitted) = true)
  | .repair_sack_sync => HasFourTuple row.state → row.congestion.repair = .Sack →
    row.agreed.sack = .On
  | .live_sync => HasFourTuple row.state →
    connectionLive inc.agreed (entries inc.log) inc.start.isReopened = true ∧
    (row.state = .SynSent → listens inc.log = false)
  | .state_sync => HasFourTuple row.state →
    timeWait inc.agreed inc.proto = (match row.state with | .TimeWait => true | _ => false) ∧
    closing inc.agreed inc.proto = (match row.state with | .Closing => true | _ => false) ∧
    lastAck inc.agreed inc.proto = (match row.state with | .LastAck => true | _ => false) ∧
    ourFinAcked inc.agreed inc.proto =
      (match row.state with | .FinWait2 | .TimeWait => true | _ => false)
  | .fin_called_iff => HasFourTuple row.state →
    (row.send.fin ≠ conn.Fin.None ↔ List.any (entries inc.log) TcpProtoSpec.Entry.closeCall = true)
  | .fin_in_closing =>
    (row.state = .FinWait1 ∨ row.state = .FinWait2 ∨ row.state = .Closing ∨
      row.state = .LastAck ∨ row.state = .TimeWait) →
    row.send.fin ≠ conn.Fin.None
  | .fin_sent_iff => HasFourTuple row.state →
    (∀ at' : U64, row.send.fin = conn.Fin.Sent at' →
      ourFinSeq inc.proto = some (UInt32.ofNat at'.val)) ∧
    ((row.send.fin = conn.Fin.None ∨ row.send.fin = conn.Fin.Queued) →
      ourFinSeq inc.proto = none)
  | .snd_sync => HasFourTuple row.state → row.send.iss.val < row.send.max.val →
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
  | .edge_sync => HasFourTuple row.state → row.state ≠ .TimeWait →
    EdgeSync row.send.iss row.send.una row.send.wl2 row.send.window row.send.taken row.send.edge
      (sndState inc.agreed inc.proto).wnd (maxOfferedEdge inc.agreed inc.proto)
  | .unsent_syn_no_syns => HasFourTuple row.state → row.send.max.val = row.send.iss.val →
    TcpProtoSpec.ourSyns inc.proto = [] ∧
      row.send.max_window.val = (peerSyn inc.proto).elim 0 (fun r => peerWindow r.seg 0) ∧
      WndUnsetSync row.send.wl1 row.recv.irs row.send.wl2 row.send.iss (peerSyn inc.proto) none
  | .rcv_sync => HasFourTuple row.state → row.state ≠ .SynSent →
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
  | .window_offered => HasFourTuple row.state → row.state ≠ .SynSent →
    WindowOffered inc.agreed inc.proto (row.recv.edge.val - row.recv.next.val)
  | .rx_ack_window_sync => HasFourTuple row.state →
    (if row.has_rx_ack_window then some (UInt16.ofNat row.last_rx_ack_window.val) else none) =
      ((rxs inc.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)).getLast?.map
        (·.seg.header.window)
  | .rx_urgent_sync => HasFourTuple row.state → row.state ≠ .SynSent → row.recv.fin = false →
    let delivered := (receivedStream (entries inc.log)).length
    (rcvUpOffset inc.agreed inc.proto = none →
      row.recv_cold.urgent_signaled = false ∧ row.recv.urgent.val ≤ row.recv.irs.val + 1) ∧
    (∀ v, rcvUpOffset inc.agreed inc.proto = some v →
      row.recv.urgent.val = row.recv.irs.val + 1 + v ∧
      (v ≤ delivered → row.recv_cold.urgent_signaled = false))
  | .agreed_sync => HasFourTuple row.state → row.state ≠ .SynSent →
    row.agreed.send_mss.val ≤
      min inc.agreed.sendMss (TcpEffect.deviceMss row.ends.network deviceMtu).val -
        (match row.agreed.stamps with | .On => 12 | .Off => 0) ∧
    inc.agreed.rcvShift = row.agreed.receive_shift.val ∧
    inc.agreed.sndShift = row.agreed.send_shift.val ∧
    inc.agreed.tsOk = (match row.agreed.stamps with | .On => true | .Off => false) ∧
    inc.agreed.pawsEnabled = true ∧
    (TcpProtoSpec.established inc.agreed inc.proto = true →
      TcpProtoSpec.crossingSyns inc.proto = true →
      TcpProtoSpec.crossingOptionsSettled inc.proto = true)
  | .our_syns_ws => OurSynsWs inc.proto
  | .ts_sync => HasFourTuple row.state → row.agreed.stamps = conn.Stamps.On →
    (row.state ≠ .SynSent → (tsState inc.agreed inc.proto).isSome = true) ∧
    row.send_cold.ts_bytes.val < 2147483648 ∧
    row.send_cold.ts_bytes_at.val ≤ row.now.val ∧
    (∀ t, bytesSent inc.proto t - (if t = 0 then 0 else bytesSent inc.proto (t - 1)) < 2147483648) ∧
    (bytesSent inc.proto row.send_cold.ts_bytes_at.val -
      (if row.send_cold.ts_bytes_at.val = 0 then 0 else bytesSent inc.proto (row.send_cold.ts_bytes_at.val - 1)) =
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
  | .settings_sync =>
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
  | .cong_sync => HasFourTuple row.state → established inc.agreed inc.proto = true →
    (∃ c, congestionNow (entries inc.log) = some c ∧
      c.cwnd = row.congestion.cwnd.val ∧
      c.ssthresh = row.congestion.ssthresh.val ∧
      c.smss = row.congestion.mss.val) ∧
    row.agreed.send_mss.val ≤ row.congestion.mss.val ∧
    row.congestion.mss.val ≤
      min inc.agreed.sendMss (TcpEffect.deviceMss row.ends.network deviceMtu).val -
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
  | .cubic_sync => rowCubicSync row inc
  | .ecn_sync => HasFourTuple row.state →
    (ectEver inc.proto = true → row.agreed.ecn = .On) ∧
    (ecnMayMark inc.proto = true → row.agreed.ecn = .On) ∧
    (ecnRequired inc.proto = true → (peerSyn inc.proto).isSome = true → row.agreed.ecn = .On) ∧
    (row.agreed.ecn = .On ∨ row.state = .SynSent →
      (eceOn inc.proto = true ↔ row.ecn.ece_owed = true)) ∧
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
          (seq.FAR.val : Rat) ≤ (row.timers.retransmit.val : Rat) ∧
        min ((x.t : Rat) + rtoAtReaction tcpEndpointConfig.rto inc.agreed tr i)
          (seq.FAR.val : Rat) ≤ (row.ecn.hold_end.val : Rat)) ∧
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
  | .owed_sync => HasFourTuple row.state →
    ∀ r ∈ TcpProtoSpec.owedReplies inc.agreed inc.proto,
      (∃ n, r = .ack n ∧ row.ack_owed = true ∧ le32 n (UInt32.ofNat row.recv.next.val) = true ∧
        (UInt32.ofNat row.recv.next.val - n).toNat + (row.recv.edge.val - row.recv.next.val) <
          2147483648) ∨
      (r = .ackData ∧ row.ack_owed = true ∧ row.send.next = row.send.max ∧
        row.send.una = row.send.max ∧ row.incarnation.resend = conn.Resend.No ∧
        row.send.iss.val < row.send.una.val) ∨
      (r = .synAck ∧ row.send.next = row.send.iss)
  | .receive_mss_ok => HasFourTuple row.state →
      row.agreed.receive_mss = TcpEffect.deviceMss row.ends.network deviceMtu
  | .device_mss_sync => HasFourTuple row.state →
    row.agreed.send_mss.val + (match row.agreed.stamps with | .On => 12 | .Off => 0) ≤
      (TcpEffect.deviceMss row.ends.network deviceMtu).val
  | .v6_device => HasFourTuple row.state → TcpEffect.V6Device row.ends.network deviceMtu
  | .smss_le_send_mss => HasFourTuple row.state → row.congestion.mss.val ≤ row.agreed.send_mss.val
  | .path_room => ∀ e ∈ inc.proto, ∀ t n,
    (e = .pathMtuReduced t n ∨ e = .pathMtuConfirmed t n) →
    TcpProtoSpec.fixedHeaderLen + 12 ≤ n
  | .syn_unacked_no_text => HasFourTuple row.state → row.send.una = row.send.iss →
    row.state = .FinWait1 → row.send_buffer.len = 0#usize
  | .syn_ack_peer_sync => HasFourTuple row.state →
    row.state = .SynReceived →
    row.send.una = row.send.iss →
    ∃ ps, TcpProtoSpec.peerSyn inc.proto = some ps ∧
      UInt32.ofNat row.recv.next.val = ps.seg.header.seq + 1
  | .ecn_setup_syn_ack => HasFourTuple row.state →
    row.agreed.ecn = .On →
    row.send.una = row.send.iss →
    (TcpProtoSpec.peerSyns inc.proto).any TcpProtoSpec.Segment.isEcnSetupSyn = true
  | .urgent_sync => HasFourTuple row.state →
    (match urgentEndOffset (entries inc.log) with
    | none => row.send_cold.urgent_active = false
    | some off =>
        (row.send_cold.urgent_active = true →
          row.send_cold.urgent.val = row.send.iss.val + 1 + off) ∧
        (row.send_cold.urgent_active = true ↔ ackedStreamOffset inc.agreed inc.proto < off))
  | .alive_sync => HasFourTuple row.state →
    row.probes_unanswered.val ≤ keepAlivesUnanswered inc.agreed (entries inc.log) ∧
    (row.idle = conn.Idle.On →
      (∀ r ∈ (rxs inc.proto).filter (fun r => r.d.action == .process), r.t ≤ row.last_heard.val) ∧
      (∀ r ∈ (rxs inc.proto).filter (fun r => r.d.action == .process), r.t ≤ row.keep_alive_from.val) ∧
      (∀ t0, lastKeepAliveTime inc.agreed (entries inc.log) = some t0 →
        t0 ≤ row.keep_alive_from.val)) ∧
    (row.state ≠ .TimeWait →
      ((row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes) ↔
        probesAnswered inc.agreed inc.proto = true)) ∧
    (row.state ≠ .TimeWait →
      ∀ t0, lastKeepAliveTime inc.agreed (entries inc.log) = some t0 → row.last_keep_alive.val = t0) ∧
    KeepAliveRests row.state row.send.una row.send.max row.idle row.keep_alive_from
      row.last_keep_alive inc.agreed (entries inc.log)
  | .ack_allowance_sync => HasFourTuple row.state → row.state ≠ .SynSent →
    row.recv.unacknowledged.val ≤ (ackAllowance inc.agreed inc.proto).1 ∧
    ((ackAllowance inc.agreed inc.proto).2 = true → row.recv.unacknowledged = 0#u8) ∧
    (row.ack_owed = true →
      0 < (ackAllowance inc.agreed inc.proto).1 ∨
      (owedReplies inc.agreed inc.proto).any Reply.isAck = true ∨
      OfferOpens row)
  | .ack_owed_read => HasFourTuple row.state → row.state ≠ .SynSent → row.ack_owed = true →
    (ackAllowance inc.agreed inc.proto).1 = 0 →
    (owedReplies inc.agreed inc.proto).any Reply.isAck = false →
    ReadSinceAck (entries inc.log)
  | .ack_timer_unacked => HasFourTuple row.state → row.state ≠ .SynSent →
    row.timers.ack ≠ seq.FAR → 0 < row.recv.unacknowledged.val
  | .syn_probe_unanswered => HasFourTuple row.state → row.send.una = row.send.iss →
    row.probe_answered = conn.Answered.No
  | .tw_una_max => row.state = .TimeWait →
    row.send.una = row.send.max ∧ row.keep_alive_owed = .No
  | .tw_retransmit_clear => row.state = .TimeWait → row.timers.retransmit = seq.FAR
  | .settings_reads =>
    row.settings.offer_timestamps = tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened ∧
    row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
    row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
    row.settings.fin_timeout_ms.val = (settingsNow tcpEndpointConfig (entries inc.log)).finTimeoutMs ∧
    row.settings.listener_tos.val = 4 * listenerDiffserv (entries inc.log)
  | .retrans_sync => HasFourTuple row.state → row.send.una.val < row.send.max.val →
    stalledSince inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) =
      some row.retrans.una_since.val ∧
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
  | .window_probe_sync => WindowProbeSync row inc.agreed (entries inc.log)
  | .rto_sync => HasFourTuple row.state →
    let rt := rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)
    rt.rto ≤ (row.rtt.rto.val : Rat) ∧
    row.rtt.short_syn_timeout = rt.shortSyn ∧
    (row.rtt.rto.val : Rat) ≤ TcpLayerRtoWhole.wholeRto tcpEndpointConfig.rto inc.agreed (entries inc.log)
  | .retrans_timer_ge_lastSend => HasFourTuple row.state →
    row.timers.retransmit ≠ seq.FAR →
    row.send.una.val < row.send.max.val →
    ∀ t0 r0,
      lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log)
        (UInt32.ofNat row.send.una.val) = some (t0, r0) →
      (t0 : Rat) + r0 ≤ (row.timers.retransmit.val : Rat)
  | .last_send_rto => HasFourTuple row.state → established inc.agreed inc.proto = true →
    ∀ y t0 r0, outstanding (sndState inc.agreed inc.proto) y = true →
      lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log) y = some (t0, r0) →
      r0 ≤ (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto
  | .karn_sync => HasFourTuple row.state →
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
        (inc.own.any Ev.isRebuilt = false ∨ s.seg.header.flags.syn = false) →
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
  | .sent_before => HasFourTuple row.state →
    ∀ y : Nat, textStart row ≤ y →
      y < min (textStart row + row.send_buffer.len.val) (row.send.una.val + 2147483648) →
      TcpProtoSpec.sentBefore inc.agreed inc.proto (UInt32.ofNat y) =
        decide (y < row.send.max.val)
  | .written_eq => HasFourTuple row.state →
    TcpProtoSpec.written (entries inc.log) =
      TcpProtoSpec.sentNew inc.agreed (entries inc.log) +
        (textStart row + row.send_buffer.len.val - max row.send.max.val (textStart row))
  | .send_buf_bytes => HasFourTuple row.state →
    let s := sendStream (entries inc.log)
    let finAcked : Nat :=
      match row.send.fin with
      | .Sent at' => if at'.val < row.send.una.val then 1 else 0
      | _ => 0
    let off := textStart row - (row.send.iss.val + 1) - finAcked
    s.length = off + row.send_buffer.len.val ∧
    ∀ k, k < row.send_buffer.len.val →
      s[off + k]? = some (ringByteAt lwB row.send_buffer k)
  | .recv_buf_bytes => HasFourTuple row.state → row.state ≠ .SynSent →
    let delivered := (receivedStream (entries inc.log)).length
    rcvdData inc.agreed inc.proto = delivered + row.recv_buffer.len.val ∧
    row.recv.next.val - (if row.recv.fin then 1 else 0) =
      row.recv.irs.val + 1 + rcvdData inc.agreed inc.proto ∧
    (row.recv_cold.urgent_signaled = true → row.recv.fin = false →
      row.recv_cold.consumed.val = row.recv.irs.val + 1 + delivered) ∧
    (¬ LetGo row → ∀ k, k < row.recv_buffer.len.val →
      let b := ringByteAt lwB row.recv_buffer k
      (peerOctets inc.agreed inc.proto)[delivered + k]? = some (some b) ∧
      (delivered + k, b) ∈ acceptedBytes inc.agreed inc.proto)
  | .recv_early_bytes => HasFourTuple row.state → row.state ≠ .SynSent →
    ∀ r ∈ TcpLayerSackInv.boardOf (lwE.view row.early.rows) row.early.len,
      ∀ p, r.1 ≤ p → p < r.2 →
        let k := row.recv_buffer.len.val + (p - row.recv.next.val)
        let b := ringByteAt lwB row.recv_buffer k
        (recvOctets inc.agreed inc.proto).held.lookup (UInt32.ofNat p) = some b ∧
        (p - (row.recv.irs.val + 1), b) ∈ acceptedBytes inc.agreed inc.proto
  | .early_above_next => HasFourTuple row.state →
    ∀ r ∈ TcpLayerSackInv.boardOf (lwE.view row.early.rows) row.early.len,
      row.recv.next.val < r.1
  | .kept_fin_backed => HasFourTuple row.state → (keptPeerFin row).isSome = true →
    ∃ r ∈ TcpLayerSackInv.boardOf (lwE.view row.early.rows) row.early.len,
      r.2 = row.recv_cold.early_fin.val
  | .rx_urgent_floor => HasFourTuple row.state → row.state ≠ .SynSent → row.recv.fin = false →
    row.recv.irs.val + 1 ≤ row.recv.urgent.val ∧
    (row.recv_cold.urgent_signaled = false →
      ∀ v, rcvUpOffset inc.agreed inc.proto = some v →
        v ≤ (receivedStream (entries inc.log)).length)
  | .crossing_offers => HasFourTuple row.state → established inc.agreed inc.proto = false →
    crossingSyns inc.proto = true → crossingOptionsSettled inc.proto = false →
    (ourSyns inc.proto).any (fun s => !s.wsValues.isEmpty) = true ∧
    (row.agreed.stamps = .On →
      (peerSyns inc.proto).any (fun s => !s.tsValues.isEmpty) = true ∧
      (ourSyns inc.proto).any (fun s => !s.tsValues.isEmpty) = true)
  | .syn_recv_crossing_offer => row.state = .SynReceived → row.send_cold.crossing ≠ .Settled →
    (ourSyns inc.proto).any (·.isInitialSyn) = true →
    (ourSyns inc.proto).any (fun s => !s.tsValues.isEmpty) = TcpLayerUser.connSynTimestampOffer row
  | .syn_unacked_fin_sent => HasFourTuple row.state → row.send.una = row.send.iss →
    (row.state = .FinWait1 ∨ row.state = .Closing) → row.send.fin ≠ conn.Fin.Queued
  | .early_fin_below_edge => HasFourTuple row.state → row.recv.fin = false →
    row.recv_cold.early_fin = seq.FAR ∨
      (row.state ≠ .SynSent ∧ row.recv_cold.early_fin.val < row.recv.edge.val)
  | .syn_unacked_syn_acks => HasFourTuple row.state → row.send.una = row.send.iss →
    row.state ≠ .SynSent → crossingSyns inc.proto = false →
    ∀ s ∈ ourSyns inc.proto, s.isSynAck = true ∧
      (s.wsValues.isEmpty = true ↔ row.agreed.scaling = conn.Scaling.Off)
  | .syn_ack_ts_stamps => HasFourTuple row.state →
    ∀ s, (TcpProtoSpec.ourSyns inc.proto).find? (·.isSynAck) = some s →
      row.state ≠ .SynSent ∧
      (!s.tsValues.isEmpty) = (match row.agreed.stamps with | .On => true | .Off => false)
  | .syn_sent_edge => row.state = .SynSent → row.recv.next = seq.CYCLE ∧ row.recv.edge = row.recv.next
  | .syn_ack_ts_offer => HasFourTuple row.state → row.send.una = row.send.iss →
    row.state ≠ .SynSent → TcpProtoSpec.ourSyns inc.proto = [] →
    ∀ syn, TcpProtoSpec.peerInitialSyn inc.proto = some syn →
      ∃ pre e, (prefixes (entries inc.log)).find? synTakenPe = some (pre, e) ∧
        (match row.agreed.stamps with | .On => true | .Off => false) =
          (tsOfferSetting inc.agreed pre inc.start.isReopened && !syn.tsValues.isEmpty)
  | .unacked_rx_le => UnackedRxLe row.state row.recv.next.val row.recv.edge.val inc.agreed inc.proto
  | .stream_closed => StreamClosed deviceMtu (network inc.pair) inc.agreed (entries inc.log)
  | .early_last_newest => EarlyLastNewest lwE row inc
  | .orphan_release => HasFourTuple row.state →
    row.send.fin ≠ .None → row.orphaned = true → OrphanReleaseRecorded row (entries inc.log)
  | .ka_owed_rxs_due => HasFourTuple row.state →
      row.keep_alive_owed = conn.KeepAlive.Owed →
      row.send.max = row.send.una →
      0 < row.probes_unanswered.val →
      ∀ r ∈ (rxs inc.proto).filter (fun r => r.d.action == .process),
        r.t + row.keep_alive_ms.val ≤ row.now.val
  | .invalid_ack_sync => HasFourTuple row.state →
    ∀ (rb : Usize) (k : Std.Array U8 32#usize),
      match TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb deviceMtu k) inc.agreed inc.proto with
      | none => row.incarnation.recv_cold.invalid_ack_at = seq.FAR
      | some t => row.incarnation.recv_cold.invalid_ack_at.val = t
  | .passive_binding_sync =>
    (listens inc.log = true → ∃ p, row.listener_port = some p ∧
      awaitsAt nm (toHostLog l) = some ⟨boundToAddr row.bound, UInt16.ofNat p.val, none⟩) ∧
    (listens inc.log = false → row.listener_port = none)
  | .release_orphaned => (releasedIn inc.log = true → row.orphaned = true) ∧
      row.incarnation.ended = none

/-- `RowMatchesInc` holds exactly when each of its fields holds. -/
theorem rowMatchesInc_iff (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (l : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg) :
    RowMatchesInc deviceMtu lwB lwE l nm row inc ↔ ∀ f : Fld, f.holds deviceMtu lwB lwE l nm row inc := by
  constructor
  · intro h f
    cases f
    exacts [
      h.in_names, h.not_ended, h.not_awaiting_rst, h.not_pending_abort, h.no_abort_call,
      h.no_owed_rst, h.no_pending_obl, h.sent_le_now, h.pair_eq, h.phase_eq, h.listening_eq,
      h.listen_sync, h.syn_sent_syns, h.syn_recv_passive, h.syn_recv_reopened, h.syn_recv_reopen_log,
      h.syn_recv_not_resumed, h.syn_recv_listen_carried, h.agreed_scaling_sync, h.agreed_sack_sync,
      h.repair_sack_sync, h.live_sync,
      h.state_sync, h.fin_called_iff, h.fin_in_closing, h.fin_sent_iff, h.snd_sync, h.edge_sync,
      h.unsent_syn_no_syns, h.rcv_sync, h.window_offered, h.rx_ack_window_sync, h.rx_urgent_sync, h.agreed_sync,
      h.our_syns_ws, h.ts_sync, h.settings_sync, h.cong_sync, h.cubic_sync, h.ecn_sync, h.owed_sync,
      h.receive_mss_ok, h.device_mss_sync, h.v6_device, h.smss_le_send_mss, h.path_room, h.syn_unacked_no_text, h.syn_ack_peer_sync,
      h.ecn_setup_syn_ack, h.urgent_sync, h.alive_sync, h.ack_allowance_sync, h.ack_owed_read,
      h.ack_timer_unacked, h.syn_probe_unanswered, (fun stayed => ⟨h.tw_una_max stayed, h.tw_probe_clear stayed⟩),
      h.tw_retransmit_clear, h.settings_reads, h.retrans_sync,
      h.window_probe_sync, h.rto_sync, h.retrans_timer_ge_lastSend, h.last_send_rto, h.karn_sync, h.sent_before, h.written_eq,
      h.send_buf_bytes, h.recv_buf_bytes, h.recv_early_bytes, h.early_above_next,
      h.kept_fin_backed, h.rx_urgent_floor, h.crossing_offers, h.syn_recv_crossing_offer,
      h.syn_unacked_fin_sent, h.early_fin_below_edge, h.syn_unacked_syn_acks, h.syn_ack_ts_stamps,
      h.syn_sent_edge, h.syn_ack_ts_offer, h.unacked_rx_le, h.stream_closed,
      h.early_last_newest, h.orphan_release, h.ka_owed_rxs_due, h.invalid_ack_sync,
      h.passive_binding_sync, h.release_orphaned
      ]
  · intro h
    exact ⟨
      h Fld.in_names, h Fld.not_ended, h Fld.not_awaiting_rst, h Fld.not_pending_abort,
      h Fld.no_abort_call, h Fld.no_owed_rst, h Fld.no_pending_obl, h Fld.sent_le_now,
      h Fld.pair_eq, h Fld.phase_eq, h Fld.listening_eq, h Fld.listen_sync, h Fld.syn_sent_syns,
      h Fld.syn_recv_passive, h Fld.syn_recv_reopened, h Fld.syn_recv_reopen_log,
      h Fld.syn_recv_not_resumed,
      h Fld.syn_recv_listen_carried, h Fld.agreed_scaling_sync, h Fld.agreed_sack_sync,
      h Fld.repair_sack_sync, h Fld.live_sync,
      h Fld.state_sync, h Fld.fin_called_iff, h Fld.fin_in_closing, h Fld.fin_sent_iff,
      h Fld.snd_sync, h Fld.edge_sync, h Fld.unsent_syn_no_syns, h Fld.rcv_sync, h Fld.window_offered, h Fld.rx_ack_window_sync,
      h Fld.rx_urgent_sync, h Fld.agreed_sync, h Fld.our_syns_ws, h Fld.ts_sync,
      h Fld.settings_sync, h Fld.cong_sync, h Fld.cubic_sync, h Fld.ecn_sync, h Fld.owed_sync,
      h Fld.receive_mss_ok, h Fld.device_mss_sync, h Fld.v6_device, h Fld.smss_le_send_mss, h Fld.path_room, h Fld.syn_unacked_no_text, h Fld.syn_ack_peer_sync,
      h Fld.ecn_setup_syn_ack, h Fld.urgent_sync, h Fld.alive_sync, h Fld.ack_allowance_sync, h Fld.ack_owed_read,
      h Fld.ack_timer_unacked, h Fld.syn_probe_unanswered, (fun stayed => (h Fld.tw_una_max stayed).1), (fun stayed => (h Fld.tw_una_max stayed).2),
      h Fld.tw_retransmit_clear, h Fld.settings_reads,
      h Fld.retrans_sync, h Fld.window_probe_sync, h Fld.rto_sync, h Fld.retrans_timer_ge_lastSend, h Fld.last_send_rto, h Fld.karn_sync,
      h Fld.sent_before, h Fld.written_eq, h Fld.send_buf_bytes, h Fld.recv_buf_bytes,
      h Fld.recv_early_bytes, h Fld.early_above_next, h Fld.kept_fin_backed, h Fld.rx_urgent_floor,
      h Fld.crossing_offers, h Fld.syn_recv_crossing_offer,
      h Fld.syn_unacked_fin_sent, h Fld.early_fin_below_edge, h Fld.syn_unacked_syn_acks, h Fld.syn_ack_ts_stamps,
      h Fld.syn_sent_edge, h Fld.syn_ack_ts_offer, h Fld.unacked_rx_le, h Fld.stream_closed,
      h Fld.early_last_newest, h Fld.orphan_release, h Fld.ka_owed_rxs_due, h Fld.invalid_ack_sync,
      h Fld.passive_binding_sync, h Fld.release_orphaned
      ⟩

/-- Field `f` of a match. -/
theorem rowMatchesInc_field {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : RowMatchesInc deviceMtu lwB lwE l nm row inc) (f : Fld) : f.holds deviceMtu lwB lwE l nm row inc :=
  (rowMatchesInc_iff lwB lwE l nm row inc).mp h f

/-- A match from its fields. -/
theorem rowMatchesInc_ofFields {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ∀ f : Fld, f.holds deviceMtu lwB lwE l nm row inc) : RowMatchesInc deviceMtu lwB lwE l nm row inc :=
  (rowMatchesInc_iff lwB lwE l nm row inc).mpr h


end

end TcpLayerTopFrame
