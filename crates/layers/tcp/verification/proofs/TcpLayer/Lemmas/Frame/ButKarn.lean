import TcpLayer.Lemmas.Frame.Fields

/-! # Every field of `RowMatchesInc` but `karn_sync`

`RowMatchesIncButKarn lwB lwE l nm row inc`: each field of the row's match
(`Fld.holds`) except `karn_sync`. A row that has sent a segment it times
neither by Karn nor by a Timestamp, as the <SYN,ACK> a SYN cookie rebuilds
(RFC 4987 section 3.6; the spec's `RttPerRttOkWith cookie`), meets this and
not `RowMatchesInc`. A step that reads its old row's match only away from
`karn_sync` takes this premise; a full match gives it (`RowMatchesInc.butKarn`).

The accessors are the fields of `RowMatchesInc` but `karn_sync`, with their
names and statements, so a proof written against a match reads one of these
unchanged.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopFrame

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- Every field of `RowMatchesInc lwB lwE l nm row inc` but `karn_sync`. -/
def RowMatchesIncButKarn (deviceMtu : Aeneas.Std.U32) (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (l : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  ∀ f : Fld, f ≠ .karn_sync → f.holds deviceMtu lwB lwE l nm row inc

variable {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}

/-- A match is a match but `karn_sync`. -/
theorem _root_.TcpLayerTopInv.RowMatchesInc.butKarn (h : RowMatchesInc deviceMtu lwB lwE l nm row inc) :
    RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc :=
  fun f _ => rowMatchesInc_field h f

/-- The Karn marker of a matched row ends at most at SND.MAX (`karn_sync`). -/
theorem _root_.TcpLayerTopInv.RowMatchesInc.karnSeqLe (h : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hft : HasFourTuple row.state) :
    row.karn.active = true → row.karn.seq.val ≤ row.send.max.val :=
  fun act => ((h.karn_sync hft).1 act).2.1

/-- A match but `karn_sync`, with `karn_sync`, is a match. -/
theorem RowMatchesIncButKarn.withKarn (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc)
    (hk : Fld.karn_sync.holds deviceMtu lwB lwE l nm row inc) : RowMatchesInc deviceMtu lwB lwE l nm row inc :=
  rowMatchesInc_ofFields fun f => by
    by_cases e : f = .karn_sync
    · subst e; exact hk
    · exact h f e

theorem RowMatchesIncButKarn.in_names (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    nm ∈ names (toHostLog l) :=
  h .in_names (by decide)

theorem RowMatchesIncButKarn.not_ended (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    ended inc.proto = false :=
  h .not_ended (by decide)

theorem RowMatchesIncButKarn.not_awaiting_rst (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    awaitingRstClose inc.proto = false :=
  h .not_awaiting_rst (by decide)

theorem RowMatchesIncButKarn.not_pending_abort (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    pendingAbort inc.agreed inc.proto = false :=
  h .not_pending_abort (by decide)

theorem RowMatchesIncButKarn.no_abort_call (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    (entries inc.log).any TcpProtoSpec.Entry.abortCall = false :=
  h .no_abort_call (by decide)

theorem RowMatchesIncButKarn.no_owed_rst (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    ∀ o, TcpProtoSpec.Reply.rst o ∉ TcpProtoSpec.owedReplies inc.agreed inc.proto :=
  h .no_owed_rst (by decide)

theorem RowMatchesIncButKarn.no_pending_obl (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    TcpProtoSpec.NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log) inc.start.isReopened (inc.own.any Ev.isRebuilt) :=
  h .no_pending_obl (by decide)

theorem RowMatchesIncButKarn.sent_le_now (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    ∀ t, row.now.val ≤ t → bytesSent inc.proto t = bytesSent inc.proto row.now.val :=
  h .sent_le_now (by decide)

theorem RowMatchesIncButKarn.pair_eq (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state → endsToPair row.ends = inc.pair :=
  h .pair_eq (by decide)

theorem RowMatchesIncButKarn.phase_eq (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    phase inc.agreed inc.proto = rowPhase row :=
  h .phase_eq (by decide)

theorem RowMatchesIncButKarn.listening_eq (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    listening (entries inc.log) =
      (match row.state with | .Listen => true | _ => false) :=
  h .listening_eq (by decide)

theorem RowMatchesIncButKarn.listen_sync (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    row.state = .Listen →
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
        x.pair = none) :=
  h .listen_sync (by decide)

theorem RowMatchesIncButKarn.syn_sent_syns (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    row.state = .SynSent →
      ∀ s ∈ TcpProtoSpec.ourSyns inc.proto,
        s.wsValues = [row.agreed.receive_shift.val] ∧
        (!s.tsValues.isEmpty) = TcpLayerUser.connSynTimestampOffer row ∧
        s.isEcnSetup = (match row.ecn.enabled with | .On => true | .Off => false) ∧
        s.isNonEcnSetup = (match row.ecn.enabled with | .Off => true | .On => false) ∧
        s.header.window.toNat = min row.recv_buffer.size.val 65535 ∧
        s.hasSackPermitted = true :=
  h .syn_sent_syns (by decide)

theorem RowMatchesIncButKarn.syn_recv_passive (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    row.state = .SynReceived →
      (TcpProtoSpec.passiveOpen inc.proto = true ↔ row.opened = conn.Opened.Passive) :=
  h .syn_recv_passive (by decide)

theorem RowMatchesIncButKarn.syn_recv_reopened (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    row.state = .SynReceived → inc.start = .reopened → row.reopen.from_tw = true :=
  h .syn_recv_reopened (by decide)

theorem RowMatchesIncButKarn.syn_recv_reopen_log (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    row.state = .SynReceived → reopenedLog inc.proto = false :=
  h .syn_recv_reopen_log (by decide)

theorem RowMatchesIncButKarn.syn_recv_not_resumed (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    row.state = .SynReceived → inc.start.isResumed = false :=
  h .syn_recv_not_resumed (by decide)

theorem RowMatchesIncButKarn.syn_recv_listen_carried (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    row.state = .SynReceived → row.opened = conn.Opened.Passive →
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
        NoPendingEndpointObligations tcpEndpointConfig a (entries lc) false) :=
  h .syn_recv_listen_carried (by decide)

theorem RowMatchesIncButKarn.agreed_scaling_sync (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state → row.state ≠ .SynSent →
      (row.agreed.scaling = conn.Scaling.On ↔
        peerWsOffered (TcpProtoSpec.peerSyns inc.proto) = true) ∧
      (row.agreed.scaling = conn.Scaling.On →
        ∃ ps ∈ TcpProtoSpec.peerSyns inc.proto,
          (∀ s, (TcpProtoSpec.peerSyns inc.proto).find? (·.isInitialSyn) = some s → ps = s) ∧
          ∃ sc ∈ ps.wsValues, row.agreed.send_shift.val = TcpProtoSpec.effectiveShift sc) ∧
      (row.agreed.stamps = conn.Stamps.On →
        (TcpProtoSpec.peerSyns inc.proto).any (fun s => !s.tsValues.isEmpty) = true) :=
  h .agreed_scaling_sync (by decide)

theorem RowMatchesIncButKarn.agreed_sack_sync (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state → row.state ≠ .SynSent → row.state ≠ .TimeWait →
      (row.agreed.sack = conn.Sack.On ↔
        (TcpProtoSpec.peerSyn inc.proto).any (fun r => r.seg.hasSackPermitted) = true) ∧
      (row.agreed.sack = conn.Sack.On → TcpProtoSpec.ourSyns inc.proto ≠ [] →
        (TcpProtoSpec.ourSyns inc.proto).any (·.hasSackPermitted) = true) :=
  h .agreed_sack_sync (by decide)

theorem RowMatchesIncButKarn.repair_sack_sync (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state → row.congestion.repair = .Sack →
      row.agreed.sack = .On :=
  h .repair_sack_sync (by decide)

theorem RowMatchesIncButKarn.live_sync (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state →
      connectionLive inc.agreed (entries inc.log) inc.start.isReopened = true ∧
      (row.state = .SynSent → listens inc.log = false) :=
  h .live_sync (by decide)

theorem RowMatchesIncButKarn.state_sync (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state →
      timeWait inc.agreed inc.proto = (match row.state with | .TimeWait => true | _ => false) ∧
      closing inc.agreed inc.proto = (match row.state with | .Closing => true | _ => false) ∧
      lastAck inc.agreed inc.proto = (match row.state with | .LastAck => true | _ => false) ∧
      ourFinAcked inc.agreed inc.proto =
        (match row.state with | .FinWait2 | .TimeWait => true | _ => false) :=
  h .state_sync (by decide)

theorem RowMatchesIncButKarn.fin_called_iff (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state →
      (row.send.fin ≠ conn.Fin.None ↔ List.any (entries inc.log) TcpProtoSpec.Entry.closeCall = true) :=
  h .fin_called_iff (by decide)

theorem RowMatchesIncButKarn.fin_in_closing (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :

      (row.state = .FinWait1 ∨ row.state = .FinWait2 ∨ row.state = .Closing ∨
        row.state = .LastAck ∨ row.state = .TimeWait) →
      row.send.fin ≠ conn.Fin.None :=
  h .fin_in_closing (by decide)

theorem RowMatchesIncButKarn.fin_sent_iff (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state →
      (∀ at' : U64, row.send.fin = conn.Fin.Sent at' →
        ourFinSeq inc.proto = some (UInt32.ofNat at'.val)) ∧
      ((row.send.fin = conn.Fin.None ∨ row.send.fin = conn.Fin.Queued) →
        ourFinSeq inc.proto = none) :=
  h .fin_sent_iff (by decide)

theorem RowMatchesIncButKarn.snd_sync (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state → row.send.iss.val < row.send.max.val →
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
        (peerSyn inc.proto) st.wnd) :=
  h .snd_sync (by decide)

theorem RowMatchesIncButKarn.unsent_syn_no_syns (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state → row.send.max.val = row.send.iss.val →
      TcpProtoSpec.ourSyns inc.proto = [] ∧
        row.send.max_window.val = (peerSyn inc.proto).elim 0 (fun r => peerWindow r.seg 0) ∧
        WndUnsetSync row.send.wl1 row.recv.irs row.send.wl2 row.send.iss (peerSyn inc.proto) none :=
  h .unsent_syn_no_syns (by decide)

theorem RowMatchesIncButKarn.rcv_sync (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state → row.state ≠ .SynSent →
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
            ∃ p, r.1 ≤ p ∧ p < r.2 ∧ y = UInt32.ofNat p) ∨ rs.fin = some y) :=
  h .rcv_sync (by decide)

theorem RowMatchesIncButKarn.window_offered (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state → row.state ≠ .SynSent →
      WindowOffered inc.agreed inc.proto (row.recv.edge.val - row.recv.next.val) :=
  h .window_offered (by decide)

theorem RowMatchesIncButKarn.rx_ack_window_sync (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state →
      (if row.has_rx_ack_window then some (UInt16.ofNat row.last_rx_ack_window.val) else none) =
        ((rxs inc.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)).getLast?.map
          (·.seg.header.window) :=
  h .rx_ack_window_sync (by decide)

theorem RowMatchesIncButKarn.rx_urgent_sync (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state → row.state ≠ .SynSent → row.recv.fin = false →
      let delivered := (receivedStream (entries inc.log)).length
      (rcvUpOffset inc.agreed inc.proto = none →
        row.recv_cold.urgent_signaled = false ∧ row.recv.urgent.val ≤ row.recv.irs.val + 1) ∧
      (∀ v, rcvUpOffset inc.agreed inc.proto = some v →
        row.recv.urgent.val = row.recv.irs.val + 1 + v ∧
        (v ≤ delivered → row.recv_cold.urgent_signaled = false)) :=
  h .rx_urgent_sync (by decide)

theorem RowMatchesIncButKarn.agreed_sync (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state → row.state ≠ .SynSent →
      row.agreed.send_mss.val ≤
        min inc.agreed.sendMss (TcpEffect.deviceMss row.ends.network deviceMtu).val -
          (match row.agreed.stamps with | .On => 12 | .Off => 0) ∧
      inc.agreed.rcvShift = row.agreed.receive_shift.val ∧
      inc.agreed.sndShift = row.agreed.send_shift.val ∧
      inc.agreed.tsOk = (match row.agreed.stamps with | .On => true | .Off => false) ∧
      inc.agreed.pawsEnabled = true ∧
      (TcpProtoSpec.established inc.agreed inc.proto = true →
        TcpProtoSpec.crossingSyns inc.proto = true →
        TcpProtoSpec.crossingOptionsSettled inc.proto = true) :=
  h .agreed_sync (by decide)

theorem RowMatchesIncButKarn.our_syns_ws (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    OurSynsWs inc.proto :=
  h .our_syns_ws (by decide)

theorem RowMatchesIncButKarn.ts_sync (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state → row.agreed.stamps = conn.Stamps.On →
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
        row.recv.edge.val - row.last_ack_sent.val ≤ 1073741824 :=
  h .ts_sync (by decide)

theorem RowMatchesIncButKarn.settings_sync (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :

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
        (match row.opened with | .Passive => true | .Active => false) :=
  h .settings_sync (by decide)

theorem RowMatchesIncButKarn.cong_sync (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state → established inc.agreed inc.proto = true →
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
      rowCongestionHistory row inc :=
  h .cong_sync (by decide)

theorem RowMatchesIncButKarn.cubic_sync (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    rowCubicSync row inc :=
  h .cubic_sync (by decide)

theorem RowMatchesIncButKarn.ecn_sync (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state →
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
        (TcpLayerTier1.eceDataEnd row.send).val row.send.iss.val row.ecn.reduced_until.val :=
  h .ecn_sync (by decide)

theorem RowMatchesIncButKarn.owed_sync (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state →
      ∀ r ∈ TcpProtoSpec.owedReplies inc.agreed inc.proto,
        (∃ n, r = .ack n ∧ row.ack_owed = true ∧ le32 n (UInt32.ofNat row.recv.next.val) = true ∧
          (UInt32.ofNat row.recv.next.val - n).toNat + (row.recv.edge.val - row.recv.next.val) <
            2147483648) ∨
        (r = .ackData ∧ row.ack_owed = true ∧ row.send.next = row.send.max ∧
          row.send.una = row.send.max ∧ row.incarnation.resend = conn.Resend.No ∧
          row.send.iss.val < row.send.una.val) ∨
        (r = .synAck ∧ row.send.next = row.send.iss) :=
  h .owed_sync (by decide)

theorem RowMatchesIncButKarn.receive_mss_ok (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state →
      row.agreed.receive_mss = TcpEffect.deviceMss row.ends.network deviceMtu :=
  h .receive_mss_ok (by decide)

theorem RowMatchesIncButKarn.device_mss_sync (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state →
    row.agreed.send_mss.val + (match row.agreed.stamps with | .On => 12 | .Off => 0) ≤
      (TcpEffect.deviceMss row.ends.network deviceMtu).val :=
  h .device_mss_sync (by decide)

theorem RowMatchesIncButKarn.v6_device (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state → TcpEffect.V6Device row.ends.network deviceMtu :=
  h .v6_device (by decide)

theorem RowMatchesIncButKarn.smss_le_send_mss (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state → row.congestion.mss.val ≤ row.agreed.send_mss.val :=
  h .smss_le_send_mss (by decide)

theorem RowMatchesIncButKarn.path_room (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    ∀ e ∈ inc.proto, ∀ t n,
      (e = .pathMtuReduced t n ∨ e = .pathMtuConfirmed t n) →
      TcpProtoSpec.fixedHeaderLen + 12 ≤ n :=
  h .path_room (by decide)

theorem RowMatchesIncButKarn.syn_unacked_no_text (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state → row.send.una = row.send.iss →
      row.state = .FinWait1 → row.send_buffer.len = 0#usize :=
  h .syn_unacked_no_text (by decide)

theorem RowMatchesIncButKarn.syn_ack_peer_sync (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state →
      row.state = .SynReceived →
      row.send.una = row.send.iss →
      ∃ ps, TcpProtoSpec.peerSyn inc.proto = some ps ∧
        UInt32.ofNat row.recv.next.val = ps.seg.header.seq + 1 :=
  h .syn_ack_peer_sync (by decide)

theorem RowMatchesIncButKarn.ecn_setup_syn_ack (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state →
      row.agreed.ecn = .On →
      row.send.una = row.send.iss →
      (TcpProtoSpec.peerSyns inc.proto).any TcpProtoSpec.Segment.isEcnSetupSyn = true :=
  h .ecn_setup_syn_ack (by decide)

theorem RowMatchesIncButKarn.urgent_sync (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state →
      match urgentEndOffset (entries inc.log) with
      | none => row.send_cold.urgent_active = false
      | some off =>
          (row.send_cold.urgent_active = true →
            row.send_cold.urgent.val = row.send.iss.val + 1 + off) ∧
          (row.send_cold.urgent_active = true ↔ ackedStreamOffset inc.agreed inc.proto < off) :=
  h .urgent_sync (by decide)

theorem RowMatchesIncButKarn.alive_sync (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state →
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
        row.last_keep_alive inc.agreed (entries inc.log) :=
  h .alive_sync (by decide)

theorem RowMatchesIncButKarn.ack_allowance_sync (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state → row.state ≠ .SynSent →
      row.recv.unacknowledged.val ≤ (ackAllowance inc.agreed inc.proto).1 ∧
      ((ackAllowance inc.agreed inc.proto).2 = true → row.recv.unacknowledged = 0#u8) ∧
      (row.ack_owed = true →
        0 < (ackAllowance inc.agreed inc.proto).1 ∨
        (owedReplies inc.agreed inc.proto).any Reply.isAck = true ∨
        OfferOpens row) :=
  h .ack_allowance_sync (by decide)

theorem RowMatchesIncButKarn.ack_owed_read (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state → row.state ≠ .SynSent → row.ack_owed = true →
      (ackAllowance inc.agreed inc.proto).1 = 0 →
      (owedReplies inc.agreed inc.proto).any Reply.isAck = false →
      ReadSinceAck (entries inc.log) :=
  h .ack_owed_read (by decide)

theorem RowMatchesIncButKarn.ack_timer_unacked (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state → row.state ≠ .SynSent →
      row.timers.ack ≠ seq.FAR → 0 < row.recv.unacknowledged.val :=
  h .ack_timer_unacked (by decide)

theorem RowMatchesIncButKarn.syn_probe_unanswered (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state → row.send.una = row.send.iss →
      row.probe_answered = conn.Answered.No :=
  h .syn_probe_unanswered (by decide)

theorem RowMatchesIncButKarn.tw_una_max (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    row.state = .TimeWait → row.send.una = row.send.max :=
  fun stayed => (h .tw_una_max (by decide) stayed).1

theorem RowMatchesIncButKarn.tw_probe_clear (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    row.state = .TimeWait → row.keep_alive_owed = .No :=
  fun stayed => (h .tw_una_max (by decide) stayed).2

theorem RowMatchesIncButKarn.tw_retransmit_clear (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    row.state = .TimeWait → row.timers.retransmit = seq.FAR :=
  h .tw_retransmit_clear (by decide)

theorem RowMatchesIncButKarn.settings_reads (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :

      row.settings.offer_timestamps = tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened ∧
      row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
      row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
      row.settings.fin_timeout_ms.val = (settingsNow tcpEndpointConfig (entries inc.log)).finTimeoutMs ∧
      row.settings.listener_tos.val = 4 * listenerDiffserv (entries inc.log) :=
  h .settings_reads (by decide)

theorem RowMatchesIncButKarn.retrans_sync (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state → row.send.una.val < row.send.max.val →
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
          (entries inc.log)[k]? = some (.report t .excessiveRetransmission)) :=
  h .retrans_sync (by decide)

theorem RowMatchesIncButKarn.window_probe_sync (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    WindowProbeSync row inc.agreed (entries inc.log) :=
  h .window_probe_sync (by decide)

theorem RowMatchesIncButKarn.rto_sync (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state →
      let rt := rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)
      rt.rto ≤ (row.rtt.rto.val : Rat) ∧
      row.rtt.short_syn_timeout = rt.shortSyn ∧
      (row.rtt.rto.val : Rat) ≤ TcpLayerRtoWhole.wholeRto tcpEndpointConfig.rto inc.agreed (entries inc.log) :=
  h .rto_sync (by decide)

theorem RowMatchesIncButKarn.retrans_timer_ge_lastSend (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state →
      row.timers.retransmit ≠ seq.FAR →
      row.send.una.val < row.send.max.val →
      ∀ t0 r0,
        lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log)
          (UInt32.ofNat row.send.una.val) = some (t0, r0) →
        (t0 : Rat) + r0 ≤ (row.timers.retransmit.val : Rat) :=
  h .retrans_timer_ge_lastSend (by decide)

theorem RowMatchesIncButKarn.last_send_rto (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state → established inc.agreed inc.proto = true →
      ∀ y t0 r0, outstanding (sndState inc.agreed inc.proto) y = true →
        lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log) y = some (t0, r0) →
        r0 ≤ (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto :=
  h .last_send_rto (by decide)

theorem RowMatchesIncButKarn.sent_before (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state →
      ∀ y : Nat, textStart row ≤ y →
        y < min (textStart row + row.send_buffer.len.val) (row.send.una.val + 2147483648) →
        TcpProtoSpec.sentBefore inc.agreed inc.proto (UInt32.ofNat y) =
          decide (y < row.send.max.val) :=
  h .sent_before (by decide)

theorem RowMatchesIncButKarn.written_eq (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state →
      TcpProtoSpec.written (entries inc.log) =
        TcpProtoSpec.sentNew inc.agreed (entries inc.log) +
          (textStart row + row.send_buffer.len.val - max row.send.max.val (textStart row)) :=
  h .written_eq (by decide)

theorem RowMatchesIncButKarn.send_buf_bytes (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state →
      let s := sendStream (entries inc.log)
      let finAcked : Nat :=
        match row.send.fin with
        | .Sent at' => if at'.val < row.send.una.val then 1 else 0
        | _ => 0
      let off := textStart row - (row.send.iss.val + 1) - finAcked
      s.length = off + row.send_buffer.len.val ∧
      ∀ k, k < row.send_buffer.len.val →
        s[off + k]? = some (ringByteAt lwB row.send_buffer k) :=
  h .send_buf_bytes (by decide)

theorem RowMatchesIncButKarn.recv_buf_bytes (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state → row.state ≠ .SynSent →
      let delivered := (receivedStream (entries inc.log)).length
      rcvdData inc.agreed inc.proto = delivered + row.recv_buffer.len.val ∧
      row.recv.next.val - (if row.recv.fin then 1 else 0) =
        row.recv.irs.val + 1 + rcvdData inc.agreed inc.proto ∧
      (row.recv_cold.urgent_signaled = true → row.recv.fin = false →
        row.recv_cold.consumed.val = row.recv.irs.val + 1 + delivered) ∧
      (¬ LetGo row → ∀ k, k < row.recv_buffer.len.val →
        let b := ringByteAt lwB row.recv_buffer k
        (peerOctets inc.agreed inc.proto)[delivered + k]? = some (some b) ∧
        (delivered + k, b) ∈ acceptedBytes inc.agreed inc.proto) :=
  h .recv_buf_bytes (by decide)

theorem RowMatchesIncButKarn.recv_early_bytes (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state → row.state ≠ .SynSent →
      ∀ r ∈ TcpLayerSackInv.boardOf (lwE.view row.early.rows) row.early.len,
        ∀ p, r.1 ≤ p → p < r.2 →
          let k := row.recv_buffer.len.val + (p - row.recv.next.val)
          let b := ringByteAt lwB row.recv_buffer k
          (recvOctets inc.agreed inc.proto).held.lookup (UInt32.ofNat p) = some b ∧
          (p - (row.recv.irs.val + 1), b) ∈ acceptedBytes inc.agreed inc.proto :=
  h .recv_early_bytes (by decide)

theorem RowMatchesIncButKarn.early_above_next (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state →
      ∀ r ∈ TcpLayerSackInv.boardOf (lwE.view row.early.rows) row.early.len,
        row.recv.next.val < r.1 :=
  h .early_above_next (by decide)

theorem RowMatchesIncButKarn.kept_fin_backed (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state → (keptPeerFin row).isSome = true →
      ∃ r ∈ TcpLayerSackInv.boardOf (lwE.view row.early.rows) row.early.len,
        r.2 = row.recv_cold.early_fin.val :=
  h .kept_fin_backed (by decide)

theorem RowMatchesIncButKarn.rx_urgent_floor (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state → row.state ≠ .SynSent → row.recv.fin = false →
      row.recv.irs.val + 1 ≤ row.recv.urgent.val ∧
      (row.recv_cold.urgent_signaled = false →
        ∀ v, rcvUpOffset inc.agreed inc.proto = some v →
          v ≤ (receivedStream (entries inc.log)).length) :=
  h .rx_urgent_floor (by decide)

theorem RowMatchesIncButKarn.crossing_offers (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state → established inc.agreed inc.proto = false →
      TcpProtoSpec.crossingSyns inc.proto = true → TcpProtoSpec.crossingOptionsSettled inc.proto = false →
      (TcpProtoSpec.ourSyns inc.proto).any (fun s => !s.wsValues.isEmpty) = true ∧
      (row.agreed.stamps = .On →
        (TcpProtoSpec.peerSyns inc.proto).any (fun s => !s.tsValues.isEmpty) = true ∧
        (TcpProtoSpec.ourSyns inc.proto).any (fun s => !s.tsValues.isEmpty) = true) :=
  h .crossing_offers (by decide)

theorem RowMatchesIncButKarn.syn_recv_crossing_offer (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    row.state = .SynReceived → row.send_cold.crossing ≠ .Settled →
      (TcpProtoSpec.ourSyns inc.proto).any (·.isInitialSyn) = true →
      (TcpProtoSpec.ourSyns inc.proto).any (fun s => !s.tsValues.isEmpty) =
        TcpLayerUser.connSynTimestampOffer row :=
  h .syn_recv_crossing_offer (by decide)

theorem RowMatchesIncButKarn.syn_unacked_fin_sent (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state → row.send.una = row.send.iss →
      (row.state = .FinWait1 ∨ row.state = .Closing) → row.send.fin ≠ conn.Fin.Queued :=
  h .syn_unacked_fin_sent (by decide)

theorem RowMatchesIncButKarn.early_fin_below_edge (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state → row.recv.fin = false →
      row.recv_cold.early_fin = seq.FAR ∨
        (row.state ≠ .SynSent ∧ row.recv_cold.early_fin.val < row.recv.edge.val) :=
  h .early_fin_below_edge (by decide)

theorem RowMatchesIncButKarn.syn_unacked_syn_acks (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state → row.send.una = row.send.iss →
      row.state ≠ .SynSent → TcpProtoSpec.crossingSyns inc.proto = false →
      ∀ s ∈ TcpProtoSpec.ourSyns inc.proto, s.isSynAck = true ∧
        (s.wsValues.isEmpty = true ↔ row.agreed.scaling = conn.Scaling.Off) :=
  h .syn_unacked_syn_acks (by decide)

theorem RowMatchesIncButKarn.syn_ack_ts_stamps (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state →
      ∀ s, (TcpProtoSpec.ourSyns inc.proto).find? (·.isSynAck) = some s →
        row.state ≠ .SynSent ∧
        (!s.tsValues.isEmpty) = (match row.agreed.stamps with | .On => true | .Off => false) :=
  h .syn_ack_ts_stamps (by decide)

theorem RowMatchesIncButKarn.syn_sent_edge (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    row.state = .SynSent → row.recv.next = seq.CYCLE ∧ row.recv.edge = row.recv.next :=
  h .syn_sent_edge (by decide)

theorem RowMatchesIncButKarn.syn_ack_ts_offer (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state → row.send.una = row.send.iss →
      row.state ≠ .SynSent → TcpProtoSpec.ourSyns inc.proto = [] →
      ∀ syn, TcpProtoSpec.peerInitialSyn inc.proto = some syn →
        ∃ pre e, (prefixes (entries inc.log)).find? synTakenPe = some (pre, e) ∧
          (match row.agreed.stamps with | .On => true | .Off => false) =
            (tsOfferSetting inc.agreed pre inc.start.isReopened && !syn.tsValues.isEmpty) :=
  h .syn_ack_ts_offer (by decide)

theorem RowMatchesIncButKarn.unacked_rx_le (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    UnackedRxLe row.state row.recv.next.val row.recv.edge.val inc.agreed inc.proto :=
  h .unacked_rx_le (by decide)

theorem RowMatchesIncButKarn.stream_closed (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    StreamClosed deviceMtu (network inc.pair) inc.agreed (entries inc.log) :=
  h .stream_closed (by decide)

theorem RowMatchesIncButKarn.early_last_newest (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    EarlyLastNewest lwE row inc :=
  h .early_last_newest (by decide)

theorem RowMatchesIncButKarn.orphan_release (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state →
      row.send.fin ≠ .None → row.orphaned = true → OrphanReleaseRecorded row (entries inc.log) :=
  h .orphan_release (by decide)

theorem RowMatchesIncButKarn.ka_owed_rxs_due (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state →
      row.keep_alive_owed = conn.KeepAlive.Owed →
      row.send.max = row.send.una →
      0 < row.probes_unanswered.val →
      ∀ r ∈ (rxs inc.proto).filter (fun r => r.d.action == .process),
        r.t + row.keep_alive_ms.val ≤ row.now.val :=
  h .ka_owed_rxs_due (by decide)

theorem RowMatchesIncButKarn.invalid_ack_sync (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    HasFourTuple row.state →
      ∀ (rb : Usize) (k : Std.Array U8 32#usize),
        match TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb deviceMtu k) inc.agreed inc.proto with
        | none => row.incarnation.recv_cold.invalid_ack_at = seq.FAR
        | some t => row.incarnation.recv_cold.invalid_ack_at.val = t :=
  h .invalid_ack_sync (by decide)

theorem RowMatchesIncButKarn.passive_binding_sync (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :

      (listens inc.log = true → ∃ p, row.listener_port = some p ∧
        awaitsAt nm (toHostLog l) = some ⟨boundToAddr row.bound, UInt16.ofNat p.val, none⟩) ∧
      (listens inc.log = false → row.listener_port = none) :=
  h .passive_binding_sync (by decide)

theorem RowMatchesIncButKarn.release_orphaned (h : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc) :
    (releasedIn inc.log = true → row.orphaned = true) ∧ row.incarnation.ended = none :=
  h .release_orphaned (by decide)

/-- With no FIN marker a live row's log records no CLOSE call (`fin_called_iff`). -/
theorem RowMatchesIncButKarn.no_close_call_of_fin_none
    (matched : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc)
    (live : HasFourTuple row.state) (fin : row.send.fin = .None) :
    (entries inc.log).any Entry.closeCall = false := by
  cases closeCall : (entries inc.log).any Entry.closeCall with
  | false => rfl
  | true => exact False.elim (((matched.fin_called_iff live).mpr closeCall) fin)

/-- In a log that records CLOSE using the application entry, the absence of a
FIN marker excludes every protocol CLOSE request. -/
theorem RowMatchesIncButKarn.no_close_requested_of_fin_none
    (matched : RowMatchesIncButKarn deviceMtu lwB lwE l nm row inc)
    (live : HasFourTuple row.state) (fin : row.send.fin = .None)
    (wire : ∀ t, Entry.wire (.closeRequested t) ∉ entries inc.log) :
    ∀ t, Event.closeRequested t ∉ inc.proto := by
  intro t requested
  change Event.closeRequested t ∈ proj (entries inc.log) at requested
  obtain ⟨entry, member, project⟩ := List.mem_filterMap.mp requested
  cases entry <;> simp [Entry.event?] at project
  case wire event =>
    subst event
    exact wire t member
  case user time call =>
    cases call <;> simp [Entry.event?] at project
    have closed : (entries inc.log).any Entry.closeCall = true :=
      List.any_eq_true.mpr ⟨Entry.user time .close, member, rfl⟩
    rw [matched.no_close_call_of_fin_none live fin] at closed
    cases closed

end

end TcpLayerTopFrame
