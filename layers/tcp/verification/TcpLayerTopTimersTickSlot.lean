import TcpLayerTopTimersReset

/-! # Phase 4 (`TcpLayerTopTimersTickSlot`): the invariant facts of one row slot

`SlotInv` gathers, for one row slot `i` holding `row`, every clause of `TcpTopInv`
that speaks of that slot alone (`RowsInv`, `NotBeforeInv`, `DueInv`, and the per-row
parts of `ClockInv` and `HostQueueInv`), with the host clock `clk`, `reports_owed`
`ro` and `advice_owed` `ao` as parameters. `slotInv_of_rel` reads it off the
invariant; `TcpLayerTopTimersTickFrame` puts a changed row back.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopTimersTickSlot

/-- The row at slot `i` is live and matches the last incarnation `inc` of its record. -/
def ActiveAt {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg))
    (i : Usize) (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  row.state ≠ .Closed ∧
  (cs (slotRecordId i row)).getLast? = some inc ∧
  RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc

theorem activeRowInc_iff {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg} :
    ActiveRowInc mem laws s cs l i row inc ↔ SlotSome mem s i row ∧ ActiveAt laws cs l i row inc :=
  Iff.rfl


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
  sv.send.max.val < seq.LIMIT.val ∧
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
  (sv.agreed.scaling = conn.Scaling.On ↔
    (TcpProtoSpec.peerSyns pProto).any (fun s => !s.wsValues.isEmpty) = true) ∧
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
    sv.send_cold.ep_seg_sent.val ≤ sv.send_cold.ep_seg_budget.val ∧
    (sv.send_cold.ep_seg_sent.val > 0 → sv.send_cold.ep_first_seq.val < sv.send.max.val) ∧
    (sv.send_cold.ep_seg_sent.val > 0 → sv.send_cold.ep_last_seq.val < sv.send.max.val) ∧
    ∀ i s n, i < pTr.length →
      pTr[i]? = some (.sent s n) →
      streamSend prev.agreed (proj (pTr.take i)) s.seg = true →
      (lossEpisode prev.agreed (pTr.take i)).1 = some ep →
      (∃ y : Nat, sv.send.max.val ≤ y ∧ y < sv.send.max.val ∧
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
      sv.send.max.val ≤ sv.congestion.recover.val + 1) ∧
    (∀ rp, rtoRecoveryPoint prev.agreed pTr = some rp →
      rp = UInt32.ofNat (sv.congestion.recover.val + 1) ∧
      sv.congestion.recover.val + 1 ≤ sv.send.max.val)) ∧
  (sv.send_cold.prev_loss_end = 0#u64 ∧ (lossEpisode prev.agreed pTr).2 = none ∨
    ∃ w, (lossEpisode prev.agreed pTr).2 = some w ∧ sv.send_cold.prev_loss_end ≠ 0#u64 ∧
      UInt32.ofNat sv.send_cold.prev_loss_start.val = w.start ∧
      UInt32.ofNat sv.send_cold.prev_loss_end.val = w.windowEnd ∧
      sv.send_cold.prev_loss_start.val < sv.send_cold.prev_loss_end.val ∧
      sv.send.max.val < sv.send_cold.prev_loss_end.val ∧
      sv.send_cold.prev_loss_end.val - sv.send_cold.prev_loss_start.val < 2147483648 ∧
      sv.send_cold.prev_loss_start.val - sv.send.max.val < 2147483648) ∧
  (ectEver pProto = true → sv.agreed.ecn = .On) ∧
  (ecnMayMark pProto = true → sv.agreed.ecn = .On) ∧
  (ecnRequired pProto = true → sv.agreed.ecn = .On) ∧
  (eceOn pProto = true ↔ sv.ecn.ece_owed = true) ∧
  (cwrPending prev.agreed pProto = true → sv.ecn.cwr_owed = true) ∧
  (sv.ecn.cwr_owed = true → ectEver pProto = true → cwrPending prev.agreed pProto = true) ∧
  (sv.send.max.val ≤ sv.ecn.reduced_until.val → reducedThisWindow prev.agreed pTr = true) ∧
  (match urgentEndOffset pTr with
   | none => sv.send_cold.urgent_active = false
   | some off =>
       sv.send_cold.urgent.val = sv.send.iss.val + 1 + off ∧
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
  (let net := match ends.network with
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
  sv.agreed.receive_mss.val + 20 ≤ 1480 ∧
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
  sv.state = .TimeWait

/-- Every clause of the invariant about slot `i` holding `row`. -/
structure SlotInv {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)
    (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) (clk : U64) (ro ao : Bool)
    (i : Usize) (row : conn.Conn Bf Rn) : Prop where
  row_now_le : row.now.val ≤ clk.val
  reports_owed_sound : ro = false → row.reports.pending = false
  advice_owed_sound : ao = false → row.retrans.negative_advice_owed = false
  cold_mask_sound : ColdMaskSound row
  live_no_reset : row.state ≠ .Closed → row.reset = conn.Reset.None
  live_no_close_report : row.state ≠ .Closed →
    row.reports.close = conn.CloseReport.None
  est_fin_none : row.state = .Established → row.send.fin = .None
  rx_shift_eq :
    tcpShiftFor ((bufLaw laws).view row.recv_buffer.storage).length =
      tcpShiftFor config.receive_bytes.val
  retrans_limits_wf : row.retrans.r2_syn_ms = 180000#u64
  syn_una_iss_sync : HasFourTuple row.state →
    ((row.state = .SynSent ∨ row.state = .SynReceived) → row.send.una = row.send.iss) ∧
    (row.send.una = row.send.iss →
      row.state = .SynSent ∨ row.state = .SynReceived ∨ row.state = .FinWait1 ∨ row.state = .Closing)
  ts_offset_sync : HasFourTuple row.state →
    let net := match row.ends.network with
      | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
      | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv
    row.send_cold.ts_offset.val =
      (tcpTsOffset key net (UInt16.ofNat row.ends.local_port.val)
        (UInt16.ofNat row.ends.remote_port.val)) % 4294967296
  receive_shift_sync : HasFourTuple row.state →
    row.agreed.receive_shift.val =
      (match row.state, row.agreed.scaling with
       | .SynSent, _ => tcpShiftFor config.receive_bytes.val
       | _, .On => tcpShiftFor config.receive_bytes.val
       | _, .Off => 0)
  pre_sync_clean :
    (row.state = .Closed →
      row.recv.edge.val - row.recv.next.val ≤ 1073741824) ∧
    (row.state = .Listen →
      row.send.fin = conn.Fin.None ∧ row.recv.fin = false ∧
      row.recv_buffer.len = 0#usize ∧
      row.recv.edge.val - row.recv.next.val ≤ 1073741824) ∧
    (row.state = .SynSent →
      row.recv.fin = false ∧ row.recv_buffer.len = 0#usize ∧
      row.send.max.val ≤ row.send.iss.val + 1 ∧
      row.agreed.receive_shift.val = tcpShiftFor config.receive_bytes.val ∧
      row.early.len = 0#usize)
  send_max_le_buf : HasFourTuple row.state →
    row.send.max.val ≤ textStart row + row.send_buffer.len.val +
      (match row.send.fin with | .Sent at' => if row.send.una.val ≤ at'.val then 1 else 0 | _ => 0)
  slot_wf :
    RingWf (bufLaw laws) row.recv_buffer ∧
    RingWf (bufLaw laws) row.send_buffer ∧
    config.receive_bytes.val ≤ ((bufLaw laws).view row.recv_buffer.storage).length ∧
    config.send_bytes.val ≤ ((bufLaw laws).view row.send_buffer.storage).length ∧
    config.runs.val ≤ ((runsLaw laws).view row.early.rows).length ∧
    config.runs.val ≤ ((runsLaw laws).view row.sacked.rows).length ∧
    TcpLayerSackInv.SackBoardInv (runsLaw laws) row ∧
    TcpLayerSackInv.RunsInv (runsLaw laws) row.early row.recv.next.val
      (min row.recv.edge.val
        (row.recv.next.val +
          (((bufLaw laws).view row.recv_buffer.storage).length - row.recv_buffer.len.val))) ∧
    row.ack_delay_ms.val ≤ 200 ∧
    row.challenge.count.val ≤ row.settings.challenge_limit.val ∧
    (row.keep_alive_ms = seq.FAR ∨
      (1 ≤ row.keep_alive_ms.val ∧ row.keep_alive_ms.val ≤ seq.FAR.val / 4)) ∧
    (row.user_timeout_ms = seq.FAR ∨
      (1 ≤ row.user_timeout_ms.val ∧ row.user_timeout_ms.val ≤ seq.FAR.val / 4)) ∧
    (row.idle = conn.Idle.Off ↔
      (row.keep_alive_ms = seq.FAR ∧ row.user_timeout_ms = seq.FAR)) ∧
    (row.state = .Closed →
      row.owes = (match row.reset with | conn.Reset.None => false | conn.Reset.Owed .. => true) ∧
      row.timers.wake = seq.FAR ∧
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0) ∧
    (row.state = .Listen →
      row.timers.wake = seq.FAR ∧
      ∃ inc, (cs (slotRecordId i row)).getLast? = some inc ∧
        RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc ∧
        row.generation.val > 0) ∧
    (HasFourTuple row.state →
      seq.CYCLE.val ≤ row.send.iss.val ∧
      row.send.iss.val ≤ row.send.una.val ∧
      row.send.una.val ≤ row.send.next.val ∧
      row.send.next.val ≤ row.send.max.val ∧
      row.send.max.val < seq.LIMIT.val ∧
      row.send.max.val - row.send.una.val ≤ 1073741826 ∧
      row.send.window.val ≤ 1073741824 ∧
      row.send.max_window.val ≤ 1073725440 ∧
      row.agreed.send_shift.val ≤ 14 ∧
      row.agreed.receive_shift.val ≤ 14 ∧
      seq.CYCLE.val ≤ row.recv.irs.val ∧
      row.recv.irs.val ≤ row.recv.next.val ∧
      row.recv.next.val ≤ row.recv.edge.val ∧
      row.recv.edge.val - row.recv.next.val ≤ 1073741824 ∧
      row.recv.edge.val - row.recv.next.val ≤ 65535 * 2 ^ row.agreed.receive_shift.val ∧
      row.recv.edge.val < seq.LIMIT.val - 1 ∧
      (RttProofs.config row.rtt_config).Valid ∧
      (RttProofs.tcp row.rtt).Bounded ∧
      1000 ≤ row.rtt.rto.val ∧ row.rtt.rto.val ≤ 60000 ∧
      row.keep_alive_from.val ≤ row.now.val ∧
      row.retrans.una_since.val ≤ row.now.val ∧
      row.outstanding_since.val ≤ row.now.val ∧
      row.last_heard.val ≤ row.now.val ∧
      TxChecksumAndMtuOk row ∧
      CongestionWf row.congestion row.cc.cubic ∧
      (∀ at' : U64, row.send.fin = conn.Fin.Sent at' →
        (row.send.una.val ≤ at'.val → at'.val = textStart row + row.send_buffer.len.val) ∧
        (at'.val < row.send.una.val → row.send_buffer.len.val = 0)) ∧
      row.recv.edge.val - row.recv.next.val ≤
        ((bufLaw laws).view row.recv_buffer.storage).length - row.recv_buffer.len.val ∧
      (row.retrans.probe_since = seq.FAR ∨ row.retrans.probe_since.val ≤ row.now.val) ∧
      ∃ inc, (cs (slotRecordId i row)).getLast? = some inc ∧
        RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc ∧
        row.generation.val > 0)
  reopen_saved_sync : ∀ inc, ActiveAt laws cs l i row inc →
    row.reopen.from_tw = true →
    row.state = .SynReceived ∧
    inc.start = .reopened ∧
    ∃ sv pre prev, row.reopen.saved = some sv ∧
      cs (slotRecordId i row) = pre ++ [prev, inc] ∧
      ReopenBody config key inc prev sv row.settings row.reopen.prev_max row.ends
        ((bufLaw laws).view row.recv_buffer.storage).length row.now.val
  rto_floor : ∀ inc, ActiveAt laws cs l i row inc →
    row.timers.retransmit ≠ seq.FAR →
    ∃ t_arm, t_arm ≤ row.now.val ∧
      min (t_arm + max 1000 row.rtt.rto.val) seq.FAR.val ≤ row.timers.retransmit.val
  persist_floor : ∀ inc, ActiveAt laws cs l i row inc →
    row.timers.persist ≠ seq.FAR →
    ∃ t_arm, t_arm ≤ row.now.val ∧
      min (t_arm + 1) seq.FAR.val ≤ row.timers.persist.val
  persist_at_una : ∀ inc, ActiveAt laws cs l i row inc →
    PersistWake clk row
  time_wait_exact : ∀ inc, ActiveAt laws cs l i row inc →
    row.state = .TimeWait →
    row.timers.time_wait.val =
      min (TcpProtoSpec.twAnchor inc.agreed inc.proto + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
    row.incarnation.tw_at_far =
      decide (TcpProtoSpec.twAnchor inc.agreed inc.proto + 2 * TcpProtoSpec.mslMs = seq.FAR.val)
  time_wait_only :
    row.state ≠ .TimeWait →
    row.timers.time_wait = seq.FAR ∧ row.incarnation.tw_at_far = false
  user_timeout_valid :
    row.user_timeout_at ≠ seq.FAR →
    row.user_timeout_ms ≠ seq.FAR ∧
    HasFourTuple row.state ∧
    (row.send.una.val < row.send.max.val ∨
     (row.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.probes_unanswered.val))
  idle_positive_and_eligible :
    row.timers.idle ≠ seq.FAR →
    IdleEligibleOrUserTimeoutActive row ∧
    ∃ t_arm, t_arm ≤ row.now.val ∧ t_arm < row.timers.idle.val
  idle_deadlines_exact :
    row.timers.idle.val = min row.keep_alive_at.val row.user_timeout_at.val ∧
    (row.keep_alive_ms = seq.FAR → row.keep_alive_owed = conn.KeepAlive.No) ∧
    (row.idle = conn.Idle.Off →
      row.keep_alive_at = seq.FAR ∧
      row.user_timeout_at = seq.FAR ∧
      row.keep_alive_owed = conn.KeepAlive.No) ∧
    (row.idle = conn.Idle.On →
      row.keep_alive_at.val = keepAliveDeadline row ∧
      row.user_timeout_at.val = userTimeoutDeadline row)
  rtt_min_floor :
    1000 ≤ row.rtt_config.minimum.val ∧
    row.rtt_config =
      { granularity := 1#u64, initial_rto := 1000#u64,
        minimum := 1000#u64, maximum := some 60000#u64 }
  timers_wake_eq :
    row.timers.wake.val =
      min row.timers.retransmit.val
        (min row.timers.ack.val
          (min row.timers.time_wait.val
            (min row.timers.persist.val row.timers.idle.val)))

  owed_conn_replies : ∀ inc, ActiveAt laws cs l i row inc →
    TcpProtoSpec.owedReplies inc.agreed inc.proto ≠ [] →
    RowReadyOrDeferred row
  active_open_syn_due : ∀ inc, ActiveAt laws cs l i row inc →
    row.state = .SynSent → row.send.next = row.send.iss →
    RowReadyOrDeferred row
  ack_deadline_armed : ∀ inc idx rx, ActiveAt laws cs l i row inc →
    inc.proto[idx]? = some (.received rx) →
    TcpProtoSpec.needsAck inc.agreed (inc.proto.take idx) rx = true →
    (∀ k tx, idx < k → inc.proto[k]? = some (.sent tx) →
      TcpProtoSpec.acksRx inc.agreed (inc.proto.take idx) rx tx = false) →
    row.state ≠ .Closed ∧ row.state ≠ .Listen ∧ row.state ≠ .SynSent ∧
    ((row.ack_owed = true ∧ row.owes = true) ∨
     (row.ack_owed = true ∧ (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∧
       (AckDeferredBelow l (slotRecordId i row) rx ∨ rx.t + TcpProtoSpec.ackDelayMs ≤ clk.val)) ∨
     (row.timers.ack ≠ seq.FAR ∧ row.timers.ack.val < rx.t + TcpProtoSpec.ackDelayMs))
  unacked_rto_armed : ∀ inc t0, ActiveAt laws cs l i row inc →
    TcpProtoSpec.earliestOutstanding inc.agreed inc.proto = some t0 →
    row.send.una.val < row.send.max.val ∧
    (RowReadyOrDeferred row ∨ row.timers.retransmit ≠ seq.FAR ∨
      seq.FAR.val ≤ clk.val + max 1000 row.rtt.rto.val)
  zwp_armed : ∀ inc b, ActiveAt laws cs l i row inc →
    TcpProtoSpec.peerAckWindow inc.agreed inc.proto = some (b, 0) →
    0 < row.send_buffer.len.val →
    (row.send.una = row.send.next →
      RowReadyOrDeferred row ∨ row.timers.persist ≠ seq.FAR ∨
        seq.FAR.val ≤ clk.val + max 1000 row.rtt.rto.val) ∧
    (row.send.una.val < row.send.next.val →
      RowReadyOrDeferred row ∨ row.timers.retransmit ≠ seq.FAR ∨
        seq.FAR.val ≤ clk.val + max 1000 row.rtt.rto.val)
  fin_queued_progress : ∀ inc, ActiveAt laws cs l i row inc →
    row.send.fin = conn.Fin.Queued →
    RowReadyOrDeferred row ∨
    row.send.una.val < row.send.max.val ∨
    row.timers.persist ≠ seq.FAR ∨
    seq.FAR.val ≤ clk.val + max 1000 row.rtt.rto.val
  fin_queued_ready : ∀ inc, ActiveAt laws cs l i row inc →
    row.send.fin = conn.Fin.Queued →
    row.send.una = row.send.max →
    row.send_buffer.len = 0#usize →
    RowReadyOrDeferred row
  unsent_progress : ∀ inc, ActiveAt laws cs l i row inc →
    HasFourTuple row.state →
    row.state ≠ .SynSent →
    0 < row.send_buffer.len.val →
    row.send.una = row.send.max →
    RowReadyOrDeferred row ∨
    row.timers.persist ≠ seq.FAR ∨
    seq.FAR.val ≤ clk.val + max 1000 row.rtt.rto.val
  pending_reset_tracked :
    row.reset ≠ conn.Reset.None → row.owes = true
  pending_report_pullable : ∀ inc, ActiveAt laws cs l i row inc →
    ¬ TcpProtoSpec.NoPendingEndpointObligations tcpEndpointConfig inc.agreed
        (entries inc.log) inc.start.isReopened →
    row.reports.pending = true ∧ ro = true


section

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- The slot facts of every present slot, read off the invariant groups. -/
theorem slotInv_of_invs {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)}
    (hci : ClockInv mem laws config.receive_bytes key s l)
    (hq : HostQueueInv mem laws s l)
    (hRows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l)
    (hdue : DueInv mem laws s cs l)
    {i : Usize} {row : conn.Conn Bf Rn} (hs : SlotSome mem s i row) :
    SlotInv laws config key cs l s.clock s.reports_owed s.advice_owed i row where
  row_now_le := hci.row_now_le i row hs
  reports_owed_sound := fun h => hq.reports_owed_sound h i row hs
  advice_owed_sound := fun h => hq.advice_owed_sound h i row hs
  cold_mask_sound := hRows.cold_mask_sound i row hs
  live_no_reset := hRows.live_no_reset i row hs
  live_no_close_report := hRows.live_no_close_report i row hs
  est_fin_none := hRows.est_fin_none i row hs
  rx_shift_eq := hRows.rx_shift_eq i row hs
  retrans_limits_wf := hRows.retrans_limits_wf i row hs
  syn_una_iss_sync := hRows.syn_una_iss_sync i row hs
  ts_offset_sync := hRows.ts_offset_sync i row hs
  receive_shift_sync := hRows.receive_shift_sync i row hs
  pre_sync_clean := hRows.pre_sync_clean i row hs
  send_max_le_buf := hRows.send_max_le_buf i row hs
  slot_wf := hRows.slot_wf i row hs
  reopen_saved_sync := fun inc ha => hRows.reopen_saved_sync i row inc ⟨hs, ha⟩
  rto_floor := fun inc ha => hnb.rto_floor i row inc ⟨hs, ha⟩
  persist_floor := fun inc ha => hnb.persist_floor i row inc ⟨hs, ha⟩
  persist_at_una := fun inc ha => hnb.persist_at_una i row inc ⟨hs, ha⟩
  time_wait_exact := fun inc ha => hnb.time_wait_exact i row inc ⟨hs, ha⟩
  time_wait_only := hnb.time_wait_only i row hs
  user_timeout_valid := hnb.user_timeout_valid i row hs
  idle_positive_and_eligible := hnb.idle_positive_and_eligible i row hs
  idle_deadlines_exact := hnb.idle_deadlines_exact i row hs
  rtt_min_floor := hnb.rtt_min_floor i row hs
  timers_wake_eq := hnb.timers_wake_eq i row hs
  owed_conn_replies := fun inc ha => hdue.owed_conn_replies i row inc ⟨hs, ha⟩
  active_open_syn_due := fun inc ha => hdue.active_open_syn_due i row inc ⟨hs, ha⟩
  ack_deadline_armed := fun inc idx rx ha => hdue.ack_deadline_armed i row inc idx rx ⟨hs, ha⟩
  unacked_rto_armed := fun inc t0 ha => hdue.unacked_rto_armed i row inc t0 ⟨hs, ha⟩
  zwp_armed := fun inc b ha => hdue.zwp_armed i row inc b ⟨hs, ha⟩
  fin_queued_progress := fun inc ha => hdue.fin_queued_progress i row inc ⟨hs, ha⟩
  fin_queued_ready := fun inc ha => hdue.fin_queued_ready i row inc ⟨hs, ha⟩
  unsent_progress := fun inc ha => hdue.unsent_progress i row inc ⟨hs, ha⟩
  pending_reset_tracked := hdue.pending_reset_tracked i row hs
  pending_report_pullable := fun inc ha => hdue.pending_report_pullable i row inc ⟨hs, ha⟩


/-- `ReopenBody` holds for a later row clock: the clock enters it only as an upper
bound already passed (`ts_bytes_at`, the TS.Recent idle limit) and as the time after
which nothing more is sent on the saved connection. -/
theorem reopenBody_now_mono {inc prev : Inc Msg} {sv : conn.Incarnation} {settings : conn.Settings} {prevMax : U64}
    {ends : conn.Ends} {storLen n n' : Nat}
    (h : ReopenBody config key inc prev sv settings prevMax ends storLen n) (hle : n ≤ n') :
    ReopenBody config key inc prev sv settings prevMax ends storLen n' := by
  unfold ReopenBody at h ⊢
  dsimp only at h ⊢
  repeat (refine ⟨h.1, ?_⟩; replace h := h.2)
  refine ⟨fun hs => ?_, ?_⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h.1 hs
    refine ⟨a1, a2, by omega, a4, a5, a6, fun tc htc => ?_⟩
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := a7 tc htc
    exact ⟨b1, b2, b3, fun hv => by have := b4 hv; omega, b5, b6⟩
  · replace h := h.2
    repeat (refine ⟨h.1, ?_⟩; replace h := h.2)
    refine ⟨fun t ht => ?_, h.2⟩
    rw [h.1 t (by omega), h.1 n' hle]

end

end TcpLayerTopTimersTickSlot
