import TcpLayerTopInv

/-! # A record's connection log ends and the next one starts: the step's shape

RFC 9293 §3.10.7.4 (second and fourth checks), RFC 6191 and §3.6.1 MAY-2: a
SYN-RECEIVED row that takes a reset or an in-window SYN goes back to LISTEN
(passive OPEN) or back to the TIME-WAIT it was reopened from. The record's
connection log ends with that arrival (`RxAction.toListen`) and the next log
starts (`Start.listen` or `Start.resumed`). The slot keeps the record: same
row, same generation, now LISTEN or TIME-WAIT.

This module names the pieces of that step, for both cases at once:

* `endEv`, `endInc`, `endCs`: the host event, the ended log and the record's
  logs after it (`init ++ [ended, next]`).
* `SlotWf`: `RowsInv.slot_wf` for one slot, with the record's last log and
  name given (it unfolds to the field as written).
* `EndNextStep`: every fact about the host state, the row before and after,
  and the two logs that the invariant step (`TcpLayerTopHandshakeSynRecvEndNextRows`)
  reads. The per-row facts of the new LISTEN or TIME-WAIT row are proved by
  the two cases' own modules.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvEndNextDefs

/-- The host event of the arrival that ends record `nm`'s log. -/
def endEv (nm : Nat) (p : Lookup.Pair AddressesRoutes.Address) (x : Rx) (m : RecvMore) :
    CallsEv Msg :=
  .host (.conn nm ⟨some p, none, .entry (.received x m)⟩)

/-- The ended log: the record's last log with the arrival. -/
def endInc (inc : Inc Msg) (x : Rx) (m : RecvMore) : Inc Msg :=
  { inc with own := inc.own ++ [.entry (.received x m)] }

/-- The record's logs after the step: the ended log, then the next one. -/
def endCs (cs : Nat → List (Inc Msg)) (nm : Nat) (init : List (Inc Msg))
    (inc : Inc Msg) (x : Rx) (m : RecvMore) (d : Inc Msg) : Nat → List (Inc Msg) :=
  fun n => if n = nm then init ++ [endInc inc x m, d] else cs n

/-- `RowsInv.slot_wf` for one slot whose record is `nm` and whose record's
last log is `last`. -/
def SlotWf {Bf Rn : Type} {M Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (config : memory.Config) (last : Option (Inc Msg))
    (l : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) : Prop :=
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
      ∃ inc, last = some inc ∧
        RowMatchesInc (bufLaw laws) (runsLaw laws) l (nm) row inc ∧
        row.generation.val > 0) ∧
    (HasFourTuple row.state →
      seq.CYCLE.val ≤ row.send.iss.val ∧
      row.send.iss.val ≤ row.send.una.val ∧
      row.send.una.val ≤ row.send.next.val ∧
      row.send.next.val ≤ row.send.max.val ∧
      row.send.max.val < seq.LIMIT.val ∧
      (row.send.max.val - row.send.una.val + finRoom row.send.fin ≤ 1073741826 ∧ sendEnd row + 3 + isnRoom row ≤ seq.LIMIT.val) ∧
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
      ∃ inc, last = some inc ∧
        RowMatchesInc (bufLaw laws) (runsLaw laws) l (nm) row inc ∧
        row.generation.val > 0)

/-- `RowsInv.slot_wf` read at one slot is `SlotWf` of that slot. -/
theorem slotWf_of_rowsInv {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hRows : RowsInv mem laws config key s cs l) {i : Usize} {row : conn.Conn Bf Rn}
    (hs : SlotSome mem s i row) :
    SlotWf laws config (cs (slotRecordId i row)).getLast? l (slotRecordId i row) row :=
  hRows.slot_wf i row hs

/-- What the step that ends record `slotRecordId at_ row`'s log with the
arrival `x` and starts the next log `d` reads: the row and its log before,
the arrival, the ended log and the next one, the host state after (`s'`), and
the row after (`row'`, LISTEN or TIME-WAIT) with the invariant's facts about
its slot read against `d`. -/
structure EndNextStep {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)
    (s s' : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg))
    (now : U64) (at_ : Usize) (row row' : conn.Conn Bf Rn)
    (init : List (Inc Msg)) (inc : Inc Msg) (x : Rx) (m : RecvMore) (d : Inc Msg) : Prop where
  -- The row and its record before the arrival.
  slot : SlotSome mem s at_ row
  syn_recv : row.state = .SynReceived
  cs_nm : cs (slotRecordId at_ row) = init ++ [inc]
  match0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc
  -- The arrival.
  act : x.d.action = .toListen
  xt : x.t = (tcpHostForm config.receive_bytes key).clock l now
  fits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
    x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
    m.localAddress = inc.pair.localSocket.address
  dispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair)
  -- The ended log.
  inc1_ok : (endInc inc x m).Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
  inc1_closed : ∃ net, network inc.pair = some net ∧
    EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
      inc.agreed (entries (endInc inc x m).log) inc.start.isReopened ∧
    NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries (endInc inc x m).log) inc.start.isReopened
  inc1_syns_ws : TcpProtoSpec.crossingSyns (endInc inc x m).proto = false →
    (∀ s1 ∈ TcpProtoSpec.ourSyns (endInc inc x m).proto,
      ∀ s2 ∈ TcpProtoSpec.ourSyns (endInc inc x m).proto,
      s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
    (∀ s1 ∈ TcpProtoSpec.peerSyns (endInc inc x m).proto,
      ∀ s2 ∈ TcpProtoSpec.peerSyns (endInc inc x m).proto,
      s1.wsValues.isEmpty = s2.wsValues.isEmpty)
  -- The next log.
  d_own : d.own = []
  d_pair : d.pair = inc.pair
  d_not_ended : ended d.proto = false
  follows : Follows (init.getLast?.map Inc.toConn) (endInc inc x m).toConn d.toConn
  d_ok : d.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
  reopens : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (init ++ [endInc inc x m, d])
  d_clean : ∀ y m0, (d.start = .reopened ∧
    d.carried.getLast? = some (.entry (.received y m0))) →
    y.d.queued = [] ∧ y.seg.header.flags.fin = false
  d_syns_ws : TcpProtoSpec.crossingSyns d.proto = false →
    (∀ s1 ∈ TcpProtoSpec.ourSyns d.proto, ∀ s2 ∈ TcpProtoSpec.ourSyns d.proto,
      s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
    (∀ s1 ∈ TcpProtoSpec.peerSyns d.proto, ∀ s2 ∈ TcpProtoSpec.peerSyns d.proto,
      s1.wsValues.isEmpty = s2.wsValues.isEmpty)
  start_clean : TcpProtoSpec.nextStart (endInc inc x m).toConn = .listen →
    TcpProtoSpec.proj (TcpProtoSpec.entries
      (TcpProtoSpec.startPrefix (endInc inc x m).agreed (endInc inc x m).log)) = []
  -- The host's listener rules after the step.
  list_end : ∀ aw ∈ (stateOf (init ++ [endInc inc x m, d])
      ((subLog (slotRecordId at_ row) (toHostLog l)).length + 1)
      (awaitsAt (slotRecordId at_ row) (toHostLog l ++
        [.conn (slotRecordId at_ row) ⟨some inc.pair, none, .entry (.received x m)⟩]))).listening,
    ∀ nm', nm' ≠ slotRecordId at_ row → ∀ aw' ∈ (recordAt cs (toHostLog l) nm').listening,
      awaitsOverlap aw aw' = false ∧ awaitsOverlap aw' aw = false
  to_end : nextStart (endInc inc x m).toConn = .listen →
    (d.start = .fresh ↔ ∃ aw, awaitsAt (slotRecordId at_ row) (toHostLog l) = some aw ∧
      otherListenerAt cs (toHostLog l) (slotRecordId at_ row) aw) ∧
    (d.start = .listen ↔ ¬ ∃ aw, awaitsAt (slotRecordId at_ row) (toHostLog l) = some aw ∧
      otherListenerAt cs (toHostLog l) (slotRecordId at_ row) aw)
  -- The host state after.
  clk : s'.clock.val = max now.val s.clock.val
  owed : s'.owed = s.owed
  owed_start : s'.owed_start = s.owed_start
  owed_len : s'.owed_len = s.owed_len
  key_eq : s'.key = s.key
  turn : s'.turn = s.turn
  reports_owed : s'.reports_owed = s.reports_owed
  advice_owed : s'.advice_owed = s.advice_owed
  deferred_mask : s'.deferred_mask = s.deferred_mask
  deferred_at : s'.deferred_at = s.deferred_at
  count : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
    mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows
  other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
    mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j
  at_row : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some row')
  -- The row after.
  next_state : row'.state = .Listen ∨ row'.state = .TimeWait
  not_closed : row'.state ≠ .Closed
  not_syn_sent : row'.state ≠ .SynSent
  not_established : row'.state ≠ .Established
  generation : row'.generation = row.generation
  reset : row'.reset = row.reset
  reports_kept : row'.reports.close = row.reports.close ∧ row'.reports.pending = row.reports.pending ∧
    rowPendingReports row' = rowPendingReports row
  negative_advice : row'.retrans.negative_advice_owed = row.retrans.negative_advice_owed
  cold : ColdMaskSound row'
  now_le : row'.now.val ≤ s'.clock.val
  deferred_bit : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 →
    (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0
  /-- A deferred row after the step is live at the deferral time
  (`restore_time_wait_at` closes a restored row whose deadline has passed). -/
  tw_live : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 →
    TcpLayerTopInv.DeferredTwLive s.deferred_at row'
  rx_storage : row'.recv_buffer.storage = row.recv_buffer.storage
  rtt_config : row'.rtt_config = row.rtt_config
  from_tw : row'.reopen.from_tw = false
  ends_eq : HasFourTuple row'.state → row'.ends = row.ends
  -- `RowsInv` at the slot.
  retrans_wf : row'.retrans.r2_syn_ms = 180000#u64
  syn_una_iss : HasFourTuple row'.state →
    ((row'.state = .SynSent ∨ row'.state = .SynReceived) → row'.send.una = row'.send.iss) ∧
    (row'.send.una = row'.send.iss →
      row'.state = .SynSent ∨ row'.state = .SynReceived ∨ row'.state = .FinWait1 ∨ row'.state = .Closing)
  ts_offset : HasFourTuple row'.state →
    let net := match row'.ends.network with
      | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
      | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv
    row'.send_cold.ts_offset.val =
      (tcpTsOffset key net (UInt16.ofNat row'.ends.local_port.val)
        (UInt16.ofNat row'.ends.remote_port.val)) % 4294967296
  receive_shift : HasFourTuple row'.state →
    row'.agreed.receive_shift.val =
      (match row'.state, row'.agreed.scaling with
       | .SynSent, _ => tcpShiftFor config.receive_bytes.val
       | _, .On => tcpShiftFor config.receive_bytes.val
       | _, .Off => 0)
  pre_sync : (row'.state = .Closed →
      row'.recv.edge.val - row'.recv.next.val ≤ 1073741824) ∧
    (row'.state = .Listen →
      row'.send.fin = conn.Fin.None ∧ row'.recv.fin = false ∧
      row'.recv_buffer.len = 0#usize ∧
      row'.recv.edge.val - row'.recv.next.val ≤ 1073741824) ∧
    (row'.state = .SynSent →
      row'.recv.fin = false ∧ row'.recv_buffer.len = 0#usize ∧
      row'.send.max.val ≤ row'.send.iss.val + 1 ∧
      row'.agreed.receive_shift.val = tcpShiftFor config.receive_bytes.val ∧
      row'.early.len = 0#usize)
  send_max_le_buf : HasFourTuple row'.state →
    row'.send.max.val ≤ textStart row' + row'.send_buffer.len.val +
      (match row'.send.fin with | .Sent at' => if row'.send.una.val ≤ at'.val then 1 else 0 | _ => 0)
  slot_wf : SlotWf laws config (some d) (l ++ [endEv (slotRecordId at_ row) inc.pair x m])
    (slotRecordId at_ row) row'
  unique_listen : row'.state = .Listen → ∀ j r2, j ≠ at_ → SlotSome mem s j r2 →
    r2.state = .Listen → row'.ends.local_port = r2.ends.local_port →
    bounds_overlap row'.bound r2.bound = ok false ∧ bounds_overlap r2.bound row'.bound = ok false
  -- `NotBeforeInv` at the slot.
  rto_floor : row'.timers.retransmit ≠ seq.FAR →
    ∃ t_arm, t_arm ≤ row'.now.val ∧
      min (t_arm + max 1000 row'.rtt.rto.val) seq.FAR.val ≤ row'.timers.retransmit.val
  persist_floor : row'.timers.persist ≠ seq.FAR →
    ∃ t_arm, t_arm ≤ row'.now.val ∧
      min (t_arm + 1) seq.FAR.val ≤ row'.timers.persist.val
  persist_at_una : row'.timers.persist ≠ seq.FAR → row'.send.next = row'.send.una
  fin_ready : row'.send.fin = conn.Fin.Queued → row'.send.una = row'.send.max →
    row'.send_buffer.len = 0#usize → RowReadyOrDeferred row'
  time_wait_exact : row'.state = .TimeWait →
    row'.timers.time_wait.val =
      min (TcpProtoSpec.twAnchor d.agreed d.proto + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
    row'.incarnation.tw_at_far =
      decide (TcpProtoSpec.twAnchor d.agreed d.proto + 2 * TcpProtoSpec.mslMs = seq.FAR.val)
  time_wait_only : row'.state ≠ .TimeWait →
    row'.timers.time_wait = seq.FAR ∧ row'.incarnation.tw_at_far = false
  user_timeout_valid : row'.user_timeout_at ≠ seq.FAR →
    row'.user_timeout_ms ≠ seq.FAR ∧
    HasFourTuple row'.state ∧
    (row'.send.una.val < row'.send.max.val ∨
     (row'.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row'.probes_unanswered.val))
  idle_positive : row'.timers.idle ≠ seq.FAR →
    IdleEligibleOrUserTimeoutActive row' ∧
    ∃ t_arm, t_arm ≤ row'.now.val ∧ t_arm < row'.timers.idle.val
  idle_exact : row'.timers.idle.val = min row'.keep_alive_at.val row'.user_timeout_at.val ∧
    (row'.keep_alive_ms = seq.FAR → row'.keep_alive_owed = conn.KeepAlive.No) ∧
    (row'.idle = conn.Idle.Off →
      row'.keep_alive_at = seq.FAR ∧
      row'.user_timeout_at = seq.FAR ∧
      row'.keep_alive_owed = conn.KeepAlive.No) ∧
    (row'.idle = conn.Idle.On →
      row'.keep_alive_at.val = keepAliveDeadline row' ∧
      row'.user_timeout_at.val = userTimeoutDeadline row') ∧
    KaOwedDue row'
  wake_eq : row'.timers.wake.val =
    min row'.timers.retransmit.val
      (min row'.timers.ack.val
        (min row'.timers.time_wait.val
          (min row'.timers.persist.val row'.timers.idle.val)))
  -- `DueInv` at the slot.
  owed_ready : TcpProtoSpec.owedReplies d.agreed d.proto ≠ [] → RowReadyOrDeferred row'
  ack_armed : ∀ idx rx, d.proto[idx]? = some (.received rx) →
    TcpProtoSpec.needsAck d.agreed (d.proto.take idx) rx = true →
    (∀ k tx, idx < k → d.proto[k]? = some (.sent tx) →
      TcpProtoSpec.acksRx d.agreed (d.proto.take idx) rx tx = false) →
    row'.state ≠ .Closed ∧ row'.state ≠ .Listen ∧ row'.state ≠ .SynSent ∧
    ((row'.ack_owed = true ∧ row'.owes = true) ∨
     (row'.ack_owed = true ∧ (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∧
       (AckDeferredBelow (l ++ [endEv (slotRecordId at_ row) inc.pair x m])
          (slotRecordId at_ row) rx ∨
        rx.t + TcpProtoSpec.ackDelayMs ≤ s'.clock.val)) ∨
     (row'.timers.ack ≠ seq.FAR ∧ row'.timers.ack.val < rx.t + TcpProtoSpec.ackDelayMs))
  rto_armed : ∀ t0, TcpProtoSpec.earliestOutstanding d.agreed d.proto = some t0 →
    row'.send.una.val < row'.send.max.val ∧
    (RowReadyOrDeferred row' ∨ row'.timers.retransmit ≠ seq.FAR ∨
      seq.FAR.val ≤ s'.clock.val + max 1000 row'.rtt.rto.val)
  zwp_armed : ∀ b, TcpProtoSpec.peerAckWindow d.agreed d.proto = some (b, 0) →
    0 < row'.send_buffer.len.val →
    (row'.send.una = row'.send.next →
      RowReadyOrDeferred row' ∨ row'.timers.persist ≠ seq.FAR ∨
        (row'.send.una.val < row'.send.max.val ∧ row'.timers.retransmit ≠ seq.FAR) ∨
        seq.FAR.val ≤ s'.clock.val + max 1000 row'.rtt.rto.val) ∧
    (row'.send.una.val < row'.send.next.val →
      RowReadyOrDeferred row' ∨ row'.timers.retransmit ≠ seq.FAR ∨
        seq.FAR.val ≤ s'.clock.val + max 1000 row'.rtt.rto.val)
  fin_progress : row'.send.fin = conn.Fin.Queued →
    RowReadyOrDeferred row' ∨
    row'.send.una.val < row'.send.max.val ∨
    TcpLayerTopInv.QueuedOutputTimer row' s'.clock
  unsent_progress : HasFourTuple row'.state →
    0 < row'.send_buffer.len.val →
    row'.send.una = row'.send.max →
    RowReadyOrDeferred row' ∨
    TcpLayerTopInv.QueuedOutputTimer row' s'.clock

end TcpLayerTopHandshakeSynRecvEndNextDefs
