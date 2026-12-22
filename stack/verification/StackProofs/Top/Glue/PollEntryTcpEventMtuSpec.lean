import StackProofs.Top.Glue.PollEntryTcpEventMtuHost
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.EndpointTraceUntimedAndNoPendingSnocListenSyn
import TcpLayer.Lemmas.Handshake.Trace.CopyIntoFreePreservesLive
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Top.Join.ResolutionSettleMeets

/-! Per-row MTU-indexed TCP state invariants, evolving RFC form `dynamicMtuForm`,
relation `TcpEventMtuOpenRel`, and LISTEN-row MTU transfer lemmas:
1. `MtuRowsInv`, `MtuRecordsInv`, `MtuNotBeforeInv`, and `MtuDueInv` index each
   seated row by its latest incarnation's effective opening MTU `rowMtuOf`,
   reusing `RowMatchesInc`, `RowSlotWf`, and `LastRecords` verbatim.
2. `dynamicMtuForm` and `TcpEventMtuOpenRel` preserve all boundary projections
   across `Tcp.set_device_mtu` (`of_fixed`, `set_device_mtu`, `with_too_big`),
   exposing `DynamicTcpEventMtuInv` for `LayerSyncStep`.
3. `rowMatchesInc_listen_change_mtu`, `inc_ok_listen_change_mtu`, and
   `lastRecords_listen_change_mtu` transfer any `Listen` row opened before an
   MTU change to the live `device_mtu` at SYN accept time. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_tcp fictionet_stack
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin
open TcpLayerTopHandshakeListenSynTrace (ListenEntryOk)

set_option autoImplicit false

namespace StackGlue.Poll

/-! ## Section 1: Per-row MTU-indexed state invariants -/

section RowInvariants

variable {M Bf Rn Rw Ow : Type}

/-- Effective open MTU of record `nm`'s latest incarnation in `cs`. -/
def rowMtuOf (incMtu : Nat → Nat → U32) (cs : Nat → List (Inc Msg)) (nm : Nat) : U32 :=
  incMtu nm ((cs nm).length - 1)

@[simp] theorem rowMtuOf_const (m : U32) (cs : Nat → List (Inc Msg)) (nm : Nat) :
    rowMtuOf (fun _ _ => m) cs nm = m := rfl

/-- Slot `i` currently owns the live (last) incarnation `inc` of record
`slotRecordId i row`, matched under that incarnation's effective `openMtu`. -/
def MtuActiveRowInc (incMtu : Nat → Nat → U32) (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow)
    (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg))
    (i : Usize) (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  SlotSome mem s i row ∧
  row.state ≠ .Closed ∧
  (cs (slotRecordId i row)).getLast? = some inc ∧
  RowMatchesInc (rowMtuOf incMtu cs (slotRecordId i row)) (bufLaw laws) (runsLaw laws)
    l (slotRecordId i row) row inc

/-- Some active non-`Closed` slot in `s` owns incarnation `inc` of record `nm`
at that incarnation's effective `openMtu`. -/
def MtuActiveRowOwns (incMtu : Nat → Nat → U32) (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow)
    (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg))
    (nm : Nat) (inc : Inc Msg) : Prop :=
  ∃ i row, SlotSome mem s i row ∧ row.state ≠ .Closed ∧
    slotRecordId i row = nm ∧
    RowMatchesInc (rowMtuOf incMtu cs nm) (bufLaw laws) (runsLaw laws) l nm row inc

/-- Terminal endpoint obligations of an unowned incarnation (MTU-independent). -/
def MtuClosedIncOk (inc : Inc Msg) : Prop :=
  ended inc.proto = true ∧
  ∃ net, network inc.pair = some net ∧
    owedReplies inc.agreed inc.proto = [] ∧
    pendingAbort inc.agreed inc.proto = false ∧
    (((lastAck inc.agreed inc.proto && ourFinAcked inc.agreed inc.proto) ||
      timeWait inc.agreed inc.proto) = true → ended inc.proto = true) ∧
    NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log) inc.start.isReopened (inc.own.any Ev.isRebuilt) ∧
    ((entries inc.log).any Entry.closeCall = true →
      (ourFinSeq inc.proto).isSome = true ∨ ended inc.proto = true) ∧
    ((entries inc.log).any Entry.abortCall = true → ended inc.proto = true) ∧
    RetransmittedOnExpiry inc.agreed (entries inc.log) ∧
    ActiveOpenSentOk net inc.agreed (entries inc.log)

/-- Per-row MTU-indexed `RowsInv`: each slot `i` matches its latest incarnation
under `rowMtuOf incMtu cs (slotRecordId i row)`. -/
structure MtuRowsInv (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) (incMtu : Nat → Nat → U32)
    (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg))
    (l : List (CallsEv Msg)) : Prop where
  count_ok : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n ∧
    config.connections.val ≤ n.val
  rows : ∀ i row, SlotSome mem s i row → RowClauses laws config key row
  reopen_no_syn_data : ∀ nm ∈ names (toHostLog l), ∀ inc ∈ cs nm,
    ∀ y m, (inc.start = .reopened ∧
      inc.carried.getLast? = some (.entry (.received y m))) →
      y.d.queued = [] ∧ y.seg.header.flags.fin = false
  listen_start_clean : ∀ nm ∈ names (toHostLog l), ∀ inc ∈ cs nm,
    TcpProtoSpec.nextStart inc.toConn = .listen →
      TcpProtoSpec.proj (TcpProtoSpec.entries (TcpProtoSpec.startPrefix inc.agreed inc.log)) = []
  all_syns_ws : ∀ nm ∈ names (toHostLog l), ∀ inc ∈ cs nm,
    TcpProtoSpec.crossingSyns inc.proto = false →
    (∀ s1 ∈ TcpProtoSpec.ourSyns inc.proto, ∀ s2 ∈ TcpProtoSpec.ourSyns inc.proto,
      s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
    (∀ s1 ∈ TcpProtoSpec.peerSyns inc.proto, ∀ s2 ∈ TcpProtoSpec.peerSyns inc.proto,
      s1.wsValues.isEmpty = s2.wsValues.isEmpty)
  slot_wf : ∀ i row, SlotSome mem s i row →
    RowSlotWf (rowMtuOf incMtu cs (slotRecordId i row)) laws config
      (cs (slotRecordId i row)).getLast? l (slotRecordId i row) row
  closed_inc_ended : ∀ nm ∈ names (toHostLog l), ∀ inc ∈ cs nm,
    ¬ MtuActiveRowOwns incMtu mem laws s cs l nm inc → MtuClosedIncOk inc
  unique_tcb : ∀ i j r1 r2, i ≠ j →
    SlotSome mem s i r1 → SlotSome mem s j r2 →
    HasFourTuple r1.state → HasFourTuple r2.state → r1.ends ≠ r2.ends
  reopen_saved_sync : ∀ i row inc, MtuActiveRowInc incMtu mem laws s cs l i row inc →
    row.reopen.from_tw = true →
    row.state = .SynReceived ∧ row.opened = conn.Opened.Passive ∧ ReopenSeatIss row
  gen_mono : ∀ i g, tcpNameId { row := i, generation := g } ∈ names (toHostLog l) →
    0 < g.val ∧ g.val ≤ s.generation.val
  handOffs_complete : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog l)
  handoff_recipient : ∀ i row inc, MtuActiveRowInc incMtu mem laws s cs l i row inc →
    row.reopen.from_tw = true →
    hostHandedOff (toHostLog l) cs (slotRecordId i row) inc = true
  handoff_isn_floor : ∀ k twNm x t at_ row inc y,
    MtuActiveRowInc incMtu mem laws s cs l at_ row inc →
    (toHostLog l)[k]? = some (.conn twNm x) →
    x.ev = .entry (.wire (.closed t .handOff)) →
    k + 1 < (toHostLog l).length →
    (toHostLog l)[k + 1]? = some (.conn (slotRecordId at_ row) y) →
    incAt (cs (slotRecordId at_ row))
      (subLog (slotRecordId at_ row) ((toHostLog l).take (k + 1))).length = some inc →
    (sndState inc.agreed inc.proto).iss = none →
    ∃ twC twEvs,
      current (cs twNm) (subLog twNm ((toHostLog l).take k)).length = some (twC, twEvs) ∧
      row.reopen.from_tw = true ∧
      UInt32.ofNat ((row.reopen.prev_max.val - 1) % 4294967296) =
        (sndState twC.agreed (proj (entries twEvs))).nxt - 1

/-- Per-row MTU-indexed `RecordsInv`. -/
def MtuRecordsInv (incMtu : Nat → Nat → U32) {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) : Prop :=
  ∀ i row, SlotSome mem s i row →
    LastRecords (rowMtuOf incMtu cs (slotRecordId i row)) (runsLaw laws) row (cs (slotRecordId i row))

/-- Per-row MTU-indexed `NotBeforeInv`. -/
structure MtuNotBeforeInv (incMtu : Nat → Nat → U32) (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow)
    (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) : Prop where
  rto_floor : ∀ i row inc, MtuActiveRowInc incMtu mem laws s cs l i row inc →
    row.timers.retransmit ≠ seq.FAR →
    ∃ t_arm, t_arm ≤ row.now.val ∧
      min (t_arm + max 1000 row.rtt.rto.val) seq.FAR.val ≤ row.timers.retransmit.val
  persist_floor : ∀ i row inc, MtuActiveRowInc incMtu mem laws s cs l i row inc →
    row.timers.persist ≠ seq.FAR →
    ∃ t_arm, t_arm ≤ row.now.val ∧
      min (t_arm + 1) seq.FAR.val ≤ row.timers.persist.val
  persist_at_una : ∀ i row inc, MtuActiveRowInc incMtu mem laws s cs l i row inc →
    PersistWake s.clock row
  time_wait_exact : ∀ i row inc, MtuActiveRowInc incMtu mem laws s cs l i row inc →
    row.state = .TimeWait →
    row.timers.time_wait.val =
      min (TcpProtoSpec.twAnchor inc.agreed inc.proto + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
    row.tw_at_far =
      decide (TcpProtoSpec.twAnchor inc.agreed inc.proto + 2 * TcpProtoSpec.mslMs = seq.FAR.val)
  time_wait_only : ∀ i row, SlotSome mem s i row →
    ClosingTimerInactive row →
    row.timers.time_wait = seq.FAR ∧ row.tw_at_far = false
  user_timeout_valid : ∀ i row, SlotSome mem s i row →
    row.user_timeout_at ≠ seq.FAR →
    row.user_timeout_ms ≠ seq.FAR ∧
    HasFourTuple row.state ∧
    (row.send.una.val < row.send.max.val ∨
     (row.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.probes_unanswered.val))
  idle_positive_and_eligible : ∀ i row, SlotSome mem s i row →
    row.timers.idle ≠ seq.FAR →
    IdleEligibleOrUserTimeoutActive row ∧
    ∃ t_arm, t_arm ≤ row.now.val ∧ t_arm < row.timers.idle.val
  idle_deadlines_exact : ∀ i row, SlotSome mem s i row →
    row.timers.idle.val = min row.keep_alive_at.val row.user_timeout_at.val ∧
    (row.keep_alive_ms = seq.FAR → row.keep_alive_owed = conn.KeepAlive.No) ∧
    (row.idle = conn.Idle.Off →
      row.keep_alive_at = seq.FAR ∧
      row.user_timeout_at = seq.FAR ∧
      row.keep_alive_owed = conn.KeepAlive.No) ∧
    (row.idle = conn.Idle.On →
      row.keep_alive_at.val = keepAliveDeadline row ∧
      row.user_timeout_at.val = userTimeoutDeadline row) ∧
    KaOwedDue row
  rtt_min_floor : ∀ i row, SlotSome mem s i row →
    1000 ≤ row.rtt_config.minimum.val ∧
    row.rtt_config =
      { granularity := 1#u64, initial_rto := 1000#u64,
        minimum := 1000#u64, maximum := some 60000#u64 }
  timers_wake_eq : ∀ i row, SlotSome mem s i row →
    row.timers.wake.val =
      min row.timers.retransmit.val
        (min row.timers.ack.val
          (min row.timers.time_wait.val
            (min row.timers.persist.val row.timers.idle.val)))

/-- Per-row MTU-indexed `DueInv` (matching `DueInv` field for field). -/
structure MtuDueInv (incMtu : Nat → Nat → U32) (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow)
    (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) : Prop where
  owed_conn_replies : ∀ i row inc, MtuActiveRowInc incMtu mem laws s cs l i row inc →
    TcpProtoSpec.owedReplies inc.agreed inc.proto ≠ [] →
    RowReadyOrDeferred row ∨ SynAckHeld row inc s.clock
  active_open_syn_due : ∀ i row inc, MtuActiveRowInc incMtu mem laws s cs l i row inc →
    row.state = .SynSent → row.send.next = row.send.iss →
    RowReadyOrDeferred row ∨
    (row.send.una.val < row.send.max.val ∧
      (row.timers.retransmit ≠ seq.FAR ∨ seq.FAR.val ≤ s.clock.val + max 1000 row.rtt.rto.val))
  ack_deadline_armed : ∀ i row inc idx rx, MtuActiveRowInc incMtu mem laws s cs l i row inc →
    inc.proto[idx]? = some (.received rx) →
    TcpProtoSpec.needsAck inc.agreed (inc.proto.take idx) rx = true →
    (∀ k tx, idx < k → inc.proto[k]? = some (.sent tx) →
      TcpProtoSpec.acksRx inc.agreed (inc.proto.take idx) rx tx = false) →
    row.state ≠ .Closed ∧ row.state ≠ .Listen ∧ row.state ≠ .SynSent ∧
    ((row.ack_owed = true ∧ row.owes = true) ∨
     (row.ack_owed = true ∧ (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∧
       (AckDeferredBelow l (slotRecordId i row) rx ∨ rx.t + TcpProtoSpec.ackDelayMs ≤ s.clock.val)) ∨
     (row.timers.ack ≠ seq.FAR ∧ row.timers.ack.val < rx.t + TcpProtoSpec.ackDelayMs))
  unacked_rto_armed : ∀ i row inc t0, MtuActiveRowInc incMtu mem laws s cs l i row inc →
    TcpProtoSpec.earliestOutstanding inc.agreed inc.proto = some t0 →
    row.send.una.val < row.send.max.val ∧
    (RowReadyOrDeferred row ∨ row.timers.retransmit ≠ seq.FAR ∨
      RtoProgressClock row s.clock)
  unacked_retransmit_armed : ∀ i row inc, MtuActiveRowInc incMtu mem laws s cs l i row inc →
    row.send.una.val < row.send.max.val →
    row.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock row s.clock ∨
      row.state = .Listen
  zwp_armed : ∀ i row inc b, MtuActiveRowInc incMtu mem laws s cs l i row inc →
    TcpProtoSpec.peerAckWindow inc.agreed inc.proto = some (b, 0) →
    0 < row.send_buffer.len.val →
    (row.send.una = row.send.next →
      RowReadyOrDeferred row ∨ row.timers.persist ≠ seq.FAR ∨
        (row.send.una.val < row.send.max.val ∧ row.timers.retransmit ≠ seq.FAR) ∨
        RtoProgressClock row s.clock) ∧
    (row.send.una.val < row.send.next.val →
      RowReadyOrDeferred row ∨ row.timers.retransmit ≠ seq.FAR ∨
        RtoProgressClock row s.clock)
  fin_queued_progress : ∀ i row inc, MtuActiveRowInc incMtu mem laws s cs l i row inc →
    row.send.fin = conn.Fin.Queued →
    RowReadyOrDeferred row ∨
    row.send.una.val < row.send.max.val ∨
    QueuedOutputTimer row s.clock
  fin_queued_ready : ∀ i row inc, MtuActiveRowInc incMtu mem laws s cs l i row inc →
    row.send.fin = conn.Fin.Queued →
    row.send.una = row.send.max →
    row.send_buffer.len = 0#usize →
    row.ecn.timer_hold = false →
    RowReadyOrDeferred row ∨ row.send.window = 0#u64
  unsent_progress : ∀ i row inc, MtuActiveRowInc incMtu mem laws s cs l i row inc →
    HasFourTuple row.state →
    row.state ≠ .SynSent →
    0 < row.send_buffer.len.val →
    row.send.una = row.send.max →
    RowReadyOrDeferred row ∨
    QueuedOutputTimer row s.clock
  pending_reset_tracked : ∀ i row, SlotSome mem s i row →
    row.reset ≠ conn.Reset.None → row.owes = true
  pending_report_pullable : ∀ i row inc, MtuActiveRowInc incMtu mem laws s cs l i row inc →
    ¬ TcpProtoSpec.NoPendingEndpointObligations tcpEndpointConfig inc.agreed
        (entries inc.log) inc.start.isReopened (inc.own.any Ev.isRebuilt) →
    row.reports.pending = true ∧ s.reports_owed = true

end RowInvariants

/-! ## Section 2: Evolving RFC form and `TcpEventMtuOpenRel` -/

section EvolvingRel

variable {M Bf Rn Rw Ow : Type}
  {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}

/-- Evolving RFC specification over `TcpDynamicMtuEv` starting from `initMtu`:
shares the exact boundary projections of `openResolutionFormWithSettle` (with
`.setDeviceMtu _` silent on wire/host boundaries), while checking `MtuHostReads`
under per-incarnation opening MTUs and per-event dispatch MTUs. -/
noncomputable def dynamicMtuForm (config : memory.Config) (key : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey) (initMtu : U32) :
    Rfc TcpDynamicMtuEv (CallsBelow Msg) TcpSettleUp TcpSettleAbove HostForm.Down :=
  let base := openResolutionFormWithSettle config 0#u32 key cookieKey
  { Allowed := fun dynLog =>
      ValidDeviceMtu initMtu ∧
      (∀ mtu, .setDeviceMtu mtu ∈ dynLog → ValidDeviceMtu mtu) ∧
      (∃ cs incMtu, MtuHostReads config.receive_bytes key cookieKey incMtu
        (eventMtuAt initMtu dynLog) (toHostLog (project (projectDynamicMtu dynLog))) cs) ∧
      (∃ st, owedState (project (projectDynamicMtu dynLog)) = some st) ∧
      (∃ prs, pendingReports (project (projectDynamicMtu dynLog)) = some prs) ∧
      NonDecreasing (project (projectDynamicMtu dynLog)) ∧
      SettleFlushTimeOk (projectDynamicMtu dynLog) ∧
      (∃ waits, ResolutionTrace (resolutions (project (projectDynamicMtu dynLog))) waits)
    Finished := fun _ => False
    below := fun | .settle e => base.below e | .setDeviceMtu _ => []
    above := fun | .settle e => base.above e | .setDeviceMtu _ => []
    up := fun | .settle e => base.up e | .setDeviceMtu _ => []
    down := fun | .settle e => base.down e | .setDeviceMtu _ => []
    time := fun | .settle e => base.time e | .setDeviceMtu _ => none }

/-- `dynamicMtuForm` boundary projections ignore `.setDeviceMtu` and agree with
`openResolutionFormWithSettle` at any MTU `m`. -/
theorem dynamicMtuForm_projections_eq (config : memory.Config) (key : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey) (initMtu m : U32) (dynLog : List TcpDynamicMtuEv) :
    dynLog.flatMap (dynamicMtuForm config key cookieKey initMtu).below =
      (projectDynamicMtu dynLog).flatMap (openResolutionFormWithSettle config m key cookieKey).below ∧
    dynLog.flatMap (dynamicMtuForm config key cookieKey initMtu).above =
      (projectDynamicMtu dynLog).flatMap (openResolutionFormWithSettle config m key cookieKey).above ∧
    dynLog.flatMap (dynamicMtuForm config key cookieKey initMtu).up =
      (projectDynamicMtu dynLog).flatMap (openResolutionFormWithSettle config m key cookieKey).up ∧
    dynLog.flatMap (dynamicMtuForm config key cookieKey initMtu).down =
      (projectDynamicMtu dynLog).flatMap (openResolutionFormWithSettle config m key cookieKey).down := by
  induction dynLog with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons e rest ih =>
    cases e with
    | setDeviceMtu _ =>
      simpa [dynamicMtuForm, projectDynamicMtu, TcpDynamicMtuEv.toSettle] using ih
    | settle ev =>
      obtain ⟨h1, h2, h3, h4⟩ := ih
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [dynamicMtuForm, projectDynamicMtu, TcpDynamicMtuEv.toSettle,
          openResolutionFormWithSettle, formWithSettle, openResolutionForm, formWithResolution, HostCalls.form]
          using congrArg ((openResolutionFormWithSettle config m key cookieKey).below ev ++ ·) h1
      · simpa [dynamicMtuForm, projectDynamicMtu, TcpDynamicMtuEv.toSettle,
          openResolutionFormWithSettle, formWithSettle, openResolutionForm, formWithResolution, HostCalls.form]
          using congrArg ((openResolutionFormWithSettle config m key cookieKey).above ev ++ ·) h2
      · simpa [dynamicMtuForm, projectDynamicMtu, TcpDynamicMtuEv.toSettle,
          openResolutionFormWithSettle, formWithSettle, openResolutionForm, formWithResolution, HostCalls.form]
          using congrArg ((openResolutionFormWithSettle config m key cookieKey).up ev ++ ·) h3
      · simpa [dynamicMtuForm, projectDynamicMtu, TcpDynamicMtuEv.toSettle,
          openResolutionFormWithSettle, formWithSettle, openResolutionForm, formWithResolution, HostCalls.form]
          using congrArg ((openResolutionFormWithSettle config m key cookieKey).down ev ++ ·) h4

/-- Evolving per-incarnation / per-event MTU TCP relation: supports both
arbitrary valid `Tcp.set_device_mtu` writes and subsequent ordinary TCP RFC
history events (preserving every surviving row's effective `openMtu` and
historical `MtuHostReads`). -/
structure TcpEventMtuOpenRel (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey)
    (initMtu : U32) (s : Tcp M Bf Rn Rw Ow)
    (dynLog : List TcpDynamicMtuEv) (h : List LayerEvSettle) : Prop where
  kept : Kept (dynamicMtuForm config key cookieKey initMtu) tcpReadingWithSettle dynLog h
  clock_inv : DynamicClockInv mem laws config.receive_bytes key cookieKey
    (effectiveMtu initMtu dynLog) s (project (projectDynamicMtu dynLog))
  host_queue : HostQueueInv mem laws s (project (projectDynamicMtu dynLog))
  witness : ∃ cs incMtu,
    MtuHostReads config.receive_bytes key cookieKey incMtu (eventMtuAt initMtu dynLog)
      (toHostLog (project (projectDynamicMtu dynLog))) cs ∧
    MtuRowsInv mem laws config key incMtu s cs (project (projectDynamicMtu dynLog)) ∧
    MtuRecordsInv incMtu laws s cs ∧
    MtuNotBeforeInv incMtu mem laws s cs (project (projectDynamicMtu dynLog)) ∧
    MtuDueInv incMtu mem laws s cs (project (projectDynamicMtu dynLog))
  no_wire_close : NoWireClose (toHostLog (project (projectDynamicMtu dynLog)))
  no_rtt_cleared : NoRttClearLog (toHostLog (project (projectDynamicMtu dynLog)))
  open_first : OpenFirstLog (toHostLog (project (projectDynamicMtu dynLog)))
  resolution : ∃ hBase waits,
    ResolutionTrace (resolutions (project (projectDynamicMtu dynLog))) waits ∧
    ResolutionHistoryAgrees (resolutions (project (projectDynamicMtu dynLog))) hBase ∧
    WaitersAccounted (mem := mem) s waits

/-- Embed any fixed-MTU `OpenResolutionRelWithSettle` into `TcpEventMtuOpenRel`
with constant `incMtu := fun _ _ => initMtu`. -/
theorem TcpEventMtuOpenRel.of_fixed {initMtu : U32} {s : Tcp M Bf Rn Rw Ow}
    {log : List TcpSettleEv} {h : List LayerEvSettle}
    (rel : OpenResolutionRelWithSettle mem laws config key cookieKey initMtu s log h) :
    TcpEventMtuOpenRel mem laws config key cookieKey initMtu s
      (log.map TcpDynamicMtuEv.settle) h := by
  obtain ⟨hk, hBase, topInv, _, waits, trace, agrees, accounted⟩ := rel
  obtain ⟨cs, hreads, ⟨hrows, hrecs⟩, hnb, hdue⟩ := topInv.witness
  have hMtuReads : MtuHostReads config.receive_bytes key cookieKey
      (fun _ _ => initMtu) (eventMtuAt initMtu (log.map TcpDynamicMtuEv.settle))
      (toHostLog (project log)) cs := by
    have hev : eventMtuAt initMtu (log.map TcpDynamicMtuEv.settle) = fun _ => initMtu :=
      funext (eventMtuAt_map_settle initMtu log)
    rw [hev]
    exact (mtuHostReads_const_iff config.receive_bytes key cookieKey initMtu _ cs).mpr hreads
  have hProj := dynamicMtuForm_projections_eq config key cookieKey initMtu initMtu
    (log.map TcpDynamicMtuEv.settle)
  rw [projectDynamicMtu_map_settle] at hProj
  have hAllowed : (dynamicMtuForm config key cookieKey initMtu).Allowed
      (log.map TcpDynamicMtuEv.settle) := by
    refine ⟨topInv.clock_inv.device_mtu_range, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro mtu hmem; obtain ⟨_, _, hcon⟩ := List.mem_map.mp hmem; cases hcon
    · rw [projectDynamicMtu_map_settle]; exact ⟨cs, fun _ _ => initMtu, hMtuReads⟩
    · rw [projectDynamicMtu_map_settle]; exact hk.allowed.1.1.2.1
    · rw [projectDynamicMtu_map_settle]; exact hk.allowed.1.1.2.2.1
    · rw [projectDynamicMtu_map_settle]; exact topInv.clock_inv.non_decreasing
    · rw [projectDynamicMtu_map_settle]; exact hk.allowed.2
    · rw [projectDynamicMtu_map_settle]; exact ⟨waits, trace⟩
  refine
    { kept := ⟨hAllowed, hProj.1.trans hk.below, hProj.2.1.trans hk.above,
        by change List.Forall₂ _ _ ((log.map TcpDynamicMtuEv.settle).flatMap _); rw [hProj.2.2.1]; exact hk.up,
        by change List.Forall₂ _ _ ((log.map TcpDynamicMtuEv.settle).flatMap _); rw [hProj.2.2.2]; exact hk.down⟩
      clock_inv := by
        rw [effectiveMtu_map_settle, projectDynamicMtu_map_settle]
        exact DynamicClockInv.of_clockInv topInv.clock_inv
      host_queue := by rw [projectDynamicMtu_map_settle]; exact topInv.host_queue
      witness := by
        rw [projectDynamicMtu_map_settle]
        exact ⟨cs, fun _ _ => initMtu, hMtuReads,
          ⟨hrows.count_ok, hrows.rows, hrows.reopen_no_syn_data, hrows.listen_start_clean,
            hrows.all_syns_ws, hrows.slot_wf,
            fun nm hnm inc hinc hno =>
              let hc := hrows.closed_inc_ended nm hnm inc hinc hno
              ⟨hc.1, hc.2.1⟩,
            hrows.unique_tcb, hrows.reopen_saved_sync, hrows.gen_mono,
            hrows.handOffs_complete, hrows.handoff_recipient, hrows.handoff_isn_floor⟩,
          hrecs.records,
          ⟨hnb.rto_floor, hnb.persist_floor, hnb.persist_at_una, hnb.time_wait_exact,
            hnb.time_wait_only, hnb.user_timeout_valid, hnb.idle_positive_and_eligible,
            hnb.idle_deadlines_exact, hnb.rtt_min_floor, hnb.timers_wake_eq⟩,
          ⟨hdue.owed_conn_replies, hdue.active_open_syn_due, hdue.ack_deadline_armed,
            hdue.unacked_rto_armed, hdue.unacked_retransmit_armed, hdue.zwp_armed,
            hdue.fin_queued_progress, hdue.fin_queued_ready, hdue.unsent_progress,
            hdue.pending_reset_tracked, hdue.pending_report_pullable⟩⟩
      no_wire_close := by rw [projectDynamicMtu_map_settle]; exact topInv.no_wire_close
      no_rtt_cleared := by rw [projectDynamicMtu_map_settle]; exact topInv.no_rtt_cleared
      open_first := by rw [projectDynamicMtu_map_settle]; exact topInv.open_first
      resolution := by
        rw [projectDynamicMtu_map_settle]
        exact ⟨hBase, waits, trace, agrees, accounted⟩ }

/-- Repack `MtuRowsInv`, `MtuNotBeforeInv`, and `MtuDueInv` across a `Tcp`
state that preserves `rows`, `generation`, `clock`, and `reports_owed`. -/
theorem mtuWitness_of_same_fields {incMtu : Nat → Nat → U32}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hrows : MtuRowsInv mem laws config key incMtu s cs l)
    (hrecs : MtuRecordsInv incMtu laws s cs)
    (hnb : MtuNotBeforeInv incMtu mem laws s cs l)
    (hdue : MtuDueInv incMtu mem laws s cs l)
    (hR : s'.rows = s.rows) (hG : s'.generation = s.generation)
    (hC : s'.clock = s.clock) (hRep : s'.reports_owed = s.reports_owed) :
    MtuRowsInv mem laws config key incMtu s' cs l ∧
    MtuRecordsInv incMtu laws s' cs ∧
    MtuNotBeforeInv incMtu mem laws s' cs l ∧
    MtuDueInv incMtu mem laws s' cs l := by
  have hslot : ∀ i row, SlotSome mem s' i row ↔ SlotSome mem s i row := fun i row => by
    unfold SlotSome; rw [hR]
  have hact : ∀ i row inc, MtuActiveRowInc incMtu mem laws s' cs l i row inc ↔
      MtuActiveRowInc incMtu mem laws s cs l i row inc := fun i row inc => by
    unfold MtuActiveRowInc; rw [hslot]
  have howns : ∀ nm inc, MtuActiveRowOwns incMtu mem laws s' cs l nm inc ↔
      MtuActiveRowOwns incMtu mem laws s cs l nm inc := fun nm inc => by
    unfold MtuActiveRowOwns; simp only [hslot]
  refine ⟨⟨by rw [hR]; exact hrows.count_ok,
      fun i row hs => hrows.rows i row ((hslot i row).mp hs),
      hrows.reopen_no_syn_data, hrows.listen_start_clean, hrows.all_syns_ws,
      fun i row hs => hrows.slot_wf i row ((hslot i row).mp hs),
      fun nm hnm inc hinc hno => hrows.closed_inc_ended nm hnm inc hinc (fun h => hno ((howns nm inc).mpr h)),
      fun i j r1 r2 hne h1 h2 => hrows.unique_tcb i j r1 r2 hne ((hslot i r1).mp h1) ((hslot j r2).mp h2),
      fun i row inc ha => hrows.reopen_saved_sync i row inc ((hact i row inc).mp ha),
      fun i g hg => by rw [hG]; exact hrows.gen_mono i g hg,
      hrows.handOffs_complete,
      fun i row inc ha => hrows.handoff_recipient i row inc ((hact i row inc).mp ha),
      fun k twNm x t at_ row inc y ha => hrows.handoff_isn_floor k twNm x t at_ row inc y ((hact at_ row inc).mp ha)⟩,
    fun i row hs => hrecs i row ((hslot i row).mp hs),
    ⟨fun i row inc ha => hnb.rto_floor i row inc ((hact i row inc).mp ha),
      fun i row inc ha => hnb.persist_floor i row inc ((hact i row inc).mp ha),
      fun i row inc ha => by rw [hC]; exact hnb.persist_at_una i row inc ((hact i row inc).mp ha),
      fun i row inc ha => hnb.time_wait_exact i row inc ((hact i row inc).mp ha),
      fun i row hs => hnb.time_wait_only i row ((hslot i row).mp hs),
      fun i row hs => hnb.user_timeout_valid i row ((hslot i row).mp hs),
      fun i row hs => hnb.idle_positive_and_eligible i row ((hslot i row).mp hs),
      fun i row hs => hnb.idle_deadlines_exact i row ((hslot i row).mp hs),
      fun i row hs => hnb.rtt_min_floor i row ((hslot i row).mp hs),
      fun i row hs => hnb.timers_wake_eq i row ((hslot i row).mp hs)⟩,
    ⟨fun i row inc ha => by rw [hC]; exact hdue.owed_conn_replies i row inc ((hact i row inc).mp ha),
      fun i row inc ha => by rw [hC]; exact hdue.active_open_syn_due i row inc ((hact i row inc).mp ha),
      fun i row inc idx rx ha => by rw [hC]; exact hdue.ack_deadline_armed i row inc idx rx ((hact i row inc).mp ha),
      fun i row inc t0 ha => by rw [hC]; exact hdue.unacked_rto_armed i row inc t0 ((hact i row inc).mp ha),
      fun i row inc ha => by rw [hC]; exact hdue.unacked_retransmit_armed i row inc ((hact i row inc).mp ha),
      fun i row inc b ha => by rw [hC]; exact hdue.zwp_armed i row inc b ((hact i row inc).mp ha),
      fun i row inc ha => by rw [hC]; exact hdue.fin_queued_progress i row inc ((hact i row inc).mp ha),
      fun i row inc ha => hdue.fin_queued_ready i row inc ((hact i row inc).mp ha),
      fun i row inc ha => by rw [hC]; exact hdue.unsent_progress i row inc ((hact i row inc).mp ha),
      fun i row hs => hdue.pending_reset_tracked i row ((hslot i row).mp hs),
      fun i row inc ha => by rw [hRep]; exact hdue.pending_report_pullable i row inc ((hact i row inc).mp ha)⟩⟩

/-- Unconditional transition across `Tcp.set_device_mtu mem s newMtu = ok s'`
for any `ValidDeviceMtu newMtu` (including `oldMtu ≠ newMtu`): updates live
`effectiveMtu` to `newMtu`, leaves boundary history `h` unchanged, and preserves
every existing row's effective `openMtu`, negotiated MSS, `RowMatchesInc`,
`LastRecords`, and historical `MtuHostReads` verbatim. -/
theorem TcpEventMtuOpenRel.set_device_mtu {initMtu newMtu : U32}
    {s s' : Tcp M Bf Rn Rw Ow} {dynLog : List TcpDynamicMtuEv} {h : List LayerEvSettle}
    (rel : TcpEventMtuOpenRel mem laws config key cookieKey initMtu s dynLog h)
    (hValid : ValidDeviceMtu newMtu) (run : Tcp.set_device_mtu mem s newMtu = ok s') :
    TcpEventMtuOpenRel mem laws config key cookieKey initMtu s'
      (dynLog ++ [.setDeviceMtu newMtu]) h := by
  have hEq : s' = { s with device_mtu := newMtu } := tcp_set_device_mtu_eq.mp run
  obtain ⟨cs, incMtu, hreads, hrows, hrecs, hnb, hdue⟩ := rel.witness
  have hProjLog : projectDynamicMtu (dynLog ++ [.setDeviceMtu newMtu]) = projectDynamicMtu dynLog := by simp
  have hReads' : MtuHostReads config.receive_bytes key cookieKey incMtu
      (eventMtuAt initMtu (dynLog ++ [.setDeviceMtu newMtu]))
      (toHostLog (project (projectDynamicMtu dynLog))) cs := by
    refine ⟨hreads.1, ?_, hreads.2.2⟩
    intro i e hi
    have hlt : i < (toHostLog (project (projectDynamicMtu dynLog))).length :=
      (List.getElem?_eq_some_iff.mp hi).1
    rw [eventMtuAt_append_setDeviceMtu initMtu newMtu dynLog hlt]
    exact hreads.2.1 i e hi
  have hAllowed' : (dynamicMtuForm config key cookieKey initMtu).Allowed
      (dynLog ++ [.setDeviceMtu newMtu]) := by
    refine ⟨rel.kept.allowed.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro mtu hmem
      rcases List.mem_append.mp hmem with h1 | h2
      · exact rel.kept.allowed.2.1 mtu h1
      · cases List.mem_singleton.mp h2; exact hValid
    · rw [hProjLog]; exact ⟨cs, incMtu, hReads'⟩
    · rw [hProjLog]; exact rel.kept.allowed.2.2.2.1
    · rw [hProjLog]; exact rel.kept.allowed.2.2.2.2.1
    · rw [hProjLog]; exact rel.kept.allowed.2.2.2.2.2.1
    · rw [hProjLog]; exact rel.kept.allowed.2.2.2.2.2.2.1
    · rw [hProjLog]; exact rel.kept.allowed.2.2.2.2.2.2.2
  have hUpEq : (dynLog ++ [TcpDynamicMtuEv.setDeviceMtu newMtu]).flatMap
      (dynamicMtuForm config key cookieKey initMtu).up =
      dynLog.flatMap (dynamicMtuForm config key cookieKey initMtu).up := by
    simp [List.flatMap_append, dynamicMtuForm]
  have hDownEq : (dynLog ++ [TcpDynamicMtuEv.setDeviceMtu newMtu]).flatMap
      (dynamicMtuForm config key cookieKey initMtu).down =
      dynLog.flatMap (dynamicMtuForm config key cookieKey initMtu).down := by
    simp [List.flatMap_append, dynamicMtuForm]
  have hKept' : Kept (dynamicMtuForm config key cookieKey initMtu) tcpReadingWithSettle
      (dynLog ++ [.setDeviceMtu newMtu]) h :=
    ⟨hAllowed',
     by simpa [List.flatMap_append, dynamicMtuForm] using rel.kept.below,
     by simpa [List.flatMap_append, dynamicMtuForm] using rel.kept.above,
     by change List.Forall₂ _ _ ((dynLog ++ _).flatMap _); rw [hUpEq]; exact rel.kept.up,
     by change List.Forall₂ _ _ ((dynLog ++ _).flatMap _); rw [hDownEq]; exact rel.kept.down⟩
  refine
    { kept := hKept'
      clock_inv := by
        rw [effectiveMtu_append, effectiveMtu_setDeviceMtu, hProjLog]
        exact rel.clock_inv.set_device_mtu hValid run
      host_queue := by
        rw [hProjLog]; exact tcp_set_device_mtu_keeps_hostQueueInv run rel.host_queue
      witness := by
        rw [hProjLog]; subst hEq
        obtain ⟨hr', hrc', hnb', hd'⟩ :=
          mtuWitness_of_same_fields (s' := { s with device_mtu := newMtu }) hrows hrecs hnb hdue rfl rfl rfl rfl
        exact ⟨cs, incMtu, hReads', hr', hrc', hnb', hd'⟩
      no_wire_close := by rw [hProjLog]; exact rel.no_wire_close
      no_rtt_cleared := by rw [hProjLog]; exact rel.no_rtt_cleared
      open_first := by rw [hProjLog]; exact rel.open_first
      resolution := by
        rw [hProjLog]
        obtain ⟨hBase, waits, trace, agrees, accounted⟩ := rel.resolution
        exact ⟨hBase, waits, trace, agrees, tcp_set_device_mtu_keeps_waitersAccounted run accounted⟩ }

/-- Updating `too_big` preserves `TcpEventMtuOpenRel`. -/
theorem TcpEventMtuOpenRel.with_too_big {initMtu : U32}
    {s : Tcp M Bf Rn Rw Ow} {dynLog : List TcpDynamicMtuEv} {h : List LayerEvSettle}
    (rel : TcpEventMtuOpenRel mem laws config key cookieKey initMtu s dynLog h)
    (next : Option fictionet_interface_datagrams.TooBig) :
    TcpEventMtuOpenRel mem laws config key cookieKey initMtu { s with too_big := next } dynLog h := by
  obtain ⟨hk, hc, hq, ⟨cs, incMtu, hreads, hrows, hrecs, hnb, hdue⟩, nwc, nrc, of,
    ⟨hBase, waits, tr, ag, acc⟩⟩ := rel
  exact
    { kept := hk
      clock_inv := ⟨hc.key_eq, hc.non_decreasing, hc.clock_eq, hc.host_time_le, hc.owed_cap_pos,
        hc.owed_cap_ok, hc.owed_len_le, hc.owed_start_lt, hc.turn_bound, hc.deferred_clock,
        hc.row_now_le, hc.row_ecn_hold_clock, hc.row_fresh_isn, hc.clock_lt_far,
        hc.cookie_key_sync, hc.cookie_ack_mtu_zero, hc.device_mtu_eq, hc.device_mtu_range⟩
      host_queue := ⟨hq.owed_match, hq.deferred_rows_sync, hq.deferred_row_logged,
        hq.deferred_tw_live, hq.deferred_owed_imp, hq.deferred_mask_bits, hq.deferred_at_far,
        hq.reports_owed_sound, hq.advice_owed_sound, hq.pending_reports_match⟩
      witness := by
        obtain ⟨hr', hrc', hnb', hd'⟩ :=
          mtuWitness_of_same_fields (s' := { s with too_big := next }) hrows hrecs hnb hdue rfl rfl rfl rfl
        exact ⟨cs, incMtu, hreads, hr', hrc', hnb', hd'⟩
      no_wire_close := nwc
      no_rtt_cleared := nrc
      open_first := of
      resolution := ⟨hBase, waits, tr, ag, acc⟩ }

/-- Existential evolving dynamic-MTU TCP layer invariant over `(s, h)` for
`LayerSyncStep` (capable of advancing both `Tcp.set_device_mtu` and subsequent
ordinary TCP RFC history events). -/
def DynamicTcpEventMtuInv (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey)
    (s : Tcp M Bf Rn Rw Ow) (h : List LayerEvSettle) : Prop :=
  ∃ initMtu dynLog,
    TcpEventMtuOpenRel mem laws config key cookieKey initMtu s dynLog h

end EvolvingRel

/-! ## Section 3: LISTEN-row MTU transfer lemmas (listener opened before MTU write) -/

section ListenTransfer

variable {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- A `Listen` row has no four-tuple and no `pathMtuReduced` wire events, so
`RowMatchesInc` transfers verbatim from `oldMtu` to any `newMtu`. -/
theorem rowMatchesInc_listen_change_mtu {oldMtu newMtu : U32}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hlis : row.state = .Listen)
    (hrm : RowMatchesInc oldMtu lwB lwE l nm row inc) :
    RowMatchesInc newMtu lwB lwE l nm row inc := by
  have hNoFour : ¬ HasFourTuple row.state := by rw [hlis]; exact id
  have hNoWire : ∀ (i : Nat) (t n : Nat), (entries inc.log)[i]? ≠ some (Entry.wire (.pathMtuReduced t n)) := by
    intro i t n hi
    exact False.elim ((hrm.listen_sync hlis).2.2.2.2.1 _ (List.mem_of_getElem? hi))
  exact
    { hrm with
      agreed_sync := fun hft => False.elim (hNoFour hft)
      cong_sync := fun hft => False.elim (hNoFour hft)
      receive_mss_ok := fun hft => False.elim (hNoFour hft)
      device_mss_sync := fun hft => False.elim (hNoFour hft)
      v6_device := fun hft => False.elim (hNoFour hft)
      stream_closed :=
        ⟨hrm.stream_closed.ack, fun i t n hi => False.elim (hNoWire i t n hi),
         hrm.stream_closed.ecn, hrm.stream_closed.cwndCong, hrm.stream_closed.cwndEce,
         hrm.stream_closed.tim, hrm.stream_closed.cwndTim⟩
      invalid_ack_sync := fun hft => False.elim (hNoFour hft) }

/-- A clean `Listen` incarnation (`inc.proto = []`, `inc.start.isReopened = false`,
`ListenEntryOk bound`) satisfies `Inc.Ok` at any `newMtu`. -/
theorem inc_ok_listen_change_mtu {receiveBytes : Usize} {key : Std.Array U8 32#usize}
    {oldMtu newMtu : U32} {bound : conn.Bound} {inc : Inc Msg}
    {staleOffer : Nat → List (Option Bool)} {handedOff : Bool}
    (hok : Inc.Ok (tcpLocalConfigOf receiveBytes oldMtu) key 0 tcpEndpointConfig inc
      staleOffer handedOff)
    (hnotReop : inc.start.isReopened = false)
    (hproto : inc.proto = [])
    (hclean : ∀ e ∈ entries inc.log, ListenEntryOk bound e)
    (hloc : ∀ net, network inc.pair = some net →
      ∀ addr, boundToAddr bound = some addr → net.localAddress = addr) :
    Inc.Ok (tcpLocalConfigOf receiveBytes newMtu) key 0 tcpEndpointConfig inc := by
  obtain ⟨net, hnet, hownOk, htr⟩ := hok
  rw [hnotReop] at htr
  have hvt : ValidTraceUntimed (tcpLocalConfigOf receiveBytes newMtu) key net 0 inc.agreed [] :=
    ((validTrace_iff_untimed_and_ackDeadlines _ _ _ _ _ _).mp
      (TcpLayerTopHandshakeTrace.validTrace_nil (deviceMtu := newMtu) receiveBytes key net inc.agreed)).1
  have hnew :=
    (TcpLayerTopHandshakeListenSynTrace.endpointTraceUntimed_and_noPending_of_listen_prefix
      (oldCfgOf := tcpLocalConfigOf receiveBytes oldMtu) (oldSecret := key)
      (cfgOf := tcpLocalConfigOf receiveBytes newMtu) (secret := key)
      net net inc.agreed inc.agreed tcpEndpointConfig bound (entries inc.log)
      (cookie := inc.own.any Ev.isRebuilt)
      htr hproto hclean hvt rfl (hloc net hnet)).1
  refine ⟨net, hnet, hownOk, ?_⟩
  rw [hnotReop]
  exact hnew

/-- `LastRecords` on a `Listen` row transfers to any `newMtu`. -/
theorem lastRecords_listen_change_mtu {oldMtu newMtu : U32}
    {lwE : PoolProofs.Lawful eR eM} {row : conn.Conn Bf Rn} {L : List (Inc Msg)}
    (hlis : row.state = .Listen) (_old : LastRecords oldMtu lwE row L) :
    LastRecords newMtu lwE row L :=
  LastRecords.of_not_four (by rw [hlis]; exact id)

end ListenTransfer

#print axioms TcpEventMtuOpenRel.of_fixed
#print axioms TcpEventMtuOpenRel.set_device_mtu
#print axioms TcpEventMtuOpenRel.with_too_big
#print axioms rowMatchesInc_listen_change_mtu
#print axioms inc_ok_listen_change_mtu
#print axioms lastRecords_listen_change_mtu

end StackGlue.Poll
