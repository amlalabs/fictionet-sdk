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


/-- Every clause of the invariant about slot `i` holding `row`. -/
structure SlotInv {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)
    (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) (clk : U64) (ro ao : Bool)
    (i : Usize) (row : conn.Conn Bf Rn) : Prop where
  row_now_le : row.now.val ≤ clk.val
  row_ecn_hold_clock : EcnHoldClock row clk
  row_fresh_isn : FreshIsnClock key row clk
  reports_owed_sound : ro = false → row.reports.pending = false
  advice_owed_sound : ao = false → row.retrans.negative_advice_owed = false
  cold_mask_sound : ColdMaskSound row
  live_no_reset : row.state ≠ .Closed → row.reset = conn.Reset.None
  live_no_close_report : row.state ≠ .Closed →
    row.reports.close = conn.CloseReport.None
  est_fin_none : row.state = .Established → row.send.fin = .None
  est_recv_fin : row.state = .Established → row.recv.fin = false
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
        ((bufLaw laws).view row.recv_buffer.storage).length row.now.val ∧
      TcpLayerTopInv.ReopenSeatIss row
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
      row.user_timeout_at.val = userTimeoutDeadline row) ∧
    KaOwedDue row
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
    RowReadyOrDeferred row ∨
    (row.send.una.val < row.send.max.val ∧
      (row.timers.retransmit ≠ seq.FAR ∨ seq.FAR.val ≤ clk.val + max 1000 row.rtt.rto.val))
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
      RtoProgressClock row clk)
  unacked_retransmit_armed : ∀ inc, ActiveAt laws cs l i row inc →
    row.send.una.val < row.send.max.val →
    row.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock row clk ∨
      row.state = .Listen
  zwp_armed : ∀ inc b, ActiveAt laws cs l i row inc →
    TcpProtoSpec.peerAckWindow inc.agreed inc.proto = some (b, 0) →
    0 < row.send_buffer.len.val →
    (row.send.una = row.send.next →
      RowReadyOrDeferred row ∨ row.timers.persist ≠ seq.FAR ∨
        (row.send.una.val < row.send.max.val ∧ row.timers.retransmit ≠ seq.FAR) ∨
        RtoProgressClock row clk) ∧
    (row.send.una.val < row.send.next.val →
      RowReadyOrDeferred row ∨ row.timers.retransmit ≠ seq.FAR ∨
        RtoProgressClock row clk)
  fin_queued_progress : ∀ inc, ActiveAt laws cs l i row inc →
    row.send.fin = conn.Fin.Queued →
    RowReadyOrDeferred row ∨
    row.send.una.val < row.send.max.val ∨
    QueuedOutputTimer row clk
  fin_queued_ready : ∀ inc, ActiveAt laws cs l i row inc →
    row.send.fin = conn.Fin.Queued →
    row.send.una = row.send.max →
    row.send_buffer.len = 0#usize →
    row.ecn.timer_hold = false →
    RowReadyOrDeferred row
  unsent_progress : ∀ inc, ActiveAt laws cs l i row inc →
    HasFourTuple row.state →
    row.state ≠ .SynSent →
    0 < row.send_buffer.len.val →
    row.send.una = row.send.max →
    RowReadyOrDeferred row ∨
    QueuedOutputTimer row clk
  pending_reset_tracked :
    row.reset ≠ conn.Reset.None → row.owes = true
  pending_report_pullable : ∀ inc, ActiveAt laws cs l i row inc →
    ¬ TcpProtoSpec.NoPendingEndpointObligations tcpEndpointConfig inc.agreed
        (entries inc.log) inc.start.isReopened →
    row.reports.pending = true ∧ ro = true


section

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- A four-tuple slot carries well-formed congestion control state. -/
theorem SlotInv.congestion_wf {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row : conn.Conn Bf Rn}
    (slot : SlotInv laws config key cs l clk ro ao i row) (four : HasFourTuple row.state) :
    CongestionWf row.congestion row.cc.cubic := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, connected⟩ := slot.slot_wf
  have facts := connected four
  repeat (first | exact facts.1 | replace facts := facts.2)

theorem SlotInv.connected_rtt_bounds {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row : conn.Conn Bf Rn}
    (slot : SlotInv laws config key cs l clk ro ao i row) (four : HasFourTuple row.state) :
    ConnectedRttBounds row := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, connected⟩ := slot.slot_wf
  have facts := connected four
  iterate 16 (replace facts := facts.2)
  exact ⟨facts.1, facts.2.1, facts.2.2.1, facts.2.2.2.1⟩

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
  row_ecn_hold_clock := hci.row_ecn_hold_clock i row hs
  row_fresh_isn := hci.row_fresh_isn i row hs
  reports_owed_sound := fun h => hq.reports_owed_sound h i row hs
  advice_owed_sound := fun h => hq.advice_owed_sound h i row hs
  cold_mask_sound := hRows.cold_mask_sound i row hs
  live_no_reset := hRows.live_no_reset i row hs
  live_no_close_report := hRows.live_no_close_report i row hs
  est_fin_none := hRows.est_fin_none i row hs
  est_recv_fin := hRows.est_recv_fin i row hs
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
  unacked_retransmit_armed := fun inc ha => hdue.unacked_retransmit_armed i row inc ⟨hs, ha⟩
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
    refine ⟨fun t ht => ?_, ?_⟩
    · rw [h.1 t (by omega), h.1 n' hle]
    · replace h := h.2
      repeat (refine ⟨h.1, ?_⟩; replace h := h.2)
      exact ⟨⟨h.1.rtt_config, h.1.r2_syn_ms, h.1.tx_checksum_mtu,
        h.1.una_since.trans hle, h.1.outstanding_since.trans hle,
        h.1.probe_since.imp_right (fun ht => ht.trans hle), h.1.probe_clear, h.1.repair_sack_sync⟩, h.2⟩

end

end TcpLayerTopTimersTickSlot
