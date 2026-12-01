import TcpLayerTopInv

/-! # The row a `.process` arrival leaves (`TcpLayerTopDataGeneralProcRow`)

`ProcRowOk mem laws config key s' l' at_ row' inc'`: the row `row'` now in slot
`at_` of host `s'`, with `inc'` the last incarnation of its record after the
log `l'`, meets every per-slot clause of `RowsInv`, `NotBeforeInv` and
`DueInv`, each stated at that one slot: the clause's body with `i := at_`,
`row := row'`, `inc := inc'`. `RowMatchesInc` is inside `slot_wf`, as there.

The `.process` step (`TcpLayerTopDataGeneralProcHost`) takes it for the
processed row and moves every other slot and the host-level parts of
`TcpTopRel` itself. The row-level lemmas, one per Rust path, conclude it.

`from_tw_clear` replaces `RowsInv.reopen_saved_sync` at this slot: that clause
puts a row with `reopen.from_tw` in SYN-RECEIVED, which no `.process` arrival
leaves a row in.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopDataGeneralProcRow

/-- The per-slot clauses of `TcpTopRel`'s row invariants at slot `at_`, for the
row `row'` whose record's last incarnation is `inc'`. -/
structure ProcRowOk {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)
    (s' : Tcp M Bf Rn Rw Ow) (l' : List (CallsEv Msg))
    (at_ : Usize) (row' : conn.Conn Bf Rn) (inc' : Inc Msg) : Prop where
  -- RowsInv, at slot `at_`
  gen_mono : ∀ g, tcpNameId { row := at_, generation := g } ∈ names (toHostLog l') →
    g.val ≤ row'.generation.val
  cold_mask_sound : ColdMaskSound row'
  live_no_reset : row'.state ≠ .Closed → row'.reset = conn.Reset.None
  live_no_close_report : row'.state ≠ .Closed →
    row'.reports.close = conn.CloseReport.None
  est_fin_none : row'.state = .Established → row'.send.fin = .None
  est_recv_fin : row'.state = .Established → row'.recv.fin = false
  rx_shift_eq : tcpShiftFor ((bufLaw laws).view row'.recv_buffer.storage).length =
      tcpShiftFor config.receive_bytes.val
  retrans_limits_wf : row'.retrans.r2_syn_ms = 180000#u64
  syn_una_iss_sync : HasFourTuple row'.state →
    ((row'.state = .SynSent ∨ row'.state = .SynReceived) → row'.send.una = row'.send.iss) ∧
    (row'.send.una = row'.send.iss →
      row'.state = .SynSent ∨ row'.state = .SynReceived ∨ row'.state = .FinWait1 ∨ row'.state = .Closing)
  ts_offset_sync : HasFourTuple row'.state →
    let net := match row'.ends.network with
      | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
      | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv
    row'.send_cold.ts_offset.val =
      (tcpTsOffset key net (UInt16.ofNat row'.ends.local_port.val)
        (UInt16.ofNat row'.ends.remote_port.val)) % 4294967296
  receive_shift_sync : HasFourTuple row'.state →
    row'.agreed.receive_shift.val =
      (match row'.state, row'.agreed.scaling with
       | .SynSent, _ => tcpShiftFor config.receive_bytes.val
       | _, .On => tcpShiftFor config.receive_bytes.val
       | _, .Off => 0)
  pre_sync_clean : (row'.state = .Closed →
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
  slot_wf : RingWf (bufLaw laws) row'.recv_buffer ∧
    RingWf (bufLaw laws) row'.send_buffer ∧
    config.receive_bytes.val ≤ ((bufLaw laws).view row'.recv_buffer.storage).length ∧
    config.send_bytes.val ≤ ((bufLaw laws).view row'.send_buffer.storage).length ∧
    config.runs.val ≤ ((runsLaw laws).view row'.early.rows).length ∧
    config.runs.val ≤ ((runsLaw laws).view row'.sacked.rows).length ∧
    TcpLayerSackInv.SackBoardInv (runsLaw laws) row' ∧
    TcpLayerSackInv.RunsInv (runsLaw laws) row'.early row'.recv.next.val
      (min row'.recv.edge.val
        (row'.recv.next.val +
          (((bufLaw laws).view row'.recv_buffer.storage).length - row'.recv_buffer.len.val))) ∧
    row'.ack_delay_ms.val ≤ 200 ∧
    row'.challenge.count.val ≤ row'.settings.challenge_limit.val ∧
    (row'.keep_alive_ms = seq.FAR ∨
      (1 ≤ row'.keep_alive_ms.val ∧ row'.keep_alive_ms.val ≤ seq.FAR.val / 4)) ∧
    (row'.user_timeout_ms = seq.FAR ∨
      (1 ≤ row'.user_timeout_ms.val ∧ row'.user_timeout_ms.val ≤ seq.FAR.val / 4)) ∧
    (row'.idle = conn.Idle.Off ↔
      (row'.keep_alive_ms = seq.FAR ∧ row'.user_timeout_ms = seq.FAR)) ∧
    (row'.state = .Closed →
      row'.owes = (match row'.reset with | conn.Reset.None => false | conn.Reset.Owed .. => true) ∧
      row'.timers.wake = seq.FAR ∧
      (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0) ∧
    (row'.state = .Listen →
      row'.timers.wake = seq.FAR ∧
      RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ row') row' inc' ∧
      row'.generation.val > 0) ∧
    (HasFourTuple row'.state →
      seq.CYCLE.val ≤ row'.send.iss.val ∧
      row'.send.iss.val ≤ row'.send.una.val ∧
      row'.send.una.val ≤ row'.send.next.val ∧
      row'.send.next.val ≤ row'.send.max.val ∧
      row'.send.max.val < seq.LIMIT.val ∧
      (row'.send.max.val - row'.send.una.val + finRoom row'.send.fin ≤ 1073741826 ∧ sendEnd row' + 3 + isnRoom row' ≤ seq.LIMIT.val) ∧
      row'.send.window.val ≤ 1073741824 ∧
      row'.send.max_window.val ≤ 1073725440 ∧
      row'.agreed.send_shift.val ≤ 14 ∧
      row'.agreed.receive_shift.val ≤ 14 ∧
      seq.CYCLE.val ≤ row'.recv.irs.val ∧
      row'.recv.irs.val ≤ row'.recv.next.val ∧
      row'.recv.next.val ≤ row'.recv.edge.val ∧
      row'.recv.edge.val - row'.recv.next.val ≤ 1073741824 ∧
      row'.recv.edge.val - row'.recv.next.val ≤ 65535 * 2 ^ row'.agreed.receive_shift.val ∧
      row'.recv.edge.val < seq.LIMIT.val - 1 ∧
      (RttProofs.config row'.rtt_config).Valid ∧
      (RttProofs.tcp row'.rtt).Bounded ∧
      1000 ≤ row'.rtt.rto.val ∧ row'.rtt.rto.val ≤ 60000 ∧
      row'.keep_alive_from.val ≤ row'.now.val ∧
      row'.retrans.una_since.val ≤ row'.now.val ∧
      row'.outstanding_since.val ≤ row'.now.val ∧
      row'.last_heard.val ≤ row'.now.val ∧
      TxChecksumAndMtuOk row' ∧
      CongestionWf row'.congestion row'.cc.cubic ∧
      (∀ at' : U64, row'.send.fin = conn.Fin.Sent at' →
        (row'.send.una.val ≤ at'.val → at'.val = textStart row' + row'.send_buffer.len.val) ∧
        (at'.val < row'.send.una.val → row'.send_buffer.len.val = 0)) ∧
      row'.recv.edge.val - row'.recv.next.val ≤
        ((bufLaw laws).view row'.recv_buffer.storage).length - row'.recv_buffer.len.val ∧
      (row'.retrans.probe_since = seq.FAR ∨ row'.retrans.probe_since.val ≤ row'.now.val) ∧
      RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ row') row' inc' ∧
        row'.generation.val > 0)
  -- NotBeforeInv, at slot `at_`
  rto_floor : row'.timers.retransmit ≠ seq.FAR →
    ∃ t_arm, t_arm ≤ row'.now.val ∧
      min (t_arm + max 1000 row'.rtt.rto.val) seq.FAR.val ≤ row'.timers.retransmit.val
  persist_floor : row'.timers.persist ≠ seq.FAR →
    ∃ t_arm, t_arm ≤ row'.now.val ∧
      min (t_arm + 1) seq.FAR.val ≤ row'.timers.persist.val
  persist_at_una : PersistWake s'.clock row'
  time_wait_exact : row'.state = .TimeWait →
    row'.timers.time_wait.val =
      min (TcpProtoSpec.twAnchor inc'.agreed inc'.proto + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
    row'.incarnation.tw_at_far =
      decide (TcpProtoSpec.twAnchor inc'.agreed inc'.proto + 2 * TcpProtoSpec.mslMs = seq.FAR.val)
  time_wait_only : row'.state ≠ .TimeWait →
    row'.timers.time_wait = seq.FAR ∧ row'.incarnation.tw_at_far = false
  user_timeout_valid : row'.user_timeout_at ≠ seq.FAR →
    row'.user_timeout_ms ≠ seq.FAR ∧
    HasFourTuple row'.state ∧
    (row'.send.una.val < row'.send.max.val ∨
     (row'.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row'.probes_unanswered.val))
  idle_positive_and_eligible : row'.timers.idle ≠ seq.FAR →
    IdleEligibleOrUserTimeoutActive row' ∧
    ∃ t_arm, t_arm ≤ row'.now.val ∧ t_arm < row'.timers.idle.val
  idle_deadlines_exact : row'.timers.idle.val = min row'.keep_alive_at.val row'.user_timeout_at.val ∧
    (row'.keep_alive_ms = seq.FAR → row'.keep_alive_owed = conn.KeepAlive.No) ∧
    (row'.idle = conn.Idle.Off →
      row'.keep_alive_at = seq.FAR ∧
      row'.user_timeout_at = seq.FAR ∧
      row'.keep_alive_owed = conn.KeepAlive.No) ∧
    (row'.idle = conn.Idle.On →
      row'.keep_alive_at.val = keepAliveDeadline row' ∧
      row'.user_timeout_at.val = userTimeoutDeadline row') ∧
    KaOwedDue row'
  rtt_min_floor : 1000 ≤ row'.rtt_config.minimum.val ∧
    row'.rtt_config =
      { granularity := 1#u64, initial_rto := 1000#u64,
        minimum := 1000#u64, maximum := some 60000#u64 }
  timers_wake_eq : row'.timers.wake.val =
      min row'.timers.retransmit.val
        (min row'.timers.ack.val
          (min row'.timers.time_wait.val
            (min row'.timers.persist.val row'.timers.idle.val)))
  -- DueInv, at slot `at_`
  owed_conn_replies : TcpProtoSpec.owedReplies inc'.agreed inc'.proto ≠ [] →
    RowReadyOrDeferred row'
  active_open_syn_due : row'.state = .SynSent → row'.send.next = row'.send.iss →
    RowReadyOrDeferred row' ∨
    (row'.send.una.val < row'.send.max.val ∧
      (row'.timers.retransmit ≠ seq.FAR ∨ seq.FAR.val ≤ s'.clock.val + max 1000 row'.rtt.rto.val))
  ack_deadline_armed : ∀ idx rx, inc'.proto[idx]? = some (.received rx) →
    TcpProtoSpec.needsAck inc'.agreed (inc'.proto.take idx) rx = true →
    (∀ k tx, idx < k → inc'.proto[k]? = some (.sent tx) →
      TcpProtoSpec.acksRx inc'.agreed (inc'.proto.take idx) rx tx = false) →
    row'.state ≠ .Closed ∧ row'.state ≠ .Listen ∧ row'.state ≠ .SynSent ∧
    ((row'.ack_owed = true ∧ row'.owes = true) ∨
     (row'.ack_owed = true ∧ (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∧
       (AckDeferredBelow l' (slotRecordId at_ row') rx ∨ rx.t + TcpProtoSpec.ackDelayMs ≤ s'.clock.val)) ∨
     (row'.timers.ack ≠ seq.FAR ∧ row'.timers.ack.val < rx.t + TcpProtoSpec.ackDelayMs))
  unacked_rto_armed : ∀ t0, TcpProtoSpec.earliestOutstanding inc'.agreed inc'.proto = some t0 →
    row'.send.una.val < row'.send.max.val ∧
    (RowReadyOrDeferred row' ∨ row'.timers.retransmit ≠ seq.FAR ∨
      RtoProgressClock row' s'.clock)
  unacked_retransmit_armed : row'.send.una.val < row'.send.max.val →
    row'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock row' s'.clock ∨
      row'.state = .Listen
  zwp_armed : ∀ b, TcpProtoSpec.peerAckWindow inc'.agreed inc'.proto = some (b, 0) →
    0 < row'.send_buffer.len.val →
    (row'.send.una = row'.send.next →
      RowReadyOrDeferred row' ∨ row'.timers.persist ≠ seq.FAR ∨
        (row'.send.una.val < row'.send.max.val ∧ row'.timers.retransmit ≠ seq.FAR) ∨
        RtoProgressClock row' s'.clock) ∧
    (row'.send.una.val < row'.send.next.val →
      RowReadyOrDeferred row' ∨ row'.timers.retransmit ≠ seq.FAR ∨
        RtoProgressClock row' s'.clock)
  fin_queued_progress : row'.send.fin = conn.Fin.Queued →
    RowReadyOrDeferred row' ∨
    row'.send.una.val < row'.send.max.val ∨
    TcpLayerTopInv.QueuedOutputTimer row' s'.clock
  fin_queued_ready : row'.send.fin = conn.Fin.Queued →
    row'.send.una = row'.send.max → row'.send_buffer.len = 0#usize →
    row'.ecn.timer_hold = false →
    RowReadyOrDeferred row'
  unsent_progress : HasFourTuple row'.state →
    row'.state ≠ .SynSent →
    0 < row'.send_buffer.len.val →
    row'.send.una = row'.send.max →
    RowReadyOrDeferred row' ∨
    TcpLayerTopInv.QueuedOutputTimer row' s'.clock
  pending_reset_tracked : row'.reset ≠ conn.Reset.None → row'.owes = true
  pending_report_pullable : ¬ TcpProtoSpec.NoPendingEndpointObligations tcpEndpointConfig inc'.agreed
        (entries inc'.log) inc'.start.isReopened →
    row'.reports.pending = true ∧ s'.reports_owed = true
  -- RowsInv.reopen_saved_sync, at slot `at_`
  from_tw_clear : row'.reopen.from_tw = false
  -- ClockInv.row_ecn_hold_clock, at slot `at_`
  ecn_hold_clock : EcnHoldClock row' s'.clock
  -- ClockInv.row_fresh_isn, at slot `at_`
  fresh_isn : FreshIsnClock key row' s'.clock

end TcpLayerTopDataGeneralProcRow
