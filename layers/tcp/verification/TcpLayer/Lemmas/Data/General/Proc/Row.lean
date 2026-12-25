import TcpLayer.Inv.TopInv.RtoFloor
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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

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

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataGeneralProcRow

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- The per-slot clauses of `TcpTopRel`'s row invariants at slot `at_`, for the
row `row'` whose record's last incarnation is `inc'`. -/
structure ProcRowOk (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (s' : Tcp M Bf Rn Rw Ow) (l' : List (CallsEv Msg))
    (at_ : Usize) (row' : conn.Conn Bf Rn) (inc' : Inc Msg)
    : Prop extends RowClauses laws config key row' where
  -- RowsInv, at slot `at_`
  slot_wf : RowSlotWfWith laws config
    (RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ row') row' inc' ∧
      row'.generation.val > 0) row'
  -- NotBeforeInv, at slot `at_`
  rto_floor : row'.timers.retransmit ≠ seq.FAR →
    ∃ t_arm, t_arm ≤ row'.now.val ∧
      min (t_arm + rtoFloorOf row') seq.FAR.val ≤ row'.timers.retransmit.val
  persist_floor : row'.timers.persist ≠ seq.FAR →
    ∃ t_arm, t_arm ≤ row'.now.val ∧
      min (t_arm + 1) seq.FAR.val ≤ row'.timers.persist.val
  persist_at_una : PersistWake s'.clock row'
  time_wait_exact : row'.state = .TimeWait →
    row'.timers.time_wait.val =
      min (TcpProtoSpec.twAnchor inc'.agreed inc'.proto + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
    row'.incarnation.tw_at_far =
      decide (TcpProtoSpec.twAnchor inc'.agreed inc'.proto + 2 * TcpProtoSpec.mslMs = seq.FAR.val)
  time_wait_only : ClosingTimerInactive row' →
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
    RowReadyOrDeferred row' ∨ SynAckHeld row' inc' s'.clock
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
  window_waits : WindowWaits row' inc'.agreed (entries inc'.log)
  fin_queued_progress : row'.send.fin = conn.Fin.Queued →
    RowReadyOrDeferred row' ∨
    row'.send.una.val < row'.send.max.val ∨
    TcpLayerTopInv.QueuedOutputTimer row' s'.clock
  fin_queued_ready : row'.send.fin = conn.Fin.Queued →
    row'.send.una = row'.send.max → row'.send_buffer.len = 0#usize →
    row'.ecn.timer_hold = false →
    RowReadyOrDeferred row' ∨ WindowShut row'.send
  text_kept : TextKept row'
  resend_owed : ResendOwed row' inc' s'.clock
  unsent_progress : HasFourTuple row'.state →
    row'.state ≠ .SynSent →
    0 < row'.send_buffer.len.val →
    row'.send.una = row'.send.max →
    RowReadyOrDeferred row' ∨
    TcpLayerTopInv.QueuedOutputTimer row' s'.clock
  pending_reset_tracked : row'.reset ≠ conn.Reset.None → row'.owes = true
  pending_report_pullable : ¬ TcpProtoSpec.NoPendingEndpointObligations tcpEndpointConfig inc'.agreed
        (entries inc'.log) inc'.start.isReopened (inc'.own.any Ev.isRebuilt) →
    row'.reports.pending = true ∧ s'.reports_owed = true
  -- RowsInv.reopen_saved_sync, at slot `at_`
  from_tw_clear : row'.reopen.from_tw = false
  -- ClockInv.row_ecn_hold_clock, at slot `at_`
  ecn_hold_clock : EcnHoldClock row' s'.clock
  -- ClockInv.row_fresh_isn, at slot `at_`
  fresh_isn : FreshIsnClock key row' s'.clock

/-- The record of a row past SYN-SENT has PAWS on. -/
theorem ProcRowOk.paws {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize} {s' : Tcp M Bf Rn Rw Ow}
    {l' : List (CallsEv Msg)} {at_ : Usize} {row' : conn.Conn Bf Rn} {inc' : Inc Msg}
    (ok : ProcRowOk mem laws config key cookieKey deviceMtu s' l' at_ row' inc')
    (tuple : HasFourTuple row'.state) (sent : row'.state ≠ .SynSent) : inc'.agreed.pawsEnabled = true :=
  ((ok.slot_wf.connected tuple).matched.1.agreed_sync tuple sent).2.2.2.2.1

end TcpLayerTopDataGeneralProcRow
