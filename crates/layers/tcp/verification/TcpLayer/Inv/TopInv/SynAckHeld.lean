import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowDefs.RowMatchesInc

/-! # A SYN,ACK retry held by the retransmission limit (`SynAckHeld`)

A duplicate of the passive opening SYN asks for the SYN,ACK again (RFC 9293
section 3.10.7.4; `TcpProtoSpec.passiveSynRetry`). When R2 has already passed
for the SYN,ACK and the retransmission timer has not yet expired, `plan_row`
denies the repeat (`retransmission_allowed`), no acknowledgment is owed, and
the row sends nothing: it is neither ready nor deferred while the log still
owes the SYN,ACK. The debt ends at the timer, which closes the row under R2,
or at an earlier SYN,ACK. Near the limit of the host
clock the deadline `now + RTO` saturates and the timer is not armed
(`RtoProgressClock`), as for every other retransmission clause.

`DueInv.owed_conn_replies` reads this as its second alternative. The native
runs are `suite::connection_setup::held_passive_retry_sends_nothing_and_is_not_ready`
and `held_passive_retry_near_the_clock_limit_has_no_deadline`.

* `R2Blocked.mono`: the limit, once reached, stays reached as the clock advances.
* `SynAckHeld.mono`: so does the held state of an unchanged row and log.
* `SynAckHeld.frame`: a step that keeps what the held state reads keeps it.
* `owedHeld_frame`: the same for the clause's two alternatives together. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
set_option autoImplicit false

namespace TcpLayerTopStreamResendGate

/-- `check_retrans_r1_r2` denies a resend (`TcpLayerTopTimersTickRow.check_retrans_r1_r2_spec`):
more than R1 timeouts, no answered zero-window probe, and the R2 time since the stall's clock
has passed (the probe clock at `FAR` is no clock). -/
def R2Blocked {B E : Type} (row : conn.Conn B E) (now : U64) : Prop :=
  let syn : Bool := decide (row.incarnation.send.una = row.incarnation.send.iss)
  let zwp : Bool := !syn && (row.incarnation.send.window == 0#u64)
  let zwpAnswered : Prop :=
    row.incarnation.send.una ≠ row.incarnation.send.iss ∧ row.incarnation.send.window = 0#u64 ∧
      row.incarnation.probe_answered = conn.Answered.Yes
  let since : U64 := if zwp then row.incarnation.retrans.probe_since else row.incarnation.retrans.retry_since
  let r2 : U64 := if syn then row.incarnation.retrans.r2_syn_ms else row.settings.r2_ms
  ¬ zwpAnswered ∧ ¬ (zwp = true ∧ since = seq.FAR) ∧
    r2.val < seq.FAR.val ∧ r2.val ≤ now.val - since.val ∧
    conn.R1_RETRANSMISSIONS.val < row.incarnation.retrans.retransmissions.val

/-- The limit, once reached, stays reached as the clock advances. -/
theorem R2Blocked.mono {B E : Type} {row : conn.Conn B E} {now later : U64}
    (blocked : R2Blocked row now) (le : now.val ≤ later.val) : R2Blocked row later := by
  obtain ⟨unanswered, started, finite, elapsed, count⟩ := blocked
  exact ⟨unanswered, started, finite, elapsed.trans (Nat.sub_le_sub_right le _), count⟩

/-- `R2Blocked` reads SND.UNA, ISS, the window, the probe answer, the clocks of the stall, the count of timeouts and the
two limits. -/
theorem R2Blocked.frame_fields {B E : Type} {row row' : conn.Conn B E} {now : U64}
    (blocked : R2Blocked row now)
    (una : row'.incarnation.send.una = row.incarnation.send.una)
    (iss : row'.incarnation.send.iss = row.incarnation.send.iss)
    (window : row'.incarnation.send.window = row.incarnation.send.window)
    (answered : row'.incarnation.probe_answered = row.incarnation.probe_answered)
    (probe : row'.incarnation.retrans.probe_since = row.incarnation.retrans.probe_since)
    (since : row'.incarnation.retrans.retry_since = row.incarnation.retrans.retry_since)
    (r2Syn : row'.incarnation.retrans.r2_syn_ms = row.incarnation.retrans.r2_syn_ms)
    (count : row'.incarnation.retrans.retransmissions = row.incarnation.retrans.retransmissions)
    (r2 : row'.settings.r2_ms = row.settings.r2_ms) : R2Blocked row' now := by
  unfold R2Blocked at blocked ⊢
  rw [una, iss, window, answered, probe, since, r2Syn, count, r2]
  exact blocked

/-- A step that keeps the whole retransmission state. -/
theorem R2Blocked.frame {B E : Type} {row row' : conn.Conn B E} {now : U64}
    (blocked : R2Blocked row now)
    (send : row'.incarnation.send = row.incarnation.send)
    (answered : row'.incarnation.probe_answered = row.incarnation.probe_answered)
    (retrans : row'.incarnation.retrans = row.incarnation.retrans)
    (r2 : row'.settings.r2_ms = row.settings.r2_ms) : R2Blocked row' now :=
  blocked.frame_fields (congrArg (·.una) send) (congrArg (·.iss) send) (congrArg (·.window) send) answered
    (congrArg (·.probe_since) retrans) (congrArg (·.retry_since) retrans)
    (congrArg (·.r2_syn_ms) retrans) (congrArg (·.retransmissions) retrans) r2

end TcpLayerTopStreamResendGate

namespace TcpLayerTopInv

open TcpLayerTopStreamResendGate (R2Blocked)

variable {Bf Rn : Type}

/-- The row holds a SYN,ACK retry: the log owes exactly the SYN,ACK, the row is in
SYN-RECEIVED with its SYN,ACK sent and unacknowledged and the cursor back at ISS, no
acknowledgment is owed, R2 denies the repeat at `clock`, and the retransmission timer that
ends the wait is armed, or its deadline lay past the limit of the clock. -/
def SynAckHeld (row : conn.Conn Bf Rn) (inc : Inc Msg) (clock : U64) : Prop :=
  owedReplies inc.agreed inc.proto = [.synAck] ∧ row.state = .SynReceived ∧
    row.send.una = row.send.iss ∧ row.send.next = row.send.iss ∧
    row.send.iss.val < row.send.max.val ∧
    row.send_cold.first_syn_ack = .Gone ∧ row.ack_owed = false ∧
    R2Blocked row clock ∧ (row.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock row clock)

/-- An unchanged row and log stay held as the clock advances. -/
theorem SynAckHeld.mono {row : conn.Conn Bf Rn} {inc : Inc Msg} {clock later : U64}
    (held : SynAckHeld row inc clock) (le : clock.val ≤ later.val) : SynAckHeld row inc later := by
  obtain ⟨owed, state, una, next, max, first, ack, blocked, timer⟩ := held
  exact ⟨owed, state, una, next, max, first, ack, blocked.mono le,
    timer.imp_right (fun saturated => saturated.clock_mono le)⟩

/-- A step that keeps what the held state reads keeps it: the owed replies of the log, and
the row's state, send sequence state, first-SYN,ACK mark, owed acknowledgment, probe answer,
retransmission limits, R2 setting, retransmission timer, RTO and ECN timer hold. The clock
may advance. -/
theorem SynAckHeld.frame {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg} {clock later : U64}
    (held : SynAckHeld row inc clock) (le : clock.val ≤ later.val)
    (owed : owedReplies inc'.agreed inc'.proto = owedReplies inc.agreed inc.proto)
    (state : row'.incarnation.state = row.incarnation.state)
    (send : row'.incarnation.send = row.incarnation.send)
    (first : row'.incarnation.send_cold.first_syn_ack = row.incarnation.send_cold.first_syn_ack)
    (ack : row'.incarnation.ack_owed = row.incarnation.ack_owed)
    (answered : row'.incarnation.probe_answered = row.incarnation.probe_answered)
    (retrans : row'.incarnation.retrans = row.incarnation.retrans)
    (r2 : row'.settings.r2_ms = row.settings.r2_ms)
    (timer : row'.incarnation.timers.retransmit = row.incarnation.timers.retransmit)
    (rto : row'.incarnation.rtt.rto = row.incarnation.rtt.rto := by first | rfl | assumption)
    (hold : row.incarnation.ecn.timer_hold = true → row'.incarnation.ecn.timer_hold = true := by
      first | exact id | assumption) :
    SynAckHeld row' inc' later := by
  obtain ⟨owed0, state0, una0, next0, max0, first0, ack0, blocked0, timer0⟩ := held
  refine ⟨owed.trans owed0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact state.trans state0
  · change row'.incarnation.send.una = row'.incarnation.send.iss
    rw [send]
    exact una0
  · change row'.incarnation.send.next = row'.incarnation.send.iss
    rw [send]
    exact next0
  · change row'.incarnation.send.iss.val < row'.incarnation.send.max.val
    rw [send]
    exact max0
  · exact first.trans first0
  · exact ack.trans ack0
  · exact (blocked0.frame send answered retrans r2).mono le
  · change row'.incarnation.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock row' later
    rw [timer]
    exact timer0.imp_right (fun saturated =>
      saturated.of_frame (Nat.le_of_eq (congrArg UScalar.val rto.symm)) hold le)

/-- The two alternatives of `DueInv.owed_conn_replies` across a step that keeps what the held
state reads and keeps a ready or deferred row ready or deferred. -/
theorem owedHeld_frame {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg} {clock later : U64}
    (old : RowReadyOrDeferred row ∨ SynAckHeld row inc clock)
    (ready : RowReadyOrDeferred row → RowReadyOrDeferred row')
    (le : clock.val ≤ later.val)
    (owed : owedReplies inc'.agreed inc'.proto = owedReplies inc.agreed inc.proto)
    (state : row'.incarnation.state = row.incarnation.state)
    (send : row'.incarnation.send = row.incarnation.send)
    (first : row'.incarnation.send_cold.first_syn_ack = row.incarnation.send_cold.first_syn_ack)
    (ack : row'.incarnation.ack_owed = row.incarnation.ack_owed)
    (answered : row'.incarnation.probe_answered = row.incarnation.probe_answered)
    (retrans : row'.incarnation.retrans = row.incarnation.retrans)
    (r2 : row'.settings.r2_ms = row.settings.r2_ms)
    (timer : row'.incarnation.timers.retransmit = row.incarnation.timers.retransmit)
    (rto : row'.incarnation.rtt.rto = row.incarnation.rtt.rto := by first | rfl | assumption)
    (hold : row.incarnation.ecn.timer_hold = true → row'.incarnation.ecn.timer_hold = true := by
      first | exact id | assumption) :
    RowReadyOrDeferred row' ∨ SynAckHeld row' inc' later :=
  old.imp ready (fun held =>
    held.frame le owed state send first ack answered retrans r2 timer rto hold)

/-- The same row and record at a later clock: the form most read sites need. -/
theorem owedHeld_mono {row : conn.Conn Bf Rn} {inc : Inc Msg} {clock later : U64}
    (old : RowReadyOrDeferred row ∨ SynAckHeld row inc clock) (le : clock.val ≤ later.val) :
    RowReadyOrDeferred row ∨ SynAckHeld row inc later :=
  old.imp_right (fun held => held.mono le)

/-- A held row is not ready: the SYN,ACK is the only thing it has to send. -/
theorem SynAckHeld.owed_ne {row : conn.Conn Bf Rn} {inc : Inc Msg} {clock : U64}
    (held : SynAckHeld row inc clock) : owedReplies inc.agreed inc.proto ≠ [] := by
  rw [held.1]
  exact List.cons_ne_nil _ _

end TcpLayerTopInv
