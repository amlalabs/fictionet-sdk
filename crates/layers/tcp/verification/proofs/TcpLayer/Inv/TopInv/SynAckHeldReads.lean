import TcpLayer.Inv.TopInv.SynAckHeld

/-! # What a held SYN,ACK retry reads (`SynAckHeld.frame_reads`)

`SynAckHeld.frame` asks a step to keep the whole send sequence state, the probe
answer, the whole retransmission state and the R2 setting, because `R2Blocked`
reads them in general. A held row has `SND.UNA = ISS`, and there `R2Blocked`
reads less: no zero-window probe is in play, the stall clock is `retry_since`
and the limit is `r2_syn_ms`. So the held state reads exactly

* the owed replies of the log,
* the state, `ISS`, `SND.UNA`, `SND.NXT`, `SND.MAX`,
* the first-SYN,ACK mark and the owed acknowledgment,
* `retrans.retry_since`, `retrans.r2_syn_ms`, `retrans.retransmissions`,
* the retransmission timer, and the RTO and ECN timer hold that explain a
  deadline past the limit of the clock,

and the clock from below. A step that changes the send window, the R2 setting
(`Set`), the probe clock or the path MSS keeps a held row held.

* `R2Blocked.frame_syn`: `R2Blocked` at `SND.UNA = ISS` across such a step.
* `SynAckHeld.frame_reads`: the held state across it.
* `owedHeld_frame_reads`: the two alternatives of `DueInv.owed_conn_replies`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
set_option autoImplicit false

namespace TcpLayerTopStreamResendGate

/-- While the SYN is unacknowledged `R2Blocked` reads `SND.UNA`, `ISS`, the retry clock, the
SYN limit and the retransmission count. -/
theorem R2Blocked.frame_syn {B E : Type} {row row' : conn.Conn B E} {now : U64}
    (blocked : R2Blocked row now)
    (syn : row.incarnation.send.una = row.incarnation.send.iss)
    (una : row'.incarnation.send.una = row.incarnation.send.una)
    (iss : row'.incarnation.send.iss = row.incarnation.send.iss)
    (since : row'.incarnation.retrans.retry_since = row.incarnation.retrans.retry_since)
    (r2 : row'.incarnation.retrans.r2_syn_ms = row.incarnation.retrans.r2_syn_ms)
    (count : row'.incarnation.retrans.retransmissions = row.incarnation.retrans.retransmissions) :
    R2Blocked row' now := by
  have syn' : row'.incarnation.send.una = row'.incarnation.send.iss := by rw [una, iss]; exact syn
  obtain ⟨-, -, finite, elapsed, counted⟩ := blocked
  have synTrue : decide (row.incarnation.send.una = row.incarnation.send.iss) = true :=
    decide_eq_true syn
  have synTrue' : decide (row'.incarnation.send.una = row'.incarnation.send.iss) = true :=
    decide_eq_true syn'
  simp only [synTrue, Bool.not_true, Bool.false_and, Bool.false_eq_true, eq_self, ↓reduceIte] at finite elapsed
  refine ⟨fun answered => answered.1 syn', ?_, ?_, ?_, ?_⟩
  · simp only [synTrue', Bool.not_true, Bool.false_and, Bool.false_eq_true, false_and,
      not_false_eq_true]
  · simp only [synTrue', eq_self, ↓reduceIte]
    rw [r2]
    exact finite
  · simp only [synTrue', Bool.not_true, Bool.false_and, Bool.false_eq_true, eq_self, ↓reduceIte]
    rw [r2, since]
    exact elapsed
  · rw [count]
    exact counted

end TcpLayerTopStreamResendGate

namespace TcpLayerTopInv

open TcpLayerTopStreamResendGate (R2Blocked)

variable {Bf Rn : Type}

/-- A reply queue that holds only SYN,ACKs, at most one of them, and is not empty is the one
SYN,ACK. -/
theorem eq_synAck_of_count {replies : List Reply}
    (allSynAck : ∀ q ∈ replies, q = Reply.synAck) (nonempty : replies ≠ [])
    (count : replies.count Reply.synAck ≤ 1) : replies = [Reply.synAck] := by
  match replies, allSynAck, nonempty, count with
  | [], _, nonempty, _ => exact absurd rfl nonempty
  | [q], allSynAck, _, _ => rw [allSynAck q List.mem_cons_self]
  | q :: next :: rest, allSynAck, _, count =>
    exfalso
    have first : q = Reply.synAck := allSynAck q List.mem_cons_self
    have second : next = Reply.synAck :=
      allSynAck next (List.mem_cons_of_mem _ List.mem_cons_self)
    subst first
    subst second
    have bound : 2 ≤ List.count Reply.synAck (Reply.synAck :: Reply.synAck :: rest) := by
      simp only [List.count_cons_self]
      omega
    omega

/-- A held row is in SYN-RECEIVED. -/
theorem SynAckHeld.state_eq {row : conn.Conn Bf Rn} {inc : Inc Msg} {clock : U64}
    (held : SynAckHeld row inc clock) : row.state = .SynReceived := held.2.1

/-- A held row has its SYN,ACK outstanding. -/
theorem SynAckHeld.una_lt_max {row : conn.Conn Bf Rn} {inc : Inc Msg} {clock : U64}
    (held : SynAckHeld row inc clock) : row.send.una.val < row.send.max.val := by
  rw [held.2.2.1]
  exact held.2.2.2.2.1

/-- A held row has sent its SYN,ACK. -/
theorem SynAckHeld.iss_lt_max {row : conn.Conn Bf Rn} {inc : Inc Msg} {clock : U64}
    (held : SynAckHeld row inc clock) : row.send.iss.val < row.send.max.val := held.2.2.2.2.1

/-- A held row owes no acknowledgment. -/
theorem SynAckHeld.ack_clear {row : conn.Conn Bf Rn} {inc : Inc Msg} {clock : U64}
    (held : SynAckHeld row inc clock) : row.ack_owed = false := held.2.2.2.2.2.2.1

/-- A held row has its retransmission timer armed, or the deadline lay past the limit of
the clock. -/
theorem SynAckHeld.timer_or_clock {row : conn.Conn Bf Rn} {inc : Inc Msg} {clock : U64}
    (held : SynAckHeld row inc clock) :
    row.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock row clock := held.2.2.2.2.2.2.2.2

/-- A step that keeps what a held row reads keeps it held. The clock may advance. -/
theorem SynAckHeld.frame_reads {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {clock later : U64}
    (held : SynAckHeld row inc clock) (le : clock.val ≤ later.val)
    (owed : owedReplies inc'.agreed inc'.proto = owedReplies inc.agreed inc.proto)
    (state : row'.incarnation.state = row.incarnation.state)
    (iss : row'.incarnation.send.iss = row.incarnation.send.iss)
    (una : row'.incarnation.send.una = row.incarnation.send.una)
    (next : row'.incarnation.send.next = row.incarnation.send.next)
    (max : row'.incarnation.send.max = row.incarnation.send.max)
    (first : row'.incarnation.send_cold.first_syn_ack = row.incarnation.send_cold.first_syn_ack)
    (ack : row'.incarnation.ack_owed = row.incarnation.ack_owed)
    (since : row'.incarnation.retrans.retry_since = row.incarnation.retrans.retry_since)
    (r2 : row'.incarnation.retrans.r2_syn_ms = row.incarnation.retrans.r2_syn_ms)
    (count : row'.incarnation.retrans.retransmissions = row.incarnation.retrans.retransmissions)
    (timer : row'.incarnation.timers.retransmit = row.incarnation.timers.retransmit)
    (rto : row'.incarnation.rtt.rto = row.incarnation.rtt.rto)
    (hold : row.incarnation.ecn.timer_hold = true → row'.incarnation.ecn.timer_hold = true) :
    SynAckHeld row' inc' later := by
  obtain ⟨owed0, state0, una0, next0, max0, first0, ack0, blocked0, timer0⟩ := held
  refine ⟨owed.trans owed0, state.trans state0, ?_, ?_, ?_, first.trans first0, ack.trans ack0,
    (blocked0.frame_syn una0 una iss since r2 count).mono le, ?_⟩
  · change row'.incarnation.send.una = row'.incarnation.send.iss
    rw [una, iss]
    exact una0
  · change row'.incarnation.send.next = row'.incarnation.send.iss
    rw [next, iss]
    exact next0
  · change row'.incarnation.send.iss.val < row'.incarnation.send.max.val
    rw [iss, max]
    exact max0
  · change row'.incarnation.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock row' later
    rw [timer]
    exact timer0.imp_right (fun saturated =>
      saturated.of_frame (Nat.le_of_eq (congrArg UScalar.val rto.symm)) hold le)

/-- The two alternatives of `DueInv.owed_conn_replies` across a step that keeps what the held
state reads and keeps a ready or deferred row ready or deferred. -/
theorem owedHeld_frame_reads {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {clock later : U64}
    (old : RowReadyOrDeferred row ∨ SynAckHeld row inc clock)
    (ready : RowReadyOrDeferred row → RowReadyOrDeferred row')
    (le : clock.val ≤ later.val)
    (owed : owedReplies inc'.agreed inc'.proto = owedReplies inc.agreed inc.proto)
    (state : row'.incarnation.state = row.incarnation.state)
    (iss : row'.incarnation.send.iss = row.incarnation.send.iss)
    (una : row'.incarnation.send.una = row.incarnation.send.una)
    (next : row'.incarnation.send.next = row.incarnation.send.next)
    (max : row'.incarnation.send.max = row.incarnation.send.max)
    (first : row'.incarnation.send_cold.first_syn_ack = row.incarnation.send_cold.first_syn_ack)
    (ack : row'.incarnation.ack_owed = row.incarnation.ack_owed)
    (since : row'.incarnation.retrans.retry_since = row.incarnation.retrans.retry_since)
    (r2 : row'.incarnation.retrans.r2_syn_ms = row.incarnation.retrans.r2_syn_ms)
    (count : row'.incarnation.retrans.retransmissions = row.incarnation.retrans.retransmissions)
    (timer : row'.incarnation.timers.retransmit = row.incarnation.timers.retransmit)
    (rto : row'.incarnation.rtt.rto = row.incarnation.rtt.rto)
    (hold : row.incarnation.ecn.timer_hold = true → row'.incarnation.ecn.timer_hold = true) :
    RowReadyOrDeferred row' ∨ SynAckHeld row' inc' later :=
  old.imp ready (fun held =>
    held.frame_reads le owed state iss una next max first ack since r2 count timer rto hold)

/-- The same, for a step that may also set the owed acknowledgment: a row that owes an
acknowledgment after the step is ready (`ackReady`), so the held alternative needs the
acknowledgment kept only when it stays clear. -/
theorem owedHeld_frame_reads_ack {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {clock later : U64}
    (old : RowReadyOrDeferred row ∨ SynAckHeld row inc clock)
    (ready : RowReadyOrDeferred row → RowReadyOrDeferred row')
    (le : clock.val ≤ later.val)
    (owed : owedReplies inc'.agreed inc'.proto = owedReplies inc.agreed inc.proto)
    (state : row'.incarnation.state = row.incarnation.state)
    (iss : row'.incarnation.send.iss = row.incarnation.send.iss)
    (una : row'.incarnation.send.una = row.incarnation.send.una)
    (next : row'.incarnation.send.next = row.incarnation.send.next)
    (max : row'.incarnation.send.max = row.incarnation.send.max)
    (first : row'.incarnation.send_cold.first_syn_ack = row.incarnation.send_cold.first_syn_ack)
    (ack : row'.incarnation.ack_owed = row.incarnation.ack_owed ∨ RowReadyOrDeferred row')
    (since : row'.incarnation.retrans.retry_since = row.incarnation.retrans.retry_since)
    (r2 : row'.incarnation.retrans.r2_syn_ms = row.incarnation.retrans.r2_syn_ms)
    (count : row'.incarnation.retrans.retransmissions = row.incarnation.retrans.retransmissions)
    (timer : row'.incarnation.timers.retransmit = row.incarnation.timers.retransmit)
    (rto : row'.incarnation.rtt.rto = row.incarnation.rtt.rto)
    (hold : row.incarnation.ecn.timer_hold = true → row'.incarnation.ecn.timer_hold = true) :
    RowReadyOrDeferred row' ∨ SynAckHeld row' inc' later := by
  rcases ack with ack | readyNow
  · exact owedHeld_frame_reads old ready le owed state iss una next max first ack since r2 count
      timer rto hold
  · exact Or.inl readyNow

end TcpLayerTopInv
