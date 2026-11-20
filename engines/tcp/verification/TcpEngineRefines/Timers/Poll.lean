import TcpEngineRefines.Events.Close
import TcpEngineRefines.Events.Acknowledgment
import TcpEngineRefines.Receive.AppendText
import TcpEngineRefines.Timers.Due
import TcpEngineRefines.TimerReads
import TcpEngineRefines.Wake

/-! # The timers fire (RFC 9293 sections 3.8.1, 3.8.3, 3.10.8; RFC 6298)

`poll` tests the timer rows in a fixed order and runs the first that is
due. Each `poll_*_mid` theorem is one arm, Mid -> Mid against
`TcpSpec.poll`: its own test holds and every earlier test fails, as the
spec's `if` chain reads them.

- PENDING (`pendingUntil`, the PENDING state's limit), APPLICATION (the
  application's deadline) and the user timeout (RFC 9293 3.8.3, once
  `failureReady`): flush to CLOSED, report the timeout and the reset.
- TIME-WAIT (`timeWaitUntil`, RFC 9293 3.10.8): flush, report "closed".
- ACK_DUE (the delayed ACK, RFC 9293 3.8.6.3), once no retransmission is
  due: send the acknowledgment.

`poll` opens with a translated pair bind on the user deadline;
`poll_head` splits it, and in both branches the engine passed on is the
engine itself (`poll_self`). `user_due_spec` reads the user test.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- RFC 9293 section 3.8.3: the stored user deadline has passed exactly when
the spec's has. -/
theorem user_due_spec {tc : control.Tcb} {t : TcpSpec.Tcb} (r : TcbRel tc t)
    (clock : t.now < TcpSpec.horizon) :
    tc.user_deadline.any (fun «at» => decide («at» <= tc.now)) = TcpSpec.due t.now t.userDeadline := by
  have hu := r.userDeadline
  unfold stored at hu
  rw [← stored_due t.now clock, ← hu, ← r.now]
  cases tc.user_deadline <;> rfl

/-- The engine `poll` passes on after the pair bind is unchanged. -/
theorem poll_self {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER}
    {o : Option U64} (h : s.tcb.user_deadline = o) :
    { s with tcb := { s.tcb with user_deadline := o } } = s := by
  rw [← h]

/-- RFC 9293 section 3.9.1.3 and RFC 6298 section 5: the engine's flight
test is the spec's. -/
theorem flight_spec {tc : control.Tcb} {t : TcpSpec.Tcb} (r : TcbRel tc t) :
    decide (tc.snd_una < tc.snd_next) = decide (t.sndUna < t.sndNext) := by
  have una : (tc.snd_una.val : Int) = t.sndUna := r.sndUna
  have nxt : (tc.snd_next.val : Int) = t.sndNext := r.sndNext
  rw [← una, ← nxt]
  apply decide_eq_decide.mpr
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

set_option hygiene false in
/-- Unfold `poll`, split its pair bind on the user deadline, and pass the
engine itself on. With no user deadline the test is `false` and `hD` says
the spec's is too; with one, the engine's test is rewritten to the spec's. -/
macro "poll_head" : tactic =>
  `(tactic| (unfold rules.TcpConnection.poll
             split
             case' h_1 hu =>
               rw [bind_pair_ok rfl, poll_self hu]
               have hD := user_due_spec r clock
               rw [hu, Option.any_none] at hD
             case' h_2 _ hu =>
               rw [bind_pair_ok rfl, poll_self rfl]
               have hD := user_due_spec r clock
               rw [hu, Option.any_some] at hD
               rw [hD]))

/-- RFC 9293 section 3.8.1: the PENDING state's limit passes. -/
theorem poll_pending_mid (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} (c : TcpSpec.Choice) (mid : Mid W s a t [] [])
    (rcvBound : t.rcvNext + 2 ^ 32 < 2 ^ 63)
    (fires : t.state = .pending ∧ TcpSpec.due t.now t.pendingUntil = true) :
    ∃ s', rules.TcpConnection.poll W.asRef W.asMut W.clone W.services s = ok s' ∧
      Mid W s' a (TcpSpec.poll t c).1 [] (TcpSpec.poll t c).2 := by
  have r := mid.body.tcb
  have clock := mid.body.clock
  obtain ⟨s', h, m⟩ := flush_then_mid W mid rcvBound (.Error .Timeout) .Reset
  refine ⟨s', ?_, ?_⟩
  · poll_head
    all_goals
      simp only [state_is r.state, due_spec W s r clock _ r.pending, bind_ok, fires,
        decide_true, Bool.and_true, ↓reduceIte, state]
      simpa [rules.TcpConnection.fail] using h
  · simp only [TcpSpec.poll, fires, and_self, ↓reduceIte]
    simpa [notice, error] using m

/-- The application's deadline passes. -/
theorem poll_application_mid (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} (c : TcpSpec.Choice) (mid : Mid W s a t [] [])
    (rcvBound : t.rcvNext + 2 ^ 32 < 2 ^ 63)
    (pending : ¬ (t.state = .pending ∧ TcpSpec.due t.now t.pendingUntil = true))
    (fires : TcpSpec.due t.now t.applicationDeadline = true) :
    ∃ s', rules.TcpConnection.poll W.asRef W.asMut W.clone W.services s = ok s' ∧
      Mid W s' a (TcpSpec.poll t c).1 [] (TcpSpec.poll t c).2 := by
  have r := mid.body.tcb
  have clock := mid.body.clock
  obtain ⟨s', h, m⟩ := flush_then_mid W mid rcvBound (.Error .Timeout) .Reset
  refine ⟨s', ?_, ?_⟩
  · poll_head
    all_goals
      simp only [state_is r.state, due_spec W s r clock _ r.pending,
        due_spec W s r clock _ r.application, bind_ok, fires, state, Bool.and_eq_true,
        decide_eq_true_eq, ↓reduceIte]
      simpa [rules.TcpConnection.fail] using h
  · simp only [TcpSpec.poll, pending, fires, ↓reduceIte]
    simpa [notice, error] using m

/-- RFC 9293 section 3.8.3: the user timeout passes once a segment has gone
out that many times (`failureReady`). -/
theorem poll_user_mid (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} (c : TcpSpec.Choice) (mid : Mid W s a t [] [])
    (rcvBound : t.rcvNext + 2 ^ 32 < 2 ^ 63)
    (pending : ¬ (t.state = .pending ∧ TcpSpec.due t.now t.pendingUntil = true))
    (application : TcpSpec.due t.now t.applicationDeadline = false)
    (fires : TcpSpec.failureReady t = true ∧ TcpSpec.due t.now t.userDeadline = true) :
    ∃ s', rules.TcpConnection.poll W.asRef W.asMut W.clone W.services s = ok s' ∧
      Mid W s' a (TcpSpec.poll t c).1 [] (TcpSpec.poll t c).2 := by
  have r := mid.body.tcb
  have clock := mid.body.clock
  obtain ⟨s', h, m⟩ := flush_then_mid W mid rcvBound (.Error .Timeout) .Reset
  refine ⟨s', ?_, ?_⟩
  · poll_head
    all_goals first
      | (rw [fires.2] at hD; cases hD)
      | (simp only [state_is r.state, due_spec W s r clock _ r.pending,
           due_spec W s r clock _ r.application, failure_ready_body W s t mid.body, bind_ok,
           fires, application, state, Bool.and_eq_true, decide_eq_true_eq,
           Bool.false_eq_true, ↓reduceIte]
         simpa [rules.TcpConnection.fail] using h)
  · simp only [TcpSpec.poll, pending, application, fires, and_self, Bool.false_eq_true,
      ↓reduceIte]
    simpa [notice, error] using m

/-- RFC 9293 section 3.10.8: TIME-WAIT's 2 MSL passes. -/
theorem poll_time_wait_mid (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} (c : TcpSpec.Choice) (mid : Mid W s a t [] [])
    (rcvBound : t.rcvNext + 2 ^ 32 < 2 ^ 63)
    (application : TcpSpec.due t.now t.applicationDeadline = false)
    (user : ¬ (TcpSpec.failureReady t = true ∧ TcpSpec.due t.now t.userDeadline = true))
    (fires : t.state = .timeWait ∧ TcpSpec.due t.now t.timeWaitUntil = true) :
    ∃ s', rules.TcpConnection.poll W.asRef W.asMut W.clone W.services s = ok s' ∧
      Mid W s' a (TcpSpec.poll t c).1 [] (TcpSpec.poll t c).2 := by
  have r := mid.body.tcb
  have clock := mid.body.clock
  obtain ⟨s1, h1, m1⟩ := flush_mid W mid rcvBound
  obtain ⟨s2, h2, -, m2⟩ := tell_mid W m1 .Closed (by simp)
  refine ⟨s2, ?_, ?_⟩
  · poll_head
    all_goals
      simp only [state_is r.state, due_spec W s r clock _ r.pending,
        due_spec W s r clock _ r.application, due_spec W s r clock _ r.timeWait,
        failure_ready_body W s t mid.body, bind_ok, fires, application, user, state,
        Bool.and_eq_true, decide_eq_true_eq, reduceCtorEq, false_and, and_self,
        Bool.false_eq_true, Bool.and_false, ↓reduceIte, h1, h2]
  · simp only [TcpSpec.poll, application, user, fires, reduceCtorEq, false_and, and_self,
      Bool.false_eq_true, ↓reduceIte]
    simpa [notice] using m2

/-- RFC 9293 section 3.8.6.3: the delayed ACK falls due, with no
retransmission due. -/
theorem poll_ack_mid (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} (c : TcpSpec.Choice) (mid : Mid W s a t [] [])
    (scale : t.receiveScale ≤ 14)
    (pending : ¬ (t.state = .pending ∧ TcpSpec.due t.now t.pendingUntil = true))
    (application : TcpSpec.due t.now t.applicationDeadline = false)
    (user : ¬ (TcpSpec.failureReady t = true ∧ TcpSpec.due t.now t.userDeadline = true))
    (timeWait : ¬ (t.state = .timeWait ∧ TcpSpec.due t.now t.timeWaitUntil = true))
    (retransmit : ¬ (TcpSpec.due t.now t.retransmitAt = true ∧ t.sndUna < t.sndNext))
    (fires : TcpSpec.due t.now t.ackDue = true) :
    ∃ s', rules.TcpConnection.poll W.asRef W.asMut W.clone W.services s = ok s' ∧
      Mid W s' a (TcpSpec.poll t c).1 [] (TcpSpec.poll t c).2 := by
  have r := mid.body.tcb
  have clock := mid.body.clock
  obtain ⟨s', h, -, m⟩ := emit_acknowledgment_mid W mid scale (by simp)
  refine ⟨s', ?_, ?_⟩
  · poll_head
    all_goals
      simp only [state_is r.state, due_spec W s r clock _ r.pending,
        due_spec W s r clock _ r.application, due_spec W s r clock _ r.timeWait,
        due_spec W s r clock _ r.retransmit, due_spec W s r clock _ r.ackDue,
        failure_ready_body W s t mid.body, flight_spec r, bind_ok, fires, application, user,
        state, Bool.and_eq_true, decide_eq_true_eq, retransmit,
        Bool.false_eq_true, Bool.and_false, ↓reduceIte, h]
      split
      · rename_i hc; exact (pending ⟨of_decide_eq_true hc.1, hc.2⟩).elim
      split
      · rename_i hc; exact (timeWait ⟨of_decide_eq_true hc.1, hc.2⟩).elim
      rfl
  · simp only [TcpSpec.poll, pending, application, user, timeWait, retransmit, fires,
      Bool.false_eq_true, ↓reduceIte]
    simpa using m

#print axioms poll_pending_mid
#print axioms poll_application_mid
#print axioms poll_user_mid
#print axioms poll_time_wait_mid
#print axioms poll_ack_mid

end TcpEngineRefines
