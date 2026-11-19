import TcpEngineRefines.Events.Keeps
import TcpEngineRefines.Timers.SetDeadline
import TcpEngineRefines.Timers.Later

/-! # Entering TIME-WAIT (RFC 9293 sections 3.6 and 3.10.7.4)

`enter_time_wait_mid`: the translated `enter_time_wait` is the spec's
`enterTimeWait` in the middle of an event. TIME-WAIT lasts 2 MSL (MSL two
minutes, section 3.4.2), so the TIME-WAIT row is set 240 seconds from now;
the retransmission, user, persist, override and delayed-ACK deadlines are
cleared. Nothing else changes.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

theorem pending_val : control.PENDING.val = 0 := by unfold control.PENDING; rfl
theorem application_val : control.APPLICATION.val = 1 := by unfold control.APPLICATION; rfl
theorem time_wait_val : control.TIME_WAIT.val = 2 := by unfold control.TIME_WAIT; rfl
theorem retransmit_val : control.RETRANSMIT.val = 3 := by unfold control.RETRANSMIT; rfl
theorem ack_due_val : control.ACK_DUE.val = 4 := by unfold control.ACK_DUE; rfl
theorem probe_val : control.PROBE.val = 5 := by unfold control.PROBE; rfl
theorem override_val : control.OVERRIDE.val = 6 := by unfold control.OVERRIDE; rfl
theorem keep_val : control.KEEP.val = 7 := by unfold control.KEEP; rfl

/-- RFC 9293 section 3.10.7.4: entering TIME-WAIT starts the 2 MSL timer
and turns off every other timer of the connection but the keep-alive,
pending and application rows. It is entered only from a state that holds
sequence space (`st`: FIN-WAIT-2, CLOSING, TIME-WAIT), so the send cursor keeps. -/
theorem enter_time_wait_mid (W : World B S)
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx)
    (st : TcpSpec.holdsSequence t.state = true) :
    ∃ s', rules.Tcp.enter_time_wait W.asRef W.asMut W.clone W.services s = ok s' ∧
      Mid W s' a (TcpSpec.enterTimeWait t) rel fx := by
  have r := mid.body.tcb
  obtain ⟨u, hu, huv⟩ := later_spec s.tcb.now 240000#u64
  obtain ⟨tt1, h1, i1, r1⟩ := set_deadline_spec { s.tcb with state := .TimeWait } r.table
    control.TIME_WAIT (by rw [time_wait_val]; omega) (some u)
  obtain ⟨tt2, h2, i2, r2⟩ := set_deadline_spec { s.tcb with state := .TimeWait, timers := tt1 } i1
    control.RETRANSMIT (by rw [retransmit_val]; omega) none
  obtain ⟨tt3, h3, i3, r3⟩ := set_deadline_spec
    { s.tcb with state := .TimeWait, timers := tt2, user_deadline := none } i2
    control.PROBE (by rw [probe_val]; omega) none
  obtain ⟨tt4, h4, i4, r4⟩ := set_deadline_spec
    { s.tcb with state := .TimeWait, timers := tt3, user_deadline := none } i3
    control.OVERRIDE (by rw [override_val]; omega) none
  obtain ⟨tt5, h5, i5, r5⟩ := set_deadline_spec
    { s.tcb with state := .TimeWait, timers := tt4, user_deadline := none } i4
    control.ACK_DUE (by rw [ack_due_val]; omega) none
  have rows : ∀ n, TimersProofs.specDeadline tt5 n =
      if n = 2 then some u.val else if n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 then none
      else row s.tcb n := by
    intro n
    simp only [r5, r4, r3, r2, r1, time_wait_val, retransmit_val, probe_val, override_val,
      ack_due_val, Option.map_some, Option.map_none, row]
    rcases (show n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨
        (n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 4 ∧ n ≠ 5 ∧ n ≠ 6) by omega) with h | h | h | h | h | ⟨a2, a3, a4, a5, a6⟩
    all_goals first
      | (subst h; rfl)
      | simp only [a2, a3, a4, a5, a6, ↓reduceIte, or_self]
  have now : s.tcb.now.val = t.now := r.now
  have r' : TcbRel { s.tcb with state := .TimeWait, timers := tt5, user_deadline := none }
      (TcpSpec.enterTimeWait t) :=
    { r with
      state := rfl
      userDeadline := rfl
      table := i5
      pending := by
        have h := r.pending
        unfold storedRow row at h ⊢
        rw [pending_val] at h ⊢
        rw [rows]; exact h
      application := by
        have h := r.application
        unfold storedRow row at h ⊢
        rw [application_val] at h ⊢
        rw [rows]; exact h
      timeWait := by
        unfold storedRow row
        rw [time_wait_val, rows]
        simp [huv, TcpSpec.enterTimeWait, TcpSpec.seconds, now]
      retransmit := by
        unfold storedRow row; rw [retransmit_val, rows]; rfl
      ackDue := by
        unfold storedRow row; rw [ack_due_val, rows]; rfl
      probe := by
        unfold storedRow row; rw [probe_val, rows]; rfl
      override := by
        unfold storedRow row; rw [override_val, rows]; rfl
      keep := by
        have h := r.keep
        unfold storedRow row at h ⊢
        rw [keep_val] at h ⊢
        rw [rows]; exact h
      rtt := r.rtt.leave (by simp [TcpSpec.enterTimeWait]) }
  have k : Keeps t (TcpSpec.enterTimeWait t) := by constructor <;> rfl
  refine ⟨_, ?_, mid_tcb mid r' k (SendShape.keep k (by rw [st]; rfl))⟩
  unfold rules.Tcp.enter_time_wait
  simp only [hu, h1, h2, h3, h4, h5, bind_ok]

#print axioms enter_time_wait_mid

end TcpEngineRefines
