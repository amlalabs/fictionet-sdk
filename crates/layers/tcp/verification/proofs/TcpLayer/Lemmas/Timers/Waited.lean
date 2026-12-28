import TcpLayer.Effect.Output.StartWait
import TcpLayer.Effect.Output.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Inv.TopInv.OfFrame

/-! # A step that starts the persist timer, and no other

`start_wait` moves the persist timer to an earlier time and settles the wake time. `PersistWaited before after`
says that a step moved the persist timer no more than that; `TimersWaited before after` says it of all the timers.
The invariant's clauses on the timers go from the row `before` to the row `after` through them. A step that moves
no timer is one of these (`of_eq`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopInv

variable {B E : Type}

/-- From `before` to `after` the persist timer stays, or comes forward, on a row whose SYN is acknowledged and
with nothing outstanding, to a time after the clock of `after`. -/
def PersistWaited (before after : conn.Conn B E) : Prop :=
  after.timers.persist = before.timers.persist ∨
    (after.timers.persist.val < before.timers.persist.val ∧
      (1 ≤ after.rtt.rto.val → min (after.now.val + 1) seq.FAR.val ≤ after.timers.persist.val) ∧
      after.send.max = after.send.una ∧ after.send.iss.val < after.send.una.val)

namespace PersistWaited

variable {before after : conn.Conn B E}

theorem of_eq (same : after.timers.persist = before.timers.persist) : PersistWaited before after := .inl same

/-- `start_wait`. -/
theorem of_waited (row : conn.Conn B E) : PersistWaited row (TcpEffect.waitedRow row) := by
  unfold PersistWaited
  dsimp only [TcpEffect.waitedRow, conn.Conn.timers, conn.Conn.send, conn.Conn.rtt]
  rcases TcpEffect.waitTimers_cases row with same | ⟨settled, acked, sooner, moved⟩
  · exact .inl (by rw [same])
  rw [moved]
  refine .inr ⟨sooner, fun some_ => ?_, settled, acked⟩
  have far := seq.FAR_val
  have top : U64.max = 18446744073709551615 := by simp [U64.max_def, U64.numBits]
  have delay : 1 ≤ (TcpEffect.persistMsOf row (TcpEffect.rtoMs row)).val := by
    have rto := TcpEffect.rtoMs_val row
    have override := output.SWS_OVERRIDE_MS_val
    unfold TcpEffect.persistMsOf
    split <;> omega
  dsimp only [TcpEffect.persistFrom]
  rw [Library.u64_saturating_add_val]
  omega

/-- The fields the relation reads, unchanged on either side. -/
theorem frame {before' after' : conn.Conn B E} (waited : PersistWaited before after)
    (persist : before'.timers.persist = before.timers.persist)
    (persist' : after'.timers.persist = after.timers.persist)
    (rto : after'.rtt.rto = after.rtt.rto) (now : after'.now = after.now) (max_ : after'.send.max = after.send.max)
    (una : after'.send.una = after.send.una) (iss : after'.send.iss = after.send.iss) :
    PersistWaited before' after' := by
  unfold PersistWaited
  rw [persist, persist', rto, now, max_, una, iss]
  exact waited

/-- The persist timer comes no later. -/
theorem le (waited : PersistWaited before after) : after.timers.persist.val ≤ before.timers.persist.val :=
  waited.elim (fun same => Nat.le_of_eq (congrArg UScalar.val same)) fun sooner => Nat.le_of_lt sooner.1

/-- An armed persist timer stays armed. -/
theorem armed (waited : PersistWaited before after) (armed : before.timers.persist ≠ seq.FAR) :
    after.timers.persist ≠ seq.FAR := by
  rcases waited with same | ⟨sooner, -⟩
  · exact fun far => armed (same.symm.trans far)
  · intro far
    have := seq.FAR_val
    have top : before.timers.persist.val ≤ U64.max := by scalar_tac
    have : after.timers.persist.val = seq.FAR.val := congrArg UScalar.val far
    scalar_tac

/-- While our SYN is not acknowledged the persist timer stays as it is. -/
theorem of_syn (waited : PersistWaited before after) (syn : after.send.una = after.send.iss) :
    after.timers.persist = before.timers.persist := by
  rcases waited with same | ⟨-, -, -, acked⟩
  · exact same
  · have same : after.send.una.val = after.send.iss.val := congrArg UScalar.val syn
    omega

/-- With octets outstanding the persist timer stays as it is. -/
theorem of_outstanding (waited : PersistWaited before after) (out : after.send.max ≠ after.send.una) :
    after.timers.persist = before.timers.persist :=
  waited.resolve_right fun moved => out moved.2.2.1

/-- The floor of the persist timer (`NotBeforeInv.persist_floor`). -/
theorem floor (waited : PersistWaited before after) (now : before.now.val ≤ after.now.val)
    (rto : 1 ≤ after.rtt.rto.val)
    (floor : before.timers.persist ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ before.now.val ∧ min (t_arm + 1) seq.FAR.val ≤ before.timers.persist.val)
    (armed : after.timers.persist ≠ seq.FAR) :
    ∃ t_arm, t_arm ≤ after.now.val ∧ min (t_arm + 1) seq.FAR.val ≤ after.timers.persist.val := by
  rcases waited with persist | ⟨-, later, -⟩
  · rw [persist] at armed ⊢
    obtain ⟨t_arm, at_, le⟩ := floor armed
    exact ⟨t_arm, at_.trans now, le⟩
  · exact ⟨_, Nat.le_refl _, later rto⟩

theorem persist_le_far : before.timers.persist.val ≤ seq.FAR.val := by
  rw [seq.FAR_val_max]
  scalar_tac

/-- A timer that started runs out after the clock. -/
theorem past (waited : PersistWaited before after) {at_ : U64} (le : at_.val ≤ after.now.val)
    (runs : at_.val < seq.FAR.val) (rto : 1 ≤ after.rtt.rto.val) :
    after.timers.persist = before.timers.persist ∨ at_.val < after.timers.persist.val :=
  waited.imp_right fun starts => by have := starts.2.1 rto; omega

/-- A time before the persist timer and not past the row's clock stays before it. -/
theorem later (waited : PersistWaited before after) {clock : Nat} (ahead : clock < before.timers.persist.val)
    (now : clock ≤ after.now.val) (rto : 1 ≤ after.rtt.rto.val) : clock < after.timers.persist.val := by
  rcases waited with same | ⟨-, later, -⟩
  · rw [same]; exact ahead
  · exact Nat.lt_of_lt_of_le
      (Nat.lt_min.mpr ⟨Nat.lt_succ_of_le now, Nat.lt_of_lt_of_le ahead persist_le_far⟩) (later rto)

end PersistWaited

/-- `wait_from` starts the persist timer only for what waits with nothing in flight (`NotBeforeInv.persist_at_una`). -/
theorem PersistWake.waitedFrom {clock : U64} {row : conn.Conn B E} (wake : PersistWake clock row) (since : U64) :
    PersistWake clock (TcpEffect.waitedFrom row since) := by
  rcases TcpEffect.waitTimersFrom_cases row since with same | ⟨idle, -, -, -, waits, -⟩
  · exact wake.of_frame (congrArg (·.persist) same)
  · exact fun _ => .inl ⟨idle, (TcpLayerTopTimersWaits.waitsWith_iff (TcpEffect.unsent_val row)).mp waits⟩

/-- `start_wait`. -/
theorem PersistWake.waited {clock : U64} {row : conn.Conn B E} (wake : PersistWake clock row) :
    PersistWake clock (TcpEffect.waitedRow row) := by
  unfold TcpEffect.waitedRow TcpEffect.waitTimers
  split
  · exact wake.waitedFrom row.now
  · exact wake

/-- From `before` to `after` no timer moves but the persist timer, and the wake time is settled again when it did. -/
structure OnlyPersist (before after : conn.Conn B E) : Prop where
  others : after.timers = { before.timers with persist := after.timers.persist, wake := after.timers.wake }
  settled : after.timers = before.timers ∨ after.timers.wake = TcpEffect.wakeOf after.timers

namespace OnlyPersist

variable {before after : conn.Conn B E}

theorem frame {before' after' : conn.Conn B E} (alone : OnlyPersist before after)
    (timers : before'.timers = before.timers) (timers' : after'.timers = after.timers) : OnlyPersist before' after' := by
  constructor
  · rw [timers, timers']; exact alone.others
  · rw [timers, timers']; exact alone.settled

theorem retransmit (alone : OnlyPersist before after) :
    after.timers.retransmit = before.timers.retransmit := congrArg (·.retransmit) alone.others
theorem ack (alone : OnlyPersist before after) : after.timers.ack = before.timers.ack :=
  congrArg (·.ack) alone.others
theorem time_wait (alone : OnlyPersist before after) : after.timers.time_wait = before.timers.time_wait :=
  congrArg (·.time_wait) alone.others
theorem idle (alone : OnlyPersist before after) : after.timers.idle = before.timers.idle :=
  congrArg (·.idle) alone.others

/-- The wake time is the earliest timer (`NotBeforeInv.timers_wake_eq`). -/
theorem wake_eq (alone : OnlyPersist before after)
    (wake : before.timers.wake.val = min before.timers.retransmit.val (min before.timers.ack.val
      (min before.timers.time_wait.val (min before.timers.persist.val before.timers.idle.val)))) :
    after.timers.wake.val = min after.timers.retransmit.val (min after.timers.ack.val
      (min after.timers.time_wait.val (min after.timers.persist.val after.timers.idle.val))) := by
  rcases alone.settled with same | settled
  · rw [same]
    exact wake
  · exact (congrArg UScalar.val settled).trans (TcpEffect.wakeOf_val _)

end OnlyPersist

/-- From `before` to `after` no timer moves but the persist timer, as `PersistWaited` says. -/
structure TimersWaited (before after : conn.Conn B E) : Prop extends OnlyPersist before after where
  persist : PersistWaited before after

namespace TimersWaited

variable {before after : conn.Conn B E}

theorem of_eq (same : after.timers = before.timers) : TimersWaited before after :=
  ⟨⟨by rw [same], .inl same⟩, .of_eq (by rw [same])⟩

/-- `start_wait`. -/
theorem of_waited (row : conn.Conn B E) : TimersWaited row (TcpEffect.waitedRow row) := by
  rcases TcpEffect.waitTimers_cases row with same | ⟨-, -, -, moved⟩
  · exact .of_eq same
  · have timers : (TcpEffect.waitedRow row).timers = _ := moved
    exact ⟨⟨by rw [timers], .inr (by rw [timers]; rfl)⟩, .of_waited row⟩

/-- The fields the relation reads, unchanged on either side. -/
theorem frame {before' after' : conn.Conn B E} (waited : TimersWaited before after)
    (timers : before'.timers = before.timers) (timers' : after'.timers = after.timers)
    (rto : after'.rtt.rto = after.rtt.rto) (now : after'.now = after.now) (max_ : after'.send.max = after.send.max)
    (una : after'.send.una = after.send.una) (iss : after'.send.iss = after.send.iss) :
    TimersWaited before' after' :=
  ⟨waited.toOnlyPersist.frame timers timers',
    waited.persist.frame (by rw [timers]) (by rw [timers']) rto now max_ una iss⟩

end TimersWaited

/-- While our SYN is not acknowledged nothing starts to wait. -/
theorem waitedRow_syn {row : conn.Conn B E} (syn : row.send.una = row.send.iss) : TcpEffect.waitedRow row = row := by
  have same : TcpEffect.waitTimers row = row.incarnation.timers :=
    (TcpEffect.waitTimers_cases row).resolve_right fun moved =>
      absurd (congrArg UScalar.val syn) (Nat.ne_of_gt moved.2.1)
  unfold TcpEffect.waitedRow
  rw [same]

end TcpLayerTopInv
