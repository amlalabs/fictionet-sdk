import TcpLayer.Effect.Alive.ZwpAcked
import TcpLayer.Effect.Arrive.TakeWindow
import TcpLayer.Lemmas.Timers.Waited

/-! # What a step that takes the window does to the persist timer

It moves the timer as `start_wait` does (`PersistWaited`), but for one case: the window is closed with nothing
unacknowledged, and one of the two is new. Then a timer set before has stopped, and it runs anew for what waits
(RFC 9293 section 3.8.6.1). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopInv

variable {B E : Type} {before after : conn.Conn B E}

/-- From `before` to `after` the persist timer moves as `start_wait` moves it, or the window is closed with
nothing unacknowledged, and the timer runs out after the clock of `after`. -/
def PersistTaken (before after : conn.Conn B E) : Prop :=
  PersistWaited before after ∨
    ((after.send.window = 0#u64 ∧ after.send.max = after.send.una) ∧
      (1 ≤ after.rtt.rto.val → min (after.now.val + 1) seq.FAR.val ≤ after.timers.persist.val))

namespace PersistTaken

/-- The last steps of `take_window`. -/
theorem of_closed {una ack : U64} {taken : conn.Conn B E} (persist : before.timers.persist = taken.timers.persist) :
    PersistTaken before (TcpEffect.waitedRow (TcpEffect.closedSince una ack before taken)) := by
  have wait := PersistWaited.of_waited (TcpEffect.closedSince una ack before taken)
  by_cases closed : TcpEffect.WindowClosed una ack before taken
  · refine .inr ⟨closed.2, fun rto => ?_⟩
    rcases wait with same | ⟨-, later, -⟩
    · have far : (TcpEffect.closedSince una ack before taken).timers.persist = seq.FAR := by
        unfold TcpEffect.closedSince
        rw [ite_eq_left closed]
      rw [same, far]
      exact Nat.min_le_right _ _
    · exact later rto
  · rw [TcpEffect.closedSince_of_not closed] at wait ⊢
    exact .inl (wait.frame persist rfl rfl rfl rfl rfl rfl)

/-- The fields the relation reads, unchanged on either side. -/
theorem frame {before' after' : conn.Conn B E} (taken : PersistTaken before after)
    (persist : before'.timers.persist = before.timers.persist)
    (persist' : after'.timers.persist = after.timers.persist)
    (window : after'.send.window = after.send.window)
    (rto : after'.rtt.rto = after.rtt.rto) (now : after'.now = after.now) (max_ : after'.send.max = after.send.max)
    (una : after'.send.una = after.send.una) (iss : after'.send.iss = after.send.iss) :
    PersistTaken before' after' := by
  refine taken.imp (·.frame persist persist' rto now max_ una iss) fun closed => ?_
  rw [persist', rto, now, window, max_, una]
  exact closed

/-- The floor of the persist timer (`NotBeforeInv.persist_floor`). -/
theorem floor (taken : PersistTaken before after) (now : before.now.val ≤ after.now.val) (rto : 1 ≤ after.rtt.rto.val)
    (floor : before.timers.persist ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ before.now.val ∧ min (t_arm + 1) seq.FAR.val ≤ before.timers.persist.val)
    (armed : after.timers.persist ≠ seq.FAR) :
    ∃ t_arm, t_arm ≤ after.now.val ∧ min (t_arm + 1) seq.FAR.val ≤ after.timers.persist.val :=
  taken.elim (·.floor now rto floor armed) fun closed => ⟨_, Nat.le_refl _, closed.2 rto⟩

/-- A time before the persist timer and not past the row's clock stays before it. -/
theorem later (taken : PersistTaken before after) {clock : Nat} (ahead : clock < before.timers.persist.val)
    (now : clock ≤ after.now.val) (rto : 1 ≤ after.rtt.rto.val) : clock < after.timers.persist.val :=
  taken.elim (·.later ahead now rto) fun closed =>
    Nat.lt_of_lt_of_le (Nat.lt_min.mpr ⟨Nat.lt_succ_of_le now, Nat.lt_of_lt_of_le ahead PersistWaited.persist_le_far⟩) (closed.2 rto)

end PersistTaken

/-- From `before` to `after` no timer moves but the persist timer, as `PersistTaken` says. -/
structure TimersTaken (before after : conn.Conn B E) : Prop extends OnlyPersist before after where
  persist : PersistTaken before after

/-- The last steps of `take_window`, on a row whose timers are those of `before`. -/
theorem TimersTaken.of_closed {una ack : U64} {taken : conn.Conn B E} (timers : before.timers = taken.timers) :
    TimersTaken before (TcpEffect.waitedRow (TcpEffect.closedSince una ack before taken)) := by
  refine ⟨?_, .of_closed (congrArg (·.persist) timers)⟩
  have wait := (TimersWaited.of_waited (TcpEffect.closedSince una ack before taken)).toOnlyPersist
  by_cases closed : TcpEffect.WindowClosed una ack before taken
  · have stopped : (TcpEffect.closedSince una ack before taken).timers = TcpEffect.persistAt taken.timers seq.FAR :=
      ite_eq_left closed
    constructor
    · rw [wait.others, stopped, timers]
    · exact .inr (wait.settled.elim (fun same => by rw [same, stopped]; rfl) id)
  · rw [TcpEffect.closedSince_of_not closed] at wait ⊢
    exact wait.frame timers rfl

/-- The fields the relation reads, unchanged on either side. -/
theorem TimersTaken.frame {before' after' : conn.Conn B E} (taken : TimersTaken before after)
    (timers : before'.timers = before.timers) (timers' : after'.timers = after.timers)
    (window : after'.send.window = after.send.window)
    (rto : after'.rtt.rto = after.rtt.rto) (now : after'.now = after.now) (max_ : after'.send.max = after.send.max)
    (una : after'.send.una = after.send.una) (iss : after'.send.iss = after.send.iss) :
    TimersTaken before' after' :=
  ⟨taken.toOnlyPersist.frame timers timers',
    taken.persist.frame (by rw [timers]) (by rw [timers']) window rto now max_ una iss⟩

theorem TimersTaken.of_eq (same : after.timers = before.timers) : TimersTaken before after :=
  ⟨⟨by rw [same], .inl same⟩, .inl (.of_eq (by rw [same]))⟩

/-- What an acknowledgment does to the persist timer: the window it brings moves it as `PersistTaken` says, or the
probes end with the window open. Then the timer stops, or what waited behind an owed probe goes at once. -/
def PersistAcked (before after : conn.Conn B E) : Prop :=
  PersistTaken before after ∨ after.timers.persist = seq.FAR ∨
    (before.retrans.probe_owed ≠ .No ∧ after.timers.persist = after.now)

/-- The fields the relation reads, unchanged on either side. -/
theorem PersistAcked.frame {before' after' : conn.Conn B E} (acked : PersistAcked before after)
    (persist : before'.timers.persist = before.timers.persist)
    (owed : before'.retrans.probe_owed = before.retrans.probe_owed)
    (persist' : after'.timers.persist = after.timers.persist)
    (window : after'.send.window = after.send.window)
    (rto : after'.rtt.rto = after.rtt.rto) (now : after'.now = after.now) (max_ : after'.send.max = after.send.max)
    (una : after'.send.una = after.send.una) (iss : after'.send.iss = after.send.iss) :
    PersistAcked before' after' := by
  refine acked.imp (·.frame persist persist' window rto now max_ una iss) ?_
  rw [persist', owed, now]
  exact id

/-- The floor of the persist timer (`NotBeforeInv.persist_floor`). A probe is owed only after its timer ran out
(`late`). -/
theorem PersistAcked.floor (acked : PersistAcked before after) (now : before.now.val ≤ after.now.val)
    (rto : 1 ≤ after.rtt.rto.val) (late : before.retrans.probe_owed ≠ .No → 0 < before.now.val)
    (floor : before.timers.persist ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ before.now.val ∧ min (t_arm + 1) seq.FAR.val ≤ before.timers.persist.val)
    (armed : after.timers.persist ≠ seq.FAR) :
    ∃ t_arm, t_arm ≤ after.now.val ∧ min (t_arm + 1) seq.FAR.val ≤ after.timers.persist.val := by
  rcases acked with taken | off | ⟨owed, at_⟩
  · exact taken.floor now rto floor armed
  · exact absurd off armed
  · exact ⟨0, Nat.zero_le _, (Nat.min_le_left _ _).trans (at_ ▸ (late owed).trans_le now)⟩

/-- From `before` to `after` no timer moves but the persist timer, as `PersistAcked` says. -/
structure TimersAcked (before after : conn.Conn B E) : Prop extends OnlyPersist before after where
  persist : PersistAcked before after

/-- The answer of a window probe, after the window was taken. -/
theorem TimersTaken.acked {row : conn.Conn B E} (taken : TimersTaken before row)
    (owed : row.retrans.probe_owed = before.retrans.probe_owed) :
    TimersAcked before (TcpEffect.zwpAckedAfterSyn row) := by
  by_cases opened : row.incarnation.send.window > 0#u64
  · have moved : (TcpEffect.zwpAckedAfterSyn row).timers =
        { row.timers with
          persist := TcpEffect.persistOpened row
          wake := TcpEffect.wakeOf { row.timers with persist := TcpEffect.persistOpened row } } := ite_eq_left opened
    refine ⟨⟨by rw [moved, taken.others], .inr (by rw [moved]; rfl)⟩, ?_⟩
    have persist : (TcpEffect.zwpAckedAfterSyn row).timers.persist = TcpEffect.persistOpened row :=
      congrArg conn.Timers.persist moved
    unfold TcpEffect.persistOpened at persist
    cases is_ : row.incarnation.retrans.probe_owed with
    | No =>
      rw [is_] at persist
      dsimp only at persist
      split at persist
      · exact .inr (.inl persist)
      · exact .inl (taken.persist.frame rfl persist rfl rfl rfl rfl rfl rfl)
    | Owed | Next =>
      rw [is_] at persist
      exact .inr (.inr ⟨fun none_ => (nomatch is_.symm.trans (owed.trans none_)), persist⟩)
  · have same : (TcpEffect.zwpAckedAfterSyn row).timers = row.timers := ite_eq_right opened
    exact ⟨taken.toOnlyPersist.frame rfl same,
      .inl (taken.persist.frame rfl (congrArg conn.Timers.persist same) rfl rfl rfl rfl rfl rfl)⟩

end TcpLayerTopInv
