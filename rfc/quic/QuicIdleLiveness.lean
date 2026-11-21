import QuicMachines

/-!
# The idle timeout closes the connection (RFC 9000 10.1)

RFC 9000 10.1 promises that a connection that stays idle is closed: "the
connection is silently closed and its state is discarded when it remains
idle for longer than" the idle timeout. The spec states that as
`Connection.IdleClosedOk`, with the silent transition
`Connection.CloseStep.idleTimeout`.

A timed run of one endpoint is its connection state `st i`, the time `time i`
and the time of the last restart of its idle timer `last i` at each instant.
The fairness RFC 10.1 assumes is that time passes (every time is eventually
exceeded); a connection that stays idle is one whose timer is not restarted
again (10.1: restarts come from received packets and from ack-eliciting
packets it sends).

* `idle_closes`: with an idle timeout, in every run that meets the rule,
  where time passes and the idle timer stops being restarted, the
  connection is eventually not open.
* `idle_discards`: if the run is also a run of the close machine
  (`Connection.CloseStep`) whose closing and draining timers fire, the
  connection state is eventually discarded.
* `stay_open_fails`: an endpoint that keeps an idle connection open forever
  breaks the rule.
* `example_discards`: a run that meets every premise.
-/

namespace QuicSpec.IdleLiveness

open QuicSpec QuicSpec.Connection QuicSpec.Machines

/-- 10.1: every instant of the run meets the idle rule. -/
def IdleRun (period : Option Rat) (st : Nat → CloseState) (time last : Nat → Rat) : Prop :=
  ∀ i, IdleClosedOk period (last i) (time i) (st i)

/-- Time passes: every time is exceeded at some later instant. -/
def TimePasses (time : Nat → Rat) : Prop := ∀ (T : Rat) (i : Nat), ∃ j, i ≤ j ∧ T < time j

/-- The connection stays idle from instant `n` on: its idle timer is not
restarted again. -/
def StaysIdle (last : Nat → Rat) (n : Nat) : Prop := ∀ j, n ≤ j → last j = last n

/-- RFC 9000 10.1: with an idle timeout, a connection that stays idle while
time passes is eventually not open. -/
theorem idle_closes {period : Option Rat} {p : Rat} (hp : period = some p) {st : Nat → CloseState}
    {time last : Nat → Rat} (rule : IdleRun period st time last) (passes : TimePasses time) {n : Nat}
    (idle : StaysIdle last n) : ∃ j, n ≤ j ∧ st j ≠ .open := by
  obtain ⟨j, nj, late⟩ := passes (last n + p) n
  refine ⟨j, nj, rule j ⟨p, hp, ?_⟩⟩
  rw [idle j nj]
  exact late

/-- RFC 9000 10.1 and 10.2: if the run is also a run of the close machine
whose closing and draining timers fire, the connection state is
eventually discarded. -/
theorem idle_discards {period : Option Rat} {p : Rat} (hp : period = some p) {st : Nat → CloseState}
    {ev : Nat → Option CloseEvent} {time last : Nat → Rat} (rule : IdleRun period st time last)
    (passes : TimePasses time) {n : Nat} (idle : StaysIdle last n) (run : Run Close.Step st ev)
    (fair : Close.Fair st ev) : ∃ k, st k = .discarded := by
  obtain ⟨j, -, closed⟩ := idle_closes hp rule passes idle
  exact Close.finishes run fair closed

/-- RFC 9000 10.1: doing nothing, keeping an idle connection open while time
passes, breaks the rule. -/
theorem stay_open_fails {p : Rat} {time last : Nat → Rat} (passes : TimePasses time) {n : Nat}
    (idle : StaysIdle last n) : ¬ IdleRun (some p) (fun _ => .open) time last := by
  intro rule
  obtain ⟨j, -, closed⟩ := idle_closes rfl rule passes idle
  exact closed rfl

/-! ## A run that meets every premise -/

/-- An endpoint with a 10 ms idle timeout whose timer was last restarted at
0 ms; at each millisecond instant it is open until 10 ms and then closes
silently. The idle timer is read for the step from 10 ms to 11 ms at 11 ms,
when the idle timeout has passed. -/
def exampleStates (i : Nat) : CloseState := if i ≤ 10 then .open else .discarded

def exampleEvents (i : Nat) : Option CloseEvent :=
  if i = 10 then some (.idle (some 10) 0 11) else none

def exampleTime (i : Nat) : Rat := i

theorem example_rule : IdleRun (some 10) exampleStates exampleTime (fun _ => 0) := by
  intro i ⟨p, hp, lt⟩
  simp only [Option.some.injEq] at hp
  subst hp
  simp only [exampleTime, zero_add] at lt
  have : 10 < i := by exact_mod_cast lt
  simp [exampleStates, show ¬ i ≤ 10 by omega]

theorem example_passes : TimePasses exampleTime := by
  intro T i
  have hm : T < ((T.ceil.toNat + 1 : Nat) : Rat) := by
    have h1 : T ≤ (T.ceil : Rat) := Rat.le_ceil
    have h2 : (T.ceil : Rat) ≤ ((T.ceil.toNat : Int) : Rat) := by exact_mod_cast Int.self_le_toNat T.ceil
    have h3 : ((T.ceil.toNat : Int) : Rat) = ((T.ceil.toNat : Nat) : Rat) := by norm_cast
    push_cast
    linarith
  generalize T.ceil.toNat + 1 = m at hm
  refine ⟨max i m, le_max_left _ _, ?_⟩
  simp only [exampleTime]
  exact lt_of_lt_of_le hm (by exact_mod_cast le_max_right i m)

theorem example_run : Run Close.Step exampleStates exampleEvents := by
  intro i
  by_cases h : i = 10
  · subst h
    exact CloseStep.idleTimeout ⟨10, rfl, by norm_num⟩
  · simp only [exampleEvents, h, ite_false]
    simp only [exampleStates]
    by_cases hi : i < 10
    · simp [show i + 1 ≤ 10 by omega, show i ≤ 10 by omega]
    · simp [show ¬ i + 1 ≤ 10 by omega, show ¬ i ≤ 10 by omega]

theorem example_fair : Close.Fair exampleStates exampleEvents := by
  intro i h
  unfold exampleStates at h
  split at h <;> simp at h

/-- The premises of `idle_discards` can hold, and the connection is
discarded at 11 ms. -/
theorem example_discards : ∃ k, exampleStates k = .discarded :=
  idle_discards rfl example_rule example_passes (n := 0) (fun _ _ => rfl) example_run example_fair

#print axioms idle_closes
#print axioms idle_discards
#print axioms stay_open_fails
#print axioms example_discards

end QuicSpec.IdleLiveness
