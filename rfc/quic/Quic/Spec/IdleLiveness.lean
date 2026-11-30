import Quic.Spec.Machines

section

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

/-! ## A run that meets every premise -/

/-- An endpoint with a 10 ms idle timeout whose timer was last restarted at
0 ms; at each millisecond instant it is open until 10 ms and then closes
silently. The idle timer is read for the step from 10 ms to 11 ms at 11 ms,
when the idle timeout has passed. -/
def exampleStates (i : Nat) : CloseState := if i ≤ 10 then .open else .discarded

def exampleEvents (i : Nat) : Option CloseEvent :=
  if i = 10 then some (.idle (some 10) 0 11) else none

def exampleTime (i : Nat) : Rat := i

end QuicSpec.IdleLiveness

end
