import TcpLayer.Lemmas.Timers.RowTimers
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound

/-! # What clearing the deferral marks does to a row's timers

`walkRow` takes the mark off a row put off by the layer below, which arms
the idle timer of a listener's half-open connection again
(`TcpEffect.putOff`). `RowTimers.walkRow`: the row keeps what the invariant
says of its idle timers. `walkRow_timers`: outside SYN-RECEIVED no timer
changes. `walkRow_idle_le`: no idle timer comes forward. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec.HostForm
open TcpLayerTopInv
open TcpLayerTopTimersDeferred (clrRow walkRow)

set_option autoImplicit false

namespace TcpLayerRowTimers

variable {B E : Type}

/-- What `put_off` and `owes` keep, the walk keeps. -/
theorem walkRow_keeps {P : conn.Conn B E → Prop} (b : Bool) {row : conn.Conn B E} (h : P row)
    (cleared : P { TcpEffect.putOff false row with owes := true }) : P (walkRow b row) := by
  unfold walkRow clrRow
  split
  · split
    · exact cleared
    · exact h
  · exact h

theorem RowTimers.walkRow (b : Bool) {row : conn.Conn B E} (h : RowTimers row) (inputs : TimerInputs row) :
    RowTimers (walkRow b row) :=
  walkRow_keeps b h ((h.putOff false inputs).owes true)

theorem walkRow_timers (b : Bool) {row : conn.Conn B E} (h : row.incarnation.state ≠ .SynReceived) :
    (walkRow b row).incarnation.timers = row.incarnation.timers :=
  walkRow_keeps (P := fun after => after.incarnation.timers = row.incarnation.timers) b rfl (putOff_timers false h)

theorem walkRow_idle_le (b : Bool) {row : conn.Conn B E}
    (iss : HasFourTuple row.incarnation.state → row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (cached : row.incarnation.idle = .On →
      row.incarnation.timers.idle.val = min (keepAliveDeadline row) (userTimeoutDeadline row)) :
    row.incarnation.timers.idle.val ≤ (walkRow b row).incarnation.timers.idle.val :=
  walkRow_keeps (P := fun after => row.incarnation.timers.idle.val ≤ after.incarnation.timers.idle.val) b
    (le_refl _) (putOff_idle_clear iss cached)

end TcpLayerRowTimers
