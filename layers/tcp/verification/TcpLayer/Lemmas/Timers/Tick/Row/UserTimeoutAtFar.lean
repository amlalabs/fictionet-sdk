import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Effect.Alive.IdleDue

/-! # The user timeout at the end of time, as `idle_due` tests it and as the proofs read it

`idle_due` tests the end-of-time user timeout with the gap `seq.sub0` computed
(`TcpEffect.UserTimeoutAtFar`); the RFC proofs read it as `idleUtAtFar`, with the
gap written as a subtraction. `userTimeoutAtFar_iff` says they are the same
condition; it is the one proof that reads `idleUtAtFar` in order.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopTimersTickRow

/-- The states `idle_due` treats as connections are those with a four-tuple, TIME-WAIT
aside. -/
theorem inactive_eq_false_iff (st : conn.State) :
    TcpEffect.inactive st = false ↔ HasFourTuple st ∧ st ≠ conn.State.TimeWait := by
  cases st <;> simp [TcpEffect.inactive, HasFourTuple]

theorem userTimeoutAtFar_iff {B E : Type} (row : conn.Conn B E) (now gap : U64)
    (gapVal : gap.val = now.val - row.incarnation.outstanding_since.val) :
    TcpEffect.UserTimeoutAtFar row now gap ↔ idleUtAtFar row now := by
  unfold idleUtAtFar
  constructor
  · intro far
    have active := (inactive_eq_false_iff _).mp far.active
    exact ⟨far.at_far, far.timeout_on, active.1, active.2, far.not_answered,
      far.not_half_open_first, far.outstanding, gapVal ▸ far.waited⟩
  · intro ⟨atFar, on, fourTuple, notTw, notAnswered, notFirst, outstanding, waited⟩
    exact { at_far := atFar, timeout_on := on,
            active := (inactive_eq_false_iff _).mpr ⟨fourTuple, notTw⟩,
            not_answered := notAnswered, not_half_open_first := notFirst,
            outstanding := outstanding, waited := gapVal ▸ waited }

end TcpLayerTopTimersTickRow
