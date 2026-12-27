import TcpLayer.Effect.Arrive.EceHoldStart

/-! # The hold after an ACK of new data

`accept_ack` runs `handle_ece`, which may react to an ECN-Echo, then the advance, then
`startEceHold`. Together the three set the end of a hold and the retransmission timer as if the RTO
after the ACK's sample had been known from the start (RFC 3168 section 6.1.2, RFC 6298 section 5). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect

set_option autoImplicit false

namespace TcpLayerTopDataGeneralGoAdvEcn

variable {B E : Type} {before : conn.EcnState} {eceBlock : Bool} {echo advanced : conn.Conn B E}
  {part full : Prop}

/-- The timer and the hold after the three steps. `echo` is the row after `handle_ece`, `advanced` the
one after the advance; `part` says data is still in flight, `full` that none is. -/
theorem advance_hold (ecn : advanced.incarnation.ecn = echo.incarnation.ecn)
    (partial_ : part → advanced.incarnation.timers.retransmit = holdEndFrom echo.incarnation.ecn (rtoFromNow advanced))
    (whole : full → echo.incarnation.ecn.timer_hold = true →
      advanced.incarnation.timers.retransmit = echo.incarnation.ecn.hold_end)
    (react : (eceBlock = true ∧ echo.incarnation.ecn.reduced_until ≠ before.reduced_until) ∨
      echo.incarnation.ecn = before)
    (stays : before.timer_hold = true → echo.incarnation.ecn.timer_hold = true) :
    let row := startEceHold before eceBlock advanced
    (part → row.incarnation.timers.retransmit = holdEndFrom before (rtoFromNow advanced)) ∧
    (full → echo.incarnation.ecn.timer_hold = true → row.incarnation.timers.retransmit = row.incarnation.ecn.hold_end) ∧
    (echo.incarnation.ecn.reduced_until ≠ before.reduced_until → echo.incarnation.ecn.timer_hold = true →
      row.incarnation.ecn.hold_end = holdEndFrom before (rtoFromNow advanced)) ∧
    (echo.incarnation.ecn = before → row.incarnation.ecn.hold_end = before.hold_end) := by
  intro row
  rcases react with ⟨rfl, moved⟩ | same
  · have changed : echo.incarnation.ecn ≠ before := fun same => moved (congrArg _ same)
    cases held : echo.incarnation.ecn.timer_hold with
    | true =>
      obtain ⟨timer, end_⟩ := startEceHold_reacted (before := before) (row := advanced)
        (by rw [ecn]; exact moved) (by rw [ecn]; exact held)
      exact ⟨fun _ => timer, fun _ _ => timer.trans end_.symm, fun _ _ => end_,
        fun same => absurd same changed⟩
    | false =>
      have kept : row = advanced := startEceHold_of_free ((congrArg _ ecn).trans held)
      have free : before.timer_hold = false :=
        Bool.eq_false_iff.mpr fun on => nomatch held.symm.trans (stays on)
      refine ⟨fun p => ?_, nofun, nofun, fun same => absurd same changed⟩
      rw [kept, partial_ p, holdEndFrom_free held, holdEndFrom_free free]
  · have kept : row = advanced := startEceHold_of_kept (congrArg _ (ecn.trans same))
    rw [kept, ecn, ← same]
    exact ⟨partial_, whole, fun moved => absurd rfl moved, fun _ => rfl⟩

end TcpLayerTopDataGeneralGoAdvEcn
