import FictionetLayerLink
import Library

/-! # `when_ready_at`, the one place proofs read it

`when_ready_at w duration` answers the time `duration` after `w`: zero for
`Never`, saturating at `u64::MAX`. `when_ready_at_spec` and
`when_ready_at_eq` state it; this is the only file that unfolds it.
`whenReadyAt` is the value it computes and `whenReady` that value as a
number. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkLayerState

/-- The `When` ready time in `Nat`. -/
def whenReady (w : When) (d : Nat) : Nat :=
  match w with
  | .Never => 0
  | .At t => min U64.max (t.val + d)

theorem when_ready_at_spec (w : When) (duration : U64) :
    ∃ r, when_ready_at w duration = ok r ∧
      r.val = match w with | .Never => 0 | .At t => min U64.max (t.val + duration.val) := by
  cases w with
  | Never => exact ⟨0#u64, rfl, rfl⟩
  | At t =>
    unfold when_ready_at
    exact ⟨core.num.U64.saturating_add t duration, rfl, Library.u64_saturating_add_val t duration⟩

/-- The time `duration` after `w`, as `when_ready_at` answers it: zero for
`Never`, else `t + duration` saturating at `u64::MAX`. -/
def whenReadyAt (w : When) (duration : U64) : U64 :=
  match w with
  | .Never => 0#u64
  | .At t => core.num.U64.saturating_add t duration

theorem when_ready_at_eq (w : When) (duration : U64) :
    when_ready_at w duration = ok (whenReadyAt w duration) := by
  cases w <;> rfl

theorem whenReadyAt_val (w : When) (duration : U64) :
    (whenReadyAt w duration).val = whenReady w duration.val := by
  cases w with
  | Never => rfl
  | At t => exact Library.u64_saturating_add_val t duration

end LinkLayerState
