import FictionetLayerTcp
import Library
import TcpLayer.Effect.Seq.Constants

/-! # `seq::arm`, the one place proofs read it

`arm base delay` answers the deadline `delay` after `base` (`armAt`): their
sum, stopped at the largest `u64`, and pulled back to `FAR - 1` when it
lands on `FAR`, so an armed timer is never the unarmed value. `arm_eq` is
the only proof that unfolds `seq.arm`; `armAt_val` is the answer as a
number, `armAt_ne_far` says it is never `FAR`, and `arm_exists` gives the
run with both.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The deadline `delay` after `base`, never `FAR`. -/
def armAt (base delay : U64) : U64 :=
  if core.num.U64.saturating_add base delay = seq.FAR then 18446744073709551614#u64
  else core.num.U64.saturating_add base delay

/-- The effect lemma of `seq::arm`. -/
theorem arm_eq (base delay : U64) : seq.arm base delay = ok (armAt base delay) := by
  unfold seq.arm armAt
  simp only [lift, bind_ok]
  split
  · have far : seq.FAR = 18446744073709551615#u64 :=
      by rw [seq.FAR_eq]; rfl
    rw [far]; rfl
  · rfl

theorem armAt_val (base delay : U64) :
    (armAt base delay).val = min (base.val + delay.val) (seq.FAR.val - 1) := by
  have far := seq.FAR_val
  have sat := Library.u64_saturating_add_val base delay
  have hmax : U64.max = 18446744073709551615 := U64.max_eq
  rw [hmax] at sat
  unfold armAt
  split
  · rename_i h
    have hv : (core.num.U64.saturating_add base delay).val = seq.FAR.val := by rw [h]
    have lit : (18446744073709551614#u64 : U64).val = 18446744073709551614 := rfl
    rw [lit, far]
    rw [sat, far] at hv
    omega
  · rename_i h
    have hne : (core.num.U64.saturating_add base delay).val ≠ seq.FAR.val :=
      fun e => h (UScalar.eq_of_val_eq e)
    rw [sat, far] at hne
    rw [sat, far]
    omega

theorem armAt_ne_far (base delay : U64) : armAt base delay ≠ seq.FAR := by
  intro e
  have v := armAt_val base delay
  rw [e, seq.FAR_val] at v
  omega

/-- `arm` always answers, with a deadline that is not `FAR`. -/
theorem arm_exists (base delay : U64) :
    ∃ at_, seq.arm base delay = ok at_ ∧ at_ ≠ seq.FAR ∧
      at_.val = min (base.val + delay.val) (seq.FAR.val - 1) :=
  ⟨armAt base delay, arm_eq base delay, armAt_ne_far base delay, armAt_val base delay⟩

end TcpEffect
