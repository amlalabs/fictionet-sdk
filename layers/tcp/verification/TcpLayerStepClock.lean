import FictionetLayerTcp

/-! # `Tcp::step_clock`, the one place proofs read it

`step_clock` answers the clock a call at `now` runs at (`effNow`) and the
host with that clock (`stepped`). Proofs read the step through these and the
lemmas below, never by unfolding `Tcp.step_clock`, so a change to how the
step reads `now` (the clock guard, `seq::clock_at`) changes this file.

The step first reads `now` through `seq::clock_at` (`clockAt`): `now`, or
`FAR - 1` for a `now` of `FAR` (`u64::MAX`), so the host clock never equals
`FAR`.

`step_clock_ite` is the step as the translation states it, for the proofs
that still split on the comparison; `step_clock_eq` and `step_clock_spec`
are the forms to use.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerStepClock

/-- The time `seq::clock_at` answers for a call at `now`. -/
def clockAt (now : U64) : U64 :=
  if now.val < U64.max then now else 18446744073709551614#u64

theorem clock_at_eq (now : U64) : seq.clock_at now = ok (clockAt now) := by
  unfold seq.clock_at clockAt
  have hmax : U64.max = 18446744073709551615 := U64.max_eq
  have hfar : seq.FAR.val = 18446744073709551615 := by
    unfold seq.FAR; rfl
  by_cases h : now.val < U64.max
  · have h' : now < seq.FAR := by
      show now.val < seq.FAR.val; rw [hfar]; rw [hmax] at h; exact h
    simp only [h', h, ↓reduceIte]
  · have h' : ¬ now < seq.FAR := by
      show ¬ now.val < seq.FAR.val; rw [hfar]; rw [hmax] at h; exact h
    simp only [h', h, ↓reduceIte]
    have hs : seq.FAR = 18446744073709551615#u64 := by unfold seq.FAR; rfl
    rw [hs]; rfl

theorem clockAt_val (now : U64) : (clockAt now).val = min now.val (U64.max - 1) := by
  have hmax : U64.max = 18446744073709551615 := U64.max_eq
  have hn := now.hBounds
  unfold clockAt
  split
  · rename_i h; rw [hmax] at h ⊢; omega
  · rename_i h; rw [hmax] at h ⊢
    have : (18446744073709551614#u64 : U64).val = 18446744073709551614 := rfl
    rw [this]; simp only [UScalarTy.numBits] at hn; omega

theorem clockAt_of_lt (now : U64) (h : now.val < U64.max) : clockAt now = now := by
  unfold clockAt; simp only [h, ↓reduceIte]

theorem clockAt_clockAt (now : U64) : clockAt (clockAt now) = clockAt now := by
  apply clockAt_of_lt
  have hmax : U64.max = 18446744073709551615 := U64.max_eq
  rw [clockAt_val, hmax]; omega

variable {M Bf Rn Rw Ow Ls : Type} (mem : memory.Memory M Bf Rn Rw Ow Ls)

/-- The step as the translation states it, `seq::clock_at` read. -/
theorem step_clock_ite (s : Tcp M Bf Rn Rw Ow Ls) (now : U64) :
    Tcp.step_clock mem s now =
      (if clockAt now > s.clock then ok (clockAt now, { s with clock := clockAt now })
        else ok (s.clock, s)) := by
  unfold Tcp.step_clock; rw [clock_at_eq, bind_ok]

/-- The host after `step_clock` at `now`. -/
def stepped (s : Tcp M Bf Rn Rw Ow Ls) (now : U64) : Tcp M Bf Rn Rw Ow Ls :=
  if clockAt now > s.clock then { s with clock := clockAt now } else s

/-- The clock `step_clock` answers at `now`. -/
def effNow (s : Tcp M Bf Rn Rw Ow Ls) (now : U64) : U64 :=
  if clockAt now > s.clock then clockAt now else s.clock

theorem step_clock_eq (s : Tcp M Bf Rn Rw Ow Ls) (now : U64) :
    Tcp.step_clock mem s now = ok (effNow s now, stepped s now) := by
  unfold effNow stepped; rw [step_clock_ite]
  split <;> rfl

theorem effNow_val (s : Tcp M Bf Rn Rw Ow Ls) (now : U64) :
    (effNow s now).val = max (min now.val (U64.max - 1)) s.clock.val := by
  unfold effNow
  rw [← clockAt_val]
  split
  · rename_i h; have : s.clock.val < (clockAt now).val := h; omega
  · rename_i h; have : ¬ s.clock.val < (clockAt now).val := h; omega

/-- For a `now` below `FAR`, the clock `step_clock` answers is `max now s.clock`. -/
theorem effNow_val_of_lt (s : Tcp M Bf Rn Rw Ow Ls) (now : U64) (h : now.val < U64.max) :
    (effNow s now).val = max now.val s.clock.val := by
  rw [effNow_val]
  have hmax : U64.max = 18446744073709551615 := U64.max_eq
  rw [hmax] at h ⊢; omega

theorem stepped_clock (s : Tcp M Bf Rn Rw Ow Ls) (now : U64) :
    (stepped s now).clock = effNow s now := by
  unfold stepped effNow; split <;> rfl

theorem stepped_eq (s : Tcp M Bf Rn Rw Ow Ls) (now : U64) :
    stepped s now = { s with clock := effNow s now } := by
  unfold stepped effNow; split <;> rfl

/-- `step_clock` advances the host clock to `max s.clock (clock_at now)` and
changes nothing else. -/
theorem step_clock_spec (s : Tcp M Bf Rn Rw Ow Ls) (now : U64) :
    ∃ eff : U64, Tcp.step_clock mem s now = ok (eff, { s with clock := eff }) ∧
      eff.val = max s.clock.val (min now.val (U64.max - 1)) ∧
      s.clock.val ≤ eff.val ∧ min now.val (U64.max - 1) ≤ eff.val := by
  refine ⟨effNow s now, by rw [step_clock_eq, stepped_eq], ?_, ?_, ?_⟩ <;>
    have := effNow_val s now <;> omega

end TcpLayerStepClock
