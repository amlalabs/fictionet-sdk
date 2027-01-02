import FictionetLayerLink
import CallTime

/-! # `Link::advance`, the one place proofs read it

Straight-line effect equation for `Link.advance`: advances `self.now` to
`max (callNow now) self.now` and leaves every other field unchanged. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

/-- Effective clock produced by `Link.advance` from current clock `current` and input `now`. -/
def advancedNow (current now : U64) : U64 :=
  if Machines.callNow now > current then Machines.callNow now else current

/-- Updated link state returned by `Link.advance`. -/
def advancedLink
    {M A N O N6 R6 D6 Ow OU : Type _}
    (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) : Link M A N O N6 R6 D6 Ow OU :=
  { s with now := advancedNow s.now now }

theorem advancedNow_val (current now : U64) :
    (advancedNow current now).val = max (min now.val (U64.max - 1)) current.val := by
  unfold advancedNow
  rw [← Machines.callNow_val]
  by_cases h : Machines.callNow now > current
  · have hlt : current.val < (Machines.callNow now).val := h
    simp only [h, ↓reduceIte]
    omega
  · have hle : (Machines.callNow now).val ≤ current.val := by
      have : ¬ (current.val < (Machines.callNow now).val) := h
      omega
    simp only [h, ↓reduceIte]
    omega

/-- The clock a call moves the link to stays there for a second call at the same time. -/
theorem advancedNow_twice (current now : U64) :
    advancedNow (advancedNow current now) now = advancedNow current now := by
  apply UScalar.eq_of_val_eq
  rw [advancedNow_val, advancedNow_val]
  omega

/-- No call turns the clock back. -/
theorem le_advancedNow (current now : U64) : current.val ≤ (advancedNow current now).val := by
  rw [advancedNow_val]
  exact Nat.le_max_right _ _

/-- The clock goes no further than the time it is told. -/
theorem advancedNow_le {current now : U64} {bound : Nat} (old : current.val ≤ bound) (told : now.val ≤ bound) :
    (advancedNow current now).val ≤ bound := by
  rw [advancedNow_val]
  omega

/-- Pure effect equation of `Link::advance`. -/
theorem advance_eq
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) :
    Link.advance mem s now = ok (advancedLink s now) := by
  unfold Link.advance advancedLink advancedNow
  rw [Machines.call_time_eq, Std.bind_ok]
  by_cases h : Machines.callNow now > s.now
  · simp [h]
  · simp only [h, ↓reduceIte]

/-- A link already at the clock of a call keeps it. -/
theorem advancedLink_at {M A N O N6 R6 D6 Ow OU : Type _} {s : Link M A N O N6 R6 D6 Ow OU} {now : U64}
    (le : min now.val (U64.max - 1) ≤ s.now.val) : advancedLink s now = s := by
  unfold advancedLink advancedNow
  rw [ite_eq_right (Machines.not_callNow_gt le)]

/-- A link whose clock advanced to `now` is at the clock of a call at `now`. -/
theorem advancedLink_reaches {M A N O N6 R6 D6 Ow OU : Type _} (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) :
    min now.val (U64.max - 1) ≤ (advancedLink s now).now.val := by
  unfold advancedLink
  rw [advancedNow_val]
  exact Nat.le_max_left _ _

/-- The clock of a call is the clock of a call at that clock. -/
theorem advancedLink_callNow {M A N O N6 R6 D6 Ow OU : Type _} (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) :
    advancedLink s (Machines.callNow now) = advancedLink s now := by
  unfold advancedLink advancedNow
  rw [Machines.callNow_callNow]

@[step] theorem advance_spec
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) :
    Link.advance mem s now ⦃ s' => s' = advancedLink s now ⦄ := by
  rw [advance_eq]
  simp

end LinkEffect
