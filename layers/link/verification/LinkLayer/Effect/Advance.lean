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
    {M A N O N6 R6 Ow : Type _}
    (s : Link M A N O N6 R6 Ow) (now : U64) : Link M A N O N6 R6 Ow :=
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

theorem advancedNow_zero_of_zero : advancedNow 0#u64 0#u64 = 0#u64 := by
  apply UScalar.eq_of_val_eq
  rw [advancedNow_val]
  have h0 : (0#u64 : U64).val = 0 := rfl
  omega

/-- Pure effect equation of `Link::advance`. -/
theorem advance_eq
    {M A N O N6 R6 Ow : Type _}
    (mem : memory.Memory M A N O N6 R6 Ow)
    (s : Link M A N O N6 R6 Ow) (now : U64) :
    Link.advance mem s now = ok (advancedLink s now) := by
  unfold Link.advance advancedLink advancedNow
  rw [Machines.call_time_eq, Std.bind_ok]
  by_cases h : Machines.callNow now > s.now
  · simp [h]
  · simp only [h, ↓reduceIte]

/-- Calling `Link.advance` at `0` when `s.now = 0` leaves `s` unchanged. -/
theorem advance_zero_of_zero
    {M A N O N6 R6 Ow : Type _}
    (mem : memory.Memory M A N O N6 R6 Ow)
    (s : Link M A N O N6 R6 Ow) (hzero : s.now = 0#u64) :
    Link.advance mem s 0#u64 = ok s := by
  rw [advance_eq]
  unfold advancedLink
  rw [hzero, advancedNow_zero_of_zero, ← hzero]

@[step] theorem advance_spec
    {M A N O N6 R6 Ow : Type _}
    (mem : memory.Memory M A N O N6 R6 Ow)
    (s : Link M A N O N6 R6 Ow) (now : U64) :
    Link.advance mem s now ⦃ s' => s' = advancedLink s now ⦄ := by
  rw [advance_eq]
  simp

end LinkEffect
