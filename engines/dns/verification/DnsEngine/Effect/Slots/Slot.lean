import FictionetEngineDns

/-! # `Slots::slot`, the one place proofs read it

The slot of the entry at position `at_`: the order's entry there, or `0`
past the table.

`slot_eq` states what it does; this file is the only one that unfolds
`slots.Slots.slot`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Slots

variable {T K : Type} {N : Usize}

/-- The slot the order names at position `at_`, or `0` past the table. -/
def slotAt (s : slots.Slots T N) (at_ : Usize) : Usize :=
  if at_.val < N.val then UScalar.cast .Usize (s.order.val.getD at_.val 0#u16) else 0#usize

/-- The effect of `Slots::slot`. -/
theorem slot_eq (copy : core.marker.Copy T) (s : slots.Slots T N) (at_ : Usize) :
    slots.Slots.slot copy s at_ = ok (slotAt s at_) := by
  unfold slots.Slots.slot slotAt
  by_cases h : at_ < N
  · have hv : at_.val < N.val := h
    have hl : at_.val < s.order.val.length := by rw [s.order.property]; exact hv
    simp [h, hv, Array.index_usize, List.getD]
  · have hv : ¬ at_.val < N.val := h
    simp [h, hv]

theorem slotAt_val (s : slots.Slots T N) (at_ : Usize) (h : at_.val < N.val) :
    (slotAt s at_).val = (s.order.val.getD at_.val 0#u16).val := by
  unfold slotAt; simp only [h, ↓reduceIte]; scalar_tac

end DnsEffect.Slots
