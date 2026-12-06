import FictionetEngineDns

/-! # `Slots::free`, the one place proofs read it

The first free slot: the order's entry at position `count`, or `N` when
every slot is live.

`free_eq` states what it does; this file is the only one that unfolds
`slots.Slots.free`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Slots

variable {T K : Type} {N : Usize}

/-- The first free slot, or `N`. -/
def freeSlot (s : slots.Slots T N) : Usize :=
  if s.count.val < N.val then UScalar.cast .Usize (s.order.val.getD s.count.val 0#u16) else N

/-- The effect of `Slots::free`. -/
theorem free_eq (copy : core.marker.Copy T) (s : slots.Slots T N) :
    slots.Slots.free copy s = ok (freeSlot s) := by
  unfold slots.Slots.free freeSlot
  by_cases h : s.count < N
  · have hv : s.count.val < N.val := h
    have hl : s.count.val < s.order.val.length := by rw [s.order.property]; exact hv
    simp [h, hv, Array.index_usize, List.getD]
  · have hv : ¬ s.count.val < N.val := h
    simp [h, hv]

theorem freeSlot_val (s : slots.Slots T N) (h : s.count.val < N.val) :
    (freeSlot s).val = (s.order.val.getD s.count.val 0#u16).val := by
  unfold freeSlot; simp only [h, ↓reduceIte]; scalar_tac

end DnsEffect.Slots
