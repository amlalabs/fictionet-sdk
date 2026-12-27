import FictionetEngineDns
import DnsEngine.Effect.Slots.ShiftUp
import CoreProofs.Lemmas.Loop.For
import DnsEngine.Effect.Lib.Scalar
import DnsEngine.Effect.Lib.Bind

/-! # `Slots::remove_at`, the one place proofs read it

Removing the entry at a live position `at_` (below the count, with the count
inside the table): the later entries move up one position, its slot becomes
the first free one (`movedOrder`), and the count drops by one. Any other
position changes nothing. The rows never move.

`remove_at_effect` states what it does; this file is the only one that unfolds
`slots.Slots.remove_at`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib
open Loop

set_option autoImplicit false

namespace DnsEffect.Slots

variable {T K : Type} {N : Usize}

/-- The order after removing position `at_`: the later entries up one, the
removed slot at position `count - 1`. -/
def movedOrder (s : slots.Slots T N) (at_ : Usize) : Array U16 N :=
  Array.from ((shiftUp s.order.val (at_.val + 1) s.count.val).set (s.count.val - 1)
    (s.order.val.getD at_.val 0#u16)) (by rw [List.length_set, shiftUp_length, s.order.property])

theorem movedOrder_val (s : slots.Slots T N) (at_ : Usize) :
    (movedOrder s at_).val = (shiftUp s.order.val (at_.val + 1) s.count.val).set (s.count.val - 1)
      (s.order.val.getD at_.val 0#u16) := by
  simp only [movedOrder, Array.from_val]

/-- Every position of the order after removing a live position `at_`. -/
theorem movedOrder_getElem? (s : slots.Slots T N) (at_ : Usize) (hat : at_.val < s.count.val)
    (fits : s.count.val ≤ N.val) (i : Nat) :
    (movedOrder s at_).val[i]? =
      if i + 1 = s.count.val then s.order.val[at_.val]?
      else if at_.val ≤ i ∧ i + 1 < s.count.val then s.order.val[i + 1]?
      else s.order.val[i]? := by
  have hol : s.order.val.length = N.val := s.order.property
  rw [movedOrder_val, List.getElem?_set, shiftUp_getElem?]
  by_cases hi : s.count.val - 1 = i
  · have hil : i < (shiftUp s.order.val (at_.val + 1) s.count.val).length := by
      rw [shiftUp_length]; omega
    simp only [hi, ↓reduceIte, hil, show i + 1 = s.count.val by omega]
    simp [List.getD, List.getElem?_eq_getElem (show at_.val < s.order.val.length by omega)]
  · simp only [hi, ↓reduceIte, show ¬ (i + 1 = s.count.val) by omega]
    by_cases hc : at_.val ≤ i ∧ i + 1 < s.count.val
    · simp only [hc, and_self, ↓reduceIte,
        show at_.val + 1 ≤ i + 1 ∧ i + 1 < s.count.val ∧ i + 1 < s.order.val.length by omega]
    · simp only [hc, ↓reduceIte,
        show ¬ (at_.val + 1 ≤ i + 1 ∧ i + 1 < s.count.val ∧ i + 1 < s.order.val.length) by omega]

/-- What `remove_at` does. -/
inductive RemoveAt (s : slots.Slots T N) (at_ : Usize) : slots.Slots T N → Prop
  | outside (h : s.count.val ≤ at_.val ∨ N.val < s.count.val) : RemoveAt s at_ s
  | live {c : Usize} (hat : at_.val < s.count.val) (fits : s.count.val ≤ N.val)
      (dec : s.count - 1#usize = ok c) :
      RemoveAt s at_ { s with order := movedOrder s at_, count := c }

/-- The effect of `Slots::remove_at`. -/
theorem remove_at_effect (copy : core.marker.Copy T) (s s' : slots.Slots T N) (at_ : Usize) :
    slots.Slots.remove_at copy s at_ = ok s' ↔ RemoveAt s at_ s' := by
  unfold slots.Slots.remove_at
  have hol : s.order.val.length = N.val := s.order.property
  by_cases h1 : at_ >= s.count
  · have hv : s.count.val ≤ at_.val := by scalar_tac
    simp only [h1, ↓reduceIte, ok.injEq]
    constructor
    · rintro rfl; exact .outside (Or.inl hv)
    · intro h; cases h with
      | outside _ => rfl
      | live hat _ _ => omega
  · have hv : at_.val < s.count.val := by scalar_tac
    by_cases h2 : s.count > N
    · have hv2 : N.val < s.count.val := by scalar_tac
      simp only [h1, h2, ↓reduceIte, ok.injEq]
      constructor
      · rintro rfl; exact .outside (Or.inr hv2)
      · intro h; cases h with
        | outside _ => rfl
        | live _ fits _ => omega
    · have hv2 : s.count.val ≤ N.val := by scalar_tac
      have hl : at_.val < s.order.val.length := by omega
      have hidx : Array.index_usize s.order at_ = ok (s.order.val[at_.val]'hl) := by
        simp [Array.index_usize, List.getElem?_eq_getElem hl]
      obtain ⟨fr, hfr, hfrv⟩ := loopIndex_next at_ s.count hv
      obtain ⟨c, hc, hcv⟩ := usize_pred s.count (by omega)
      have hsh := shift_up_eq s.order fr s.count
      obtain ⟨fin, hfin, hfinv⟩ := ok_of_spec (Array.update_spec (shifted s.order fr s.count) c
        (s.order.val[at_.val]'hl) (by scalar_tac))
      have hfin' : fin = movedOrder s at_ := by
        rw [hfinv, Array.eq_iff, Array.set_val_eq, shifted_val, movedOrder_val, hfrv, hcv]
        simp [List.getD, List.getElem?_eq_getElem hl]
      simp only [h1, h2, ↓reduceIte, hidx, bind_ok, hfr, slots.shift_up] at *
      rw [show slots.shift_up_loop s.order s.count fr = ok (shifted s.order fr s.count) from hsh]
      simp only [bind_ok, hc, hfin, hfin', ok.injEq]
      constructor
      · rintro rfl; exact .live hv hv2 hc
      · intro h; cases h with
        | outside h => omega
        | live _ _ dec => rw [hc, ok.injEq] at dec; rw [dec]

/-- `remove_at` keeps the rows. -/
theorem RemoveAt.rows {s s' : slots.Slots T N} {at_ : Usize} (h : RemoveAt s at_ s') :
    s'.rows = s.rows := by
  cases h <;> rfl

/-- `remove_at` of a live position: one entry fewer. -/
theorem RemoveAt.count_val {s s' : slots.Slots T N} {at_ : Usize} (h : RemoveAt s at_ s')
    (hat : at_.val < s.count.val) (fits : s.count.val ≤ N.val) :
    s'.count.val = s.count.val - 1 := by
  cases h with
  | outside h => omega
  | @live c _ _ dec =>
    have hs := UScalar.sub_spec (x := s.count) (y := 1#usize) (by scalar_tac)
    rw [dec] at hs; simp at hs
    show c.val = s.count.val - 1
    omega

/-- `remove_at` never adds entries. -/
theorem RemoveAt.count_le {s s' : slots.Slots T N} {at_ : Usize} (h : RemoveAt s at_ s') :
    s'.count.val ≤ s.count.val := by
  cases h with
  | outside _ => exact le_refl _
  | @live c hat fits dec =>
    have hs := UScalar.sub_spec (x := s.count) (y := 1#usize) (by scalar_tac)
    rw [dec] at hs; simp at hs
    show c.val ≤ s.count.val
    omega

/-- `remove_at` of a live position: every position of the new order, read
through the old one. -/
theorem RemoveAt.order_getElem? {s s' : slots.Slots T N} {at_ : Usize} (h : RemoveAt s at_ s')
    (hat : at_.val < s.count.val) (fits : s.count.val ≤ N.val) (i : Nat) :
    s'.order.val[i]? =
      if i + 1 = s.count.val then s.order.val[at_.val]?
      else if at_.val ≤ i ∧ i + 1 < s.count.val then s.order.val[i + 1]?
      else s.order.val[i]? := by
  cases h with
  | outside h => omega
  | live _ _ _ => exact movedOrder_getElem? s at_ hat fits i

/-- `remove_at` keeps the order's entries among the old ones. -/
theorem RemoveAt.order_sub {s s' : slots.Slots T N} {at_ : Usize} (h : RemoveAt s at_ s') :
    ∀ v ∈ s'.order.val, v ∈ s.order.val := by
  cases h with
  | outside _ => exact fun v hv => hv
  | @live c hat fits _ =>
    intro v hv
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
    change (movedOrder s at_).val[i]? = some v at hi
    rw [movedOrder_getElem? s at_ hat fits i] at hi
    split at hi
    · exact List.mem_of_getElem? hi
    · split at hi <;> exact List.mem_of_getElem? hi

/-- `remove_at` of a live position leaves the live slots without the one at
`at_`, in order. -/
theorem RemoveAt.order_erase {s s' : slots.Slots T N} {at_ : Usize} (h : RemoveAt s at_ s')
    (hat : at_.val < s.count.val) (fits : s.count.val ≤ N.val) :
    s'.order.val.take s'.count.val = (s.order.val.take s.count.val).eraseIdx at_.val := by
  have hcount := h.count_val hat fits
  apply List.ext_getElem?
  intro idx
  rw [List.getElem?_take, List.getElem?_eraseIdx, h.order_getElem? hat fits idx, hcount]
  by_cases hidx : idx < s.count.val - 1
  · have h2 : ¬ (idx + 1 = s.count.val) := by omega
    by_cases hlo : idx < at_.val
    · have h3 : ¬ (at_.val ≤ idx ∧ idx + 1 < s.count.val) := by omega
      have h4 : idx < s.count.val := by omega
      simp only [hidx, h2, h3, hlo, h4, List.getElem?_take, ↓reduceIte]
    · have h3 : at_.val ≤ idx ∧ idx + 1 < s.count.val := by omega
      simp only [hidx, h2, h3, hlo, List.getElem?_take, and_self, ↓reduceIte]
  · have hlo : ¬ idx < at_.val := by omega
    have h5 : ¬ idx + 1 < s.count.val := by omega
    simp only [hidx, hlo, h5, List.getElem?_take, ↓reduceIte]

/-- `remove_at` always answers. -/
theorem remove_at_ok (copy : core.marker.Copy T) (s : slots.Slots T N) (at_ : Usize) :
    ∃ s', slots.Slots.remove_at copy s at_ = ok s' := by
  by_cases h : at_.val < s.count.val ∧ s.count.val ≤ N.val
  · obtain ⟨c, hc, -⟩ := usize_pred s.count (by omega)
    exact ⟨_, (remove_at_effect copy s _ at_).mpr (.live h.1 h.2 hc)⟩
  · exact ⟨s, (remove_at_effect copy s s at_).mpr (.outside (by omega))⟩

end DnsEffect.Slots
