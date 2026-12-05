import FictionetEngineDns

/-! # `Slots::take_free`, the one place proofs read it

Appends the first free slot to the list: the count grows by one while there
is room, and nothing changes when every slot is live. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Slots

variable {T K : Type} {N : Usize}

/-- What `take_free` does. -/
inductive TakeFree (s : slots.Slots T N) : slots.Slots T N → Prop
  | taken {c : Usize} (room : s.count.val < N.val) (inc : s.count + 1#usize = ok c) :
      TakeFree s { s with count := c }
  | full (full : N.val ≤ s.count.val) : TakeFree s s

/-- The effect of `Slots::take_free`. -/
theorem take_free_effect (copy : core.marker.Copy T) (s s' : slots.Slots T N) :
    slots.Slots.take_free copy s = ok s' ↔ TakeFree s s' := by
  unfold slots.Slots.take_free
  by_cases h : s.count < N
  · have hv : s.count.val < N.val := h
    have hc : ∃ c : Usize, s.count + 1#usize = ok c := by
      have hs := UScalar.add_spec (x := s.count) (y := 1#usize) (by scalar_tac)
      cases hm : s.count + 1#usize <;> simp_all
    obtain ⟨c, hc⟩ := hc
    simp only [h, ↓reduceIte, hc, bind_ok, ok.injEq]
    constructor
    · rintro rfl; exact .taken hv hc
    · intro hr
      cases hr with
      | taken _ inc => rw [hc, ok.injEq] at inc; rw [inc]
      | full full => omega
  · have hv : N.val ≤ s.count.val := by scalar_tac
    simp only [h, ↓reduceIte, ok.injEq]
    constructor
    · rintro rfl; exact .full hv
    · intro hr
      cases hr with
      | taken room _ => omega
      | full _ => rfl

/-- `take_free` always answers. -/
theorem take_free_ok (copy : core.marker.Copy T) (s : slots.Slots T N) :
    ∃ s', slots.Slots.take_free copy s = ok s' := by
  by_cases h : s.count.val < N.val
  · have hs := UScalar.add_spec (x := s.count) (y := 1#usize) (by scalar_tac)
    have hc : ∃ c : Usize, s.count + 1#usize = ok c := by
      cases hm : s.count + 1#usize <;> simp_all
    obtain ⟨c, hc⟩ := hc
    exact ⟨_, (take_free_effect copy s _).mpr (.taken h hc)⟩
  · exact ⟨s, (take_free_effect copy s s).mpr (.full (by omega))⟩

/-- `take_free` keeps the rows and the order. -/
theorem TakeFree.rows {s s' : slots.Slots T N} (h : TakeFree s s') : s'.rows = s.rows := by
  cases h <;> rfl

theorem TakeFree.order {s s' : slots.Slots T N} (h : TakeFree s s') : s'.order = s.order := by
  cases h <;> rfl

theorem TakeFree.count_val {s s' : slots.Slots T N} (h : TakeFree s s') :
    s'.count.val = if s.count.val < N.val then s.count.val + 1 else s.count.val := by
  cases h with
  | taken room inc =>
    have hs := UScalar.add_spec (x := s.count) (y := 1#usize) (by scalar_tac)
    rw [inc] at hs
    simp only [room, ↓reduceIte]
    simp at hs; omega
  | full full => simp only [show ¬ s.count.val < N.val by omega, ↓reduceIte]

end DnsEffect.Slots
