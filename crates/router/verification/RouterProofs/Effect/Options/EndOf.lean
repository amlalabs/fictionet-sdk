import FictionetRouter.Groups.options_end_of
import Library

/-! # Advancing past one IPv4 option

`options.end_of` always advances strictly within the header when `at < header.length`
and `header.length + 256 ≤ Usize.max`. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Options

theorem end_of_spec (header : Slice U8) (j : Usize)
    (hj : j.val < header.length) (hfit : header.length + 256 ≤ Usize.max) :
    options.end_of header j ⦃ e =>
      j.val < e.val ∧ e.val ≤ header.length ∧
      (header.val[j.val]! = 0#u8 → e.val = header.length) ∧
      (header.val[j.val]! = 1#u8 → e.val = j.val + 1) ∧
      (header.val[j.val]! ≠ 0#u8 → header.val[j.val]! ≠ 1#u8 →
        j.val + 1 < header.length →
        2 ≤ header.val[j.val + 1]!.val →
        j.val + header.val[j.val + 1]!.val ≤ header.length →
        e.val = j.val + header.val[j.val + 1]!.val) ⦄ := by
  unfold options.end_of
  step as ⟨kind, hkind⟩
  have hkind_eq : kind = header.val[j.val]! := by
    rw [hkind, getElem!_pos header.val j.val hj]
  by_cases hk0 : kind = 0#u8
  · simp only [hk0, ↓reduceIte, bind_ok]
    have hle : ¬ ((Slice.len header <= j) || (Slice.len header > Slice.len header)) := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      scalar_tac
    simp only [hle, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    refine ⟨by scalar_tac, by scalar_tac, fun _ => by scalar_tac, ?_, ?_⟩
    · intro h1
      rw [← hkind_eq, hk0] at h1
      cases h1
    · intro h0 _ _ _ _
      exact absurd (hkind_eq.symm.trans hk0) h0
  · simp only [hk0, ↓reduceIte]
    step as ⟨j1, hj1⟩
    by_cases hk1 : (kind = 1#u8) || (j1 >= Slice.len header)
    · simp only [hk1, ↓reduceIte, bind_ok]
      have hgt : j.val < j1.val := by scalar_tac
      have hle : j1.val ≤ header.length := by scalar_tac
      have hcond : ¬ ((j1 <= j) || (j1 > Slice.len header)) := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        scalar_tac
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      refine ⟨hgt, hle,
        fun h0 => absurd (hkind_eq.trans h0) hk0,
        fun _ => by omega,
        fun _ h1 hlt _ _ => ?_⟩
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hk1
      rcases hk1 with hk1 | hge
      · exact absurd (hkind_eq.symm.trans hk1) h1
      · exfalso; scalar_tac
    · simp only [hk1, Bool.false_eq_true, ↓reduceIte]
      have hnot : kind ≠ 1#u8 ∧ j1.val < header.length := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hk1
        exact ⟨hk1.1, by scalar_tac⟩
      step as ⟨lenByte, hlenByte⟩
      have hlenByte_eq : lenByte = header.val[j.val + 1]! := by
        rw [hlenByte, ← getElem!_pos header.val j1.val hnot.2, hj1]
      have hblt : lenByte.val < 256 := lenByte.hBounds
      step as ⟨lenU, hlenU⟩
      have hlenU_val : lenU.val = header.val[j.val + 1]!.val := by
        rw [hlenU, U8.cast_Usize_val_eq, hlenByte_eq]
      step as ⟨e, he⟩
      by_cases hbad : (e <= j) || (e > Slice.len header)
      · simp only [hbad, ↓reduceIte, WP.spec_ok]
        refine ⟨by scalar_tac, by scalar_tac,
          fun h0 => absurd (hkind_eq.trans h0) hk0,
          fun h1 => absurd (hkind_eq.trans h1) hnot.1,
          fun _ _ _ h2 hfitLen => ?_⟩
        exfalso
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad
        rcases hbad with hle | hgt <;> scalar_tac
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad
        refine ⟨by scalar_tac, by scalar_tac,
          fun h0 => absurd (hkind_eq.trans h0) hk0,
          fun h1 => absurd (hkind_eq.trans h1) hnot.1,
          fun _ _ _ _ _ => ?_⟩
        scalar_tac

theorem end_of_progress (header : Slice U8) (j : Usize)
    (hj : j.val < header.length) (hfit : header.length + 256 ≤ Usize.max) :
    options.end_of header j ⦃ e => j.val < e.val ∧ e.val ≤ header.length ⦄ :=
  WP.spec_mono (end_of_spec header j hj hfit) fun _ h => ⟨h.1, h.2.1⟩

/-- Unconditional progress whenever `options.end_of` succeeds on `j < header.length`. -/
theorem end_of_ok_progress (header : Slice U8) (j e : Usize)
    (hj : j.val < header.length) (hok : options.end_of header j = ok e) :
    j.val < e.val ∧ e.val ≤ header.length := by
  unfold options.end_of at hok
  obtain ⟨kind, _, hok⟩ := Library.bind_ok_inv hok
  obtain ⟨end0, _, hok⟩ := Library.bind_ok_inv hok
  dsimp only at hok
  split at hok
  · simp only [ok.injEq] at hok; subst hok
    exact ⟨hj, Nat.le_refl _⟩
  · rename_i hnot
    simp only [ok.injEq] at hok; subst hok
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hnot
    exact ⟨by scalar_tac, by scalar_tac⟩

end RouterProofs.Effect.Options
