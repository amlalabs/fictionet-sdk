import Http1Engine.Effect.Fields.At
import Http1DecoderHeadFacts

/-! # Effect lemma for `fields.exact` and `fields.exact_loop` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineRuns

set_option autoImplicit false

theorem from16_inj {a b : U8} (h : core.convert.num.FromU16U8.from a = core.convert.num.FromU16U8.from b) :
    a = b := by
  apply UScalar.eq_of_val_eq
  rw [← core.convert.num.FromU16U8.from_val_eq a, ← core.convert.num.FromU16U8.from_val_eq b, h]

theorem exact_loop_stop (a b : Slice U8) (i : Usize) : fields.exact_loop a b i false = ok false := by
  rw [fields.exact_loop]
  simp

theorem exact_loop_spec (a b : Slice U8) (hl : a.val.length = b.val.length) :
    ∀ (k : Nat) (i : Usize), i.val ≤ a.val.length → a.val.length - i.val = k →
      fields.exact_loop a b i true = ok (decide (a.val.drop i.val = b.val.drop i.val)) := by
  intro k
  induction k with
  | zero =>
    intro i hi hk
    have hnot : ¬ i < Slice.len a := by
      intro hlt
      have : i.val < a.val.length := by simpa [Slice.len] using hlt
      omega
    rw [fields.exact_loop]
    simp only [hnot, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
    rfl
  | succ k ih =>
    intro i hi hk
    have hia : i.val < a.val.length := by omega
    have hib : i.val < b.val.length := by omega
    have hlt : i < Slice.len a := by
      change i.val < (Slice.len a).val
      simpa [Slice.len] using hia
    obtain ⟨i1, hi1, hi1v⟩ : ∃ i1 : Usize, i + 1#usize = ok i1 ∧ i1.val = i.val + 1 := by
      have h1 : i.val + (1#usize).val ≤ Usize.max := by scalar_tac
      obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec (Usize.add_spec h1)
      exact ⟨z, hz, by rw [hzv]; simp⟩
    rw [fields.exact_loop]
    simp only [hlt, decide_true, Bool.and_self, ↓reduceIte, at_spec a i hia, at_spec b i hib,
      bind_ok, hi1]
    have hcons : (a.val.drop i.val = b.val.drop i.val) ↔
        (a.val[i.val]'hia = b.val[i.val]'hib ∧
          a.val.drop (i.val + 1) = b.val.drop (i.val + 1)) := by
      rw [List.drop_eq_getElem_cons hia, List.drop_eq_getElem_cons hib, List.cons.injEq]
    by_cases heq : a.val[i.val]'hia = b.val[i.val]'hib
    · simp only [heq, decide_true]
      rw [ih i1 (by omega) (by omega), hi1v]
      congr 1
      rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, hcons]
      exact ⟨fun h => ⟨heq, h⟩, fun h => h.2⟩
    · have hc : ¬ (core.convert.num.FromU16U8.from (a.val[i.val]'hia) =
          core.convert.num.FromU16U8.from (b.val[i.val]'hib)) := fun h => heq (from16_inj h)
      simp only [hc, decide_false]
      rw [exact_loop_stop]
      congr 1
      symm
      rw [decide_eq_false_iff_not, hcons]
      exact fun h => heq h.1

/-- `fields::exact`: whether two slices hold the same octets. -/
theorem exact_spec (a b : Slice U8) : fields.exact a b = ok (decide (a.val = b.val)) := by
  unfold fields.exact
  by_cases hl : a.val.length = b.val.length
  · have hne : ¬ (Slice.len a != Slice.len b) = true := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not]
      apply UScalar.eq_of_val_eq
      simpa [Slice.len] using hl
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rw [exact_loop_spec a b hl _ 0#usize (by simp) rfl]
    simp
  · have hne : (Slice.len a != Slice.len b) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h
      have := congrArg UScalar.val h
      simp [Slice.len] at this
      exact hl this
    simp only [hne, ↓reduceIte]
    congr 1
    symm
    rw [decide_eq_false_iff_not]
    intro h
    exact hl (by rw [h])

end Http1EngineRuns
