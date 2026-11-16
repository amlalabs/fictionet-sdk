import FictionetCore
import DomainNames

open Aeneas Aeneas.Std Result ControlFlow
open fictionet_core

namespace DomainNameProofs

theorem fold_case_spec (b : U8) :
    domain_names.fold_case b = ok (DomainNames.foldCase b) := by
  unfold domain_names.fold_case DomainNames.foldCase
  by_cases hlo : b < 65#u8
  · have hv : b.val < 65 := by scalar_tac
    simp [hlo, show ¬ (65 ≤ b.val ∧ b.val ≤ 90) by omega]
  · by_cases hhi : b > 90#u8
    · have hv : 90 < b.val := by scalar_tac
      simp [hlo, hhi, show ¬ (65 ≤ b.val ∧ b.val ≤ 90) by omega]
    · have hv : 65 ≤ b.val ∧ b.val ≤ 90 := by scalar_tac
      simp only [hlo, hhi, hv, and_self, ↓reduceIte]
      have hs := U8.add_spec (x := b) (y := 32#u8) (by scalar_tac)
      obtain ⟨v, he, hv⟩ : ∃ v, b + 32#u8 = ok v ∧ v.val = b.val + 32 := by
        cases h : b + 32#u8 <;> simp_all
      rw [he]
      congr 1
      apply UScalar.eq_of_val_eq
      rw [Wire.byte_val]
      have hb := Wire.val_lt b
      omega

theorem label_valid_spec (l : Slice U8) :
    domain_names.label_valid l = ok (DomainNames.labelValid l.val) := by
  simp only [domain_names.label_valid, core.slice.Slice.is_empty, Slice.len,
    bind_ok, DomainNames.labelValid]
  split <;> rename_i h
  · have hz : l.val.length = 0 := by scalar_tac
    simp [hz]
  · have hz : l.val.length ≠ 0 := by scalar_tac
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro hv
      exact ⟨by omega, by scalar_tac⟩
    · intro hv
      scalar_tac

theorem case_equal_loop_body_spec (a b : Slice U8) (i : Usize)
    (hlen : a.val.length = b.val.length) :
    domain_names.case_equal_loop.body a b i =
      if h : i.val < a.val.length then
        if DomainNames.foldCase a.val[i.val] = DomainNames.foldCase b.val[i.val] then
          do let j ← i + 1#usize; ok (cont j)
        else ok (done false)
      else ok (done true) := by
  unfold domain_names.case_equal_loop.body
  by_cases h : i.val < a.val.length
  · have hi : i < Slice.len a := by scalar_tac
    have hb : i.val < b.val.length := by omega
    have haidx : Slice.index_usize a i = ok a.val[i.val] := by
      have hs := Slice.index_usize_spec a i h
      cases hh : Slice.index_usize a i <;> simp_all
      rfl
    have hbidx : Slice.index_usize b i = ok b.val[i.val] := by
      have hs := Slice.index_usize_spec b i hb
      cases hh : Slice.index_usize b i <;> simp_all
    simp only [hi, h, ↓reduceDIte, ↓reduceIte, haidx, hbidx, bind_ok, fold_case_spec]
    simp only [bne_iff_ne, ite_not]
    rfl
  · have hi : ¬ i < Slice.len a := by scalar_tac
    simp [hi, h]

theorem case_equal_loop_spec (a b : Slice U8) (i : Usize)
    (hlen : a.val.length = b.val.length) (hi : i.val ≤ a.val.length) :
    domain_names.case_equal_loop a b i =
      ok (DomainNames.caseEqual (a.val.drop i.val) (b.val.drop i.val)) := by
  generalize hk : a.val.length - i.val = k
  induction k using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    rw [domain_names.case_equal_loop, loop, case_equal_loop_body_spec a b i hlen]
    by_cases h : i.val < a.val.length
    · simp only [h, ↓reduceDIte]
      have hb : i.val < b.val.length := by omega
      have haDrop : a.val.drop i.val = a.val[i.val] :: a.val.drop (i.val + 1) := by
        exact List.drop_eq_getElem_cons h
      have hbDrop : b.val.drop i.val = b.val[i.val] :: b.val.drop (i.val + 1) := by
        exact List.drop_eq_getElem_cons hb
      by_cases he : DomainNames.foldCase a.val[i.val] = DomainNames.foldCase b.val[i.val]
      · simp only [he, ↓reduceIte]
        obtain ⟨j, hj, hjv⟩ : ∃ j, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
          have hs := Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac)
          cases hh : i + 1#usize <;> simp_all
        simp only [hj, bind_ok]
        have ht := ih (a.val.length - j.val) (by omega) j (by omega) rfl
        rw [← domain_names.case_equal_loop, ht]
        rw [haDrop, hbDrop]
        simp only [DomainNames.caseEqual, DomainNames.canonical, List.map_cons,
          List.cons_beq_cons, he, beq_self_eq_true, Bool.true_and, hjv]
      · simp only [he, ↓reduceIte, bind_ok]
        rw [haDrop, hbDrop]
        simp only [DomainNames.caseEqual, DomainNames.canonical, List.map_cons,
          List.cons_beq_cons, beq_eq_false_iff_ne.mpr he, Bool.false_and]
    · have hz : i.val = a.val.length := by omega
      simp [DomainNames.caseEqual, DomainNames.canonical, hz, ← hlen]

theorem case_equal_spec (a b : Slice U8) :
    domain_names.case_equal a b = ok (DomainNames.caseEqual a.val b.val) := by
  unfold domain_names.case_equal
  by_cases hlen : a.val.length = b.val.length
  · have he : Slice.len a = Slice.len b := by scalar_tac
    simp only [he, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    simpa using case_equal_loop_spec a b 0#usize hlen (by simp)
  · have hn : DomainNames.canonical a.val ≠ DomainNames.canonical b.val := by
      intro h
      have := congrArg List.length h
      simp only [DomainNames.canonical, List.length_map] at this
      exact hlen this
    simp [hlen, DomainNames.caseEqual, hn]

/-- The labelSyntax, octetCase and byteComparison obligations, with only
structural slice projection and Result-to-Option conversion at the boundary. -/
theorem comparison_obligations :
    (∀ l : Slice U8, Option.ofResult (domain_names.label_valid l) =
      some (DomainNames.labelValid l.val)) ∧
    (∀ b : U8, Option.ofResult (domain_names.fold_case b) =
      some (DomainNames.foldCase b)) ∧
    (∀ a b : Slice U8, Option.ofResult (domain_names.case_equal a b) =
      some (DomainNames.caseEqual a.val b.val)) := by
  exact ⟨fun l => by rw [label_valid_spec]; rfl,
    fun b => by rw [fold_case_spec]; rfl,
    fun a b => by rw [case_equal_spec]; rfl⟩

#print axioms fold_case_spec
#print axioms label_valid_spec
#print axioms case_equal_spec
#print axioms comparison_obligations

end DomainNameProofs
