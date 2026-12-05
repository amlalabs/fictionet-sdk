module

public import DomainNamesProofs.Lemmas.Syntax
public import DomainNamesProofs.Lemmas.UriFacts

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open fictionet_proto_domain_names

namespace DomainNameUri

set_option backward.isDefEq.respectTransparency false

theorem hex_spec (b : U8) : fictionet_proto_domain_names.hex b = ok (DomainNames.hex b) := by
  rw [DomainNameUriFacts.hex_fold]
  simp only [fictionet_proto_domain_names.hex, DomainNameSyntax.digit_spec, DomainNameProofs.fold_case_spec,
    bind_ok]
  split
  · simp_all
  · split
    · rename_i h
      have hv : (DomainNames.foldCase b).val < 97 := by scalar_tac
      simp_all
    · rename_i h
      have hv : 97 ≤ (DomainNames.foldCase b).val := by scalar_tac
      simp only [hv, decide_true, Bool.true_and]
      congr 2
      scalar_tac

/-- RFC 3986 section 2.1: the value of a validated hexadecimal digit, which
`hex` accepts; the translated `hex_value` reads it with no overflow. -/
theorem hex_value_spec (b : U8) (h : DomainNames.hex b = true) :
    ∃ v : U8, fictionet_proto_domain_names.hex_value b = ok v ∧
      v.val = DomainNames.hexValue b := by
  unfold fictionet_proto_domain_names.hex_value
  rw [DomainNameSyntax.digit_spec]
  simp only [bind_ok]
  by_cases hd : DomainNames.digit b = true
  · have hdb : 48 ≤ b.val ∧ b.val ≤ 57 := by
      simpa [DomainNames.digit] using hd
    obtain ⟨v, hv, hvv⟩ : ∃ v, b - 48#u8 = ok v ∧ v.val = b.val - 48 := by
      have hs := U8.sub_spec (x := b) (y := 48#u8) (by scalar_tac)
      cases he : b - 48#u8 <;> simp_all
    refine ⟨v, ?_, ?_⟩
    · simp only [hd, ↓reduceIte, hv]
    · rw [hvv]
      simp [DomainNames.hexValue, hd]
  · have hr : 97 ≤ (DomainNames.foldCase b).val ∧ (DomainNames.foldCase b).val ≤ 102 := by
      rw [DomainNameUriFacts.hex_fold] at h
      simp only [hd, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h
    simp only [DomainNameProofs.fold_case_spec, bind_ok]
    obtain ⟨v, hv, hvv⟩ : ∃ v, DomainNames.foldCase b - 87#u8 = ok v ∧
        v.val = (DomainNames.foldCase b).val - 87 := by
      have hs := U8.sub_spec (x := DomainNames.foldCase b) (y := 87#u8) (by scalar_tac)
      cases he : DomainNames.foldCase b - 87#u8 <;> simp_all
    refine ⟨v, ?_, ?_⟩
    · simp only [hd, Bool.false_eq_true, ↓reduceIte, hv]
    · rw [hvv]
      simp [DomainNames.hexValue, hd]

theorem reg_name_character_spec (b : U8) :
    fictionet_proto_domain_names.reg_name_character b =
      ok (DomainNames.unreserved b || DomainNames.subDelimiter b) := by
  simp only [fictionet_proto_domain_names.reg_name_character, DomainNameSyntax.alnum_spec, bind_ok]
  split
  · simp_all [DomainNames.unreserved]
  · rename_i h
    simp only [DomainNames.unreserved, DomainNames.subDelimiter, h, Bool.false_or,
      List.contains_cons, List.contains_nil, Bool.or_false]
    split <;> simp_all
    all_goals simp only [UScalar.val, BitVec.toNat_ofNat, UScalarTy.numBits,
      Nat.reducePow, Nat.reduceMod] at *
    all_goals simp_all

theorem reg_name_loop_body_spec (s : Slice U8) (i : Usize) :
    fictionet_proto_domain_names.reg_name_loop.body s i =
      if h : i.val < s.val.length then
        if s.val[i.val].val = 37 then
          if room : i.val + 3 ≤ s.val.length then
            if DomainNames.hex s.val[i.val + 1] && DomainNames.hex s.val[i.val + 2] then
              do let j ← i + 3#usize; ok (cont j)
            else ok (done false)
          else ok (done false)
        else if DomainNames.unreserved s.val[i.val] || DomainNames.subDelimiter s.val[i.val] then
          do let j ← i + 1#usize; ok (cont j)
        else ok (done false)
      else ok (done true) := by
  unfold fictionet_proto_domain_names.reg_name_loop.body
  by_cases h : i.val < s.val.length
  · have hi : i < Slice.len s := by scalar_tac
    have hx : Slice.index_usize s i = ok s.val[i.val] := by
      have hs := Slice.index_usize_spec s i h
      cases he : Slice.index_usize s i <;> simp_all
    simp only [h, hi, ↓reduceDIte, ↓reduceIte, hx, bind_ok]
    by_cases hp : s.val[i.val].val = 37
    · have hp' : s.val[i.val] = 37#u8 := by scalar_tac
      obtain ⟨room, hr, hrv⟩ : ∃ room, Slice.len s - i = ok room ∧
          room.val = s.val.length - i.val := by
        have hs := Usize.sub_spec (x := Slice.len s) (y := i) (by scalar_tac)
        cases he : Slice.len s - i <;> simp_all
      simp only [hp', show (37#u8).val = 37 from rfl, ↓reduceIte, hr, bind_ok]
      by_cases enough : i.val + 3 ≤ s.val.length
      · have hr' : ¬ room < 3#usize := by scalar_tac
        simp only [enough, ↓reduceDIte, hr', ↓reduceIte]
        obtain ⟨j, hj, hjv⟩ : ∃ j, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
          have hs := Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac)
          cases he : i + 1#usize <;> simp_all
        obtain ⟨k, hk, hkv⟩ : ∃ k, i + 2#usize = ok k ∧ k.val = i.val + 2 := by
          have hs := Usize.add_spec (x := i) (y := 2#usize) (by scalar_tac)
          cases he : i + 2#usize <;> simp_all
        have hy : Slice.index_usize s j = ok s.val[i.val + 1] := by
          have hs := Slice.index_usize_spec s j (by scalar_tac)
          cases he : Slice.index_usize s j <;> simp_all
        have hz : Slice.index_usize s k = ok s.val[i.val + 2] := by
          have hs := Slice.index_usize_spec s k (by scalar_tac)
          cases he : Slice.index_usize s k <;> simp_all
        simp only [hj, hk, hy, hz, hex_spec, bind_ok]
        split <;> simp_all
      · have hr' : room < 3#usize := by scalar_tac
        simp only [enough, ↓reduceDIte, hr', ↓reduceIte]
    · have hp' : s.val[i.val] ≠ 37#u8 := by scalar_tac
      simp only [hp, hp', ↓reduceIte, reg_name_character_spec, bind_ok]
  · have hi : ¬ i < Slice.len s := by scalar_tac
    simp only [h, hi, ↓reduceDIte, ↓reduceIte]

theorem reg_name_loop_spec (s : Slice U8) (i : Usize) (hi : i.val ≤ s.val.length) :
    fictionet_proto_domain_names.reg_name_loop s i = ok (DomainNames.regName (s.val.drop i.val)) := by
  generalize hk : s.val.length - i.val = k
  induction k using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    rw [fictionet_proto_domain_names.reg_name_loop, loop, reg_name_loop_body_spec,
      DomainNameUriFacts.regName_at]
    by_cases h : i.val < s.val.length
    · simp only [h, ↓reduceDIte]
      by_cases hp : s.val[i.val].val = 37
      · simp only [hp, ↓reduceIte]
        by_cases enough : i.val + 3 ≤ s.val.length
        · simp only [enough, ↓reduceDIte]
          by_cases hh : (DomainNames.hex s.val[i.val + 1] &&
              DomainNames.hex s.val[i.val + 2]) = true
          · obtain ⟨j, hj, hjv⟩ : ∃ j, i + 3#usize = ok j ∧ j.val = i.val + 3 := by
              have hs := Usize.add_spec (x := i) (y := 3#usize) (by scalar_tac)
              cases he : i + 3#usize <;> simp_all
            simp only [hh, ↓reduceIte, Bool.true_and, hj, bind_ok]
            rw [← fictionet_proto_domain_names.reg_name_loop,
              ih (s.val.length - j.val) (by omega) j (by omega) rfl, hjv]
          · simp [Bool.eq_false_iff.mpr hh]
        · simp [enough]
      · simp only [hp, ↓reduceIte]
        by_cases hc : (DomainNames.unreserved s.val[i.val] ||
            DomainNames.subDelimiter s.val[i.val]) = true
        · obtain ⟨j, hj, hjv⟩ : ∃ j, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
            have hs := Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac)
            cases he : i + 1#usize <;> simp_all
          simp only [hc, ↓reduceIte, Bool.true_and, hj, bind_ok]
          rw [← fictionet_proto_domain_names.reg_name_loop,
            ih (s.val.length - j.val) (by omega) j (by omega) rfl, hjv]
        · simp [Bool.eq_false_iff.mpr hc]
    · simp [h]

theorem reg_name_spec (s : Slice U8) :
    fictionet_proto_domain_names.reg_name s = ok (DomainNames.regName s.val) := by
  simpa [fictionet_proto_domain_names.reg_name] using reg_name_loop_spec s 0#usize (by simp)

theorem same_reg_name_spec (a b : Slice U8) :
    fictionet_proto_domain_names.same_reg_name a b =
      ok (DomainNames.sameRegName .caseOnly a.val b.val) := by
  simp only [fictionet_proto_domain_names.same_reg_name, reg_name_spec, DomainNameProofs.case_equal_spec,
    bind_ok, DomainNames.sameRegName]
  split
  · split <;> simp_all
  · simp_all

theorem registered_name_obligations :
    (∀ s : Slice U8, Option.ofResult (fictionet_proto_domain_names.reg_name s) =
      some (DomainNames.regName s.val)) ∧
    (∀ a b : Slice U8, Option.ofResult (fictionet_proto_domain_names.same_reg_name a b) =
      some (DomainNames.sameRegName .caseOnly a.val b.val)) := by
  exact ⟨fun s => by rw [reg_name_spec]; rfl,
    fun a b => by rw [same_reg_name_spec]; rfl⟩

#print axioms reg_name_spec
#print axioms same_reg_name_spec
#print axioms registered_name_obligations

end DomainNameUri
