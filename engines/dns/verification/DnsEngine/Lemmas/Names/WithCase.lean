import DnsEngine.Effect.Names.WithCase
import DnsEngine.Lemmas.Names.NameValid

/-! # Validity preservation of `names::Name::with_case`

`withCase` only modifies label body octets and preserves the wire length and
every label length octet, so `nameValid (withCase self case) = nameValid self`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Names

set_option autoImplicit false

namespace DnsEngineNames

private theorem withCaseLabel_len (a : Array U8 255#usize) (case : Array U8 32#usize)
    (at_ tag : Nat) :
    ∀ (n : Nat) (k : Nat) (out : names.Name), tag + 1 - k = n →
      (withCaseLabel a case out at_ tag k).len = out.len := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro k out hn
  rw [withCaseLabel]
  by_cases hle : k ≤ tag
  · simp only [hle, ↓reduceIte]
    rw [ih (tag + 1 - (k + 1)) (by omega) (k + 1) _ rfl]
    split <;> rfl
  · simp only [hle, ↓reduceIte]

private theorem withCaseLabel_wire_outside (a : Array U8 255#usize) (case : Array U8 32#usize)
    (at_ tag : Nat) :
    ∀ (n : Nat) (k : Nat) (out : names.Name), tag + 1 - k = n →
      ∀ j (hj : j < 255), j < at_ + k ∨ at_ + tag < j →
        (withCaseLabel a case out at_ tag k).wire.val[j]'(by
          rw [(withCaseLabel a case out at_ tag k).wire.property]; exact hj) =
        out.wire.val[j]'(by rw [out.wire.property]; exact hj) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro k out hn j hj hout
  rw [withCaseLabel]
  by_cases hle : k ≤ tag
  · simp only [hle, ↓reduceIte]
    rw [ih (tag + 1 - (k + 1)) (by omega) (k + 1) _ rfl j hj (by omega)]
    split
    · simp only [Std.Array.set_val_eq, UScalar.ofNatCore_val_eq,
        List.getElem_set_ne (show at_ + k ≠ j by omega)]
    · rfl
  · simp only [hle, ↓reduceIte]

theorem withCaseLoop_len (a : Array U8 255#usize) (case : Array U8 32#usize) (len : Nat) :
    ∀ (n : Nat) (at_ : Nat) (out : names.Name), len - at_ = n →
      (withCaseLoop a case out len at_).len = out.len := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro at_ out hn
  rw [withCaseLoop]
  by_cases hlt : at_ < len
  · simp only [hlt, ↓reduceDIte]
    by_cases ha : at_ < 255
    · simp only [ha, ↓reduceDIte]
      by_cases hz : (a.val[at_]'(by rw [a.property]; exact ha)).val = 0
      · simp only [hz, ↓reduceIte]
      · simp only [hz, ↓reduceIte]
        rw [ih (len - (at_ + (a.val[at_]'(by rw [a.property]; exact ha)).val + 1))
          (by omega) _ _ rfl]
        exact withCaseLabel_len a case at_ _ _ 1 out rfl
    · simp only [ha, ↓reduceDIte]
  · simp only [hlt, ↓reduceDIte]

private theorem withCaseLoop_wire_lt (a : Array U8 255#usize) (case : Array U8 32#usize)
    (len : Nat) :
    ∀ (n : Nat) (at_ : Nat) (out : names.Name), len - at_ = n →
      ∀ j (hj : j < 255), j < at_ →
        (withCaseLoop a case out len at_).wire.val[j]'(by
          rw [(withCaseLoop a case out len at_).wire.property]; exact hj) =
        out.wire.val[j]'(by rw [out.wire.property]; exact hj) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro at_ out hn j hj hjlt
  rw [withCaseLoop]
  by_cases hlt : at_ < len
  · simp only [hlt, ↓reduceDIte]
    by_cases ha : at_ < 255
    · simp only [ha, ↓reduceDIte]
      by_cases hz : (a.val[at_]'(by rw [a.property]; exact ha)).val = 0
      · simp only [hz, ↓reduceIte]
      · simp only [hz, ↓reduceIte]
        rw [ih (len - (at_ + (a.val[at_]'(by rw [a.property]; exact ha)).val + 1))
          (by omega) _ _ rfl j hj (by omega)]
        exact withCaseLabel_wire_outside a case at_ _ _ 1 out rfl j hj (by omega)
    · simp only [ha, ↓reduceDIte]
  · simp only [hlt, ↓reduceDIte]

private theorem withCaseLoop_valid (a : Array U8 255#usize) (case : Array U8 32#usize)
    (len : Nat) (hlen : len ≤ 255) :
    ∀ (n : Nat) (at_ : Nat) (out : names.Name), len - at_ = n →
      (∀ j (hj : j < 255), at_ ≤ j → j < len →
        out.wire.val[j]'(by rw [out.wire.property]; exact hj) =
          a.val[j]'(by rw [a.property]; exact hj)) →
      nameLabelsValid (((withCaseLoop a case out len at_).wire.val.take len).drop at_) =
        nameLabelsValid ((a.val.take len).drop at_) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro at_ out hn hagree
  have h255 : (255#usize).val = 255 := rfl
  by_cases hlt : at_ < len
  · have ha : at_ < 255 := by omega
    set tag := a.val[at_]'(by rw [a.property]; exact ha) with htag_def
    by_cases hz : tag.val = 0
    · have hres : withCaseLoop a case out len at_ = out := by
        rw [withCaseLoop]
        simp only [hlt, ha, ↓reduceDIte, ← htag_def, hz, ↓reduceIte]
      rw [hres]
      congr 1
      apply List.ext_getElem
      · simp [out.wire.property, a.property]
      · intro k hk1 hk2
        simp only [List.length_drop, List.length_take, out.wire.property, h255] at hk1
        simp only [List.getElem_drop, List.getElem_take]
        exact hagree (at_ + k) (by omega) (by omega) (by omega)
    · set out1 := withCaseLabel a case out at_ tag.val 1
      set at1 := at_ + tag.val + 1
      have hres : withCaseLoop a case out len at_ = withCaseLoop a case out1 len at1 := by
        rw [withCaseLoop]
        simp only [hlt, ha, ↓reduceDIte, ← htag_def, hz, ↓reduceIte]
        rfl
      rw [hres]
      set fin := withCaseLoop a case out1 len at1
      have hfin_len : fin.wire.val.length = 255 := by rw [fin.wire.property]; rfl
      have ha_len : a.val.length = 255 := by rw [a.property]; rfl
      have hfin_at : fin.wire.val[at_]'(by omega) = tag := by
        have h1 := withCaseLoop_wire_lt a case len _ at1 out1 rfl at_ ha (by omega)
        have h2 := withCaseLabel_wire_outside a case at_ tag.val _ 1 out rfl at_ ha (by omega)
        have h3 := hagree at_ ha (le_refl _) hlt
        exact h1.trans (h2.trans h3)
      have hat_fin : at_ < (fin.wire.val.take len).length := by simp [List.length_take, hfin_len]; omega
      have hat_a : at_ < (a.val.take len).length := by simp [List.length_take, ha_len]; omega
      rw [List.drop_eq_getElem_cons hat_fin, List.getElem_take, hfin_at, nameLabelsValid_cons]
      rw [List.drop_eq_getElem_cons hat_a, List.getElem_take, ← htag_def, nameLabelsValid_cons]
      simp only [hz, ↓reduceIte]
      by_cases h63 : 63 < tag.val
      · simp only [h63, ↓reduceIte]
      · simp only [h63, ↓reduceIte, List.drop_drop, show at_ + 1 + tag.val = at1 by omega]
        exact ih (len - at1) (by omega) at1 out1 rfl fun j hj hj1 hj2 => by
          have h2 := withCaseLabel_wire_outside a case at_ tag.val _ 1 out rfl j hj (by omega)
          exact h2.trans (hagree j hj (by omega) hj2)
  · have hnil1 : ((withCaseLoop a case out len at_).wire.val.take len).drop at_ = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]; omega
    have hnil2 : (a.val.take len).drop at_ = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]; omega
    rw [hnil1, hnil2]

/-- `withCase` preserves wire validity (`nameValid`). -/
theorem withCase_nameValid (self : names.Name) (case : Array U8 32#usize) :
    nameValid (withCase self case) = nameValid self := by
  unfold nameValid withCase
  rw [withCaseLoop_len self.wire case self.len.val _ 0 self rfl]
  have hlen : self.len.val ≤ 255 := by
    have hb := self.len.hBounds; simp only [UScalarTy.numBits] at hb; omega
  have h := withCaseLoop_valid self.wire case self.len.val hlen _ 0 self rfl (fun _ _ _ _ => rfl)
  simpa using h

/-- `names::Name::with_case` preserves valid wire encoding (`Dns.Name.Valid`). -/
theorem with_case_preserves_valid (self cased : names.Name) (case : Array U8 32#usize)
    (hwc : names.Name.with_case self case = ok cased)
    (hvalid : ∃ n : Dns.Name, Dns.Name.Valid n ∧
      (self.wire.val.take self.len.val).map (fun b : Std.U8 => UInt8.ofBitVec b.bv) =
        Dns.Name.flat n) :
    ∃ n : Dns.Name, Dns.Name.Valid n ∧
      (cased.wire.val.take cased.len.val).map (fun b : Std.U8 => UInt8.ofBitVec b.bv) =
        Dns.Name.flat n := by
  rw [with_case_eq, ok.injEq] at hwc
  subst hwc
  obtain ⟨r1, hr1, hiff1⟩ := name_valid_rfc self
  obtain ⟨r2, hr2, hiff2⟩ := name_valid_rfc (withCase self case)
  rw [name_valid_eq, ok.injEq] at hr1 hr2
  subst hr1; subst hr2
  rw [← hiff2, withCase_nameValid, hiff1]
  exact hvalid

private theorem xor32_foldCase_bv :
    ∀ b : BitVec 8,
      ((97 ≤ b.toNat ∧ b.toNat ≤ 122) ∨ (65 ≤ b.toNat ∧ b.toNat ≤ 90)) →
      Dns.foldCase (UInt8.ofBitVec (b ^^^ 32#8)) = Dns.foldCase (UInt8.ofBitVec b) := by
  decide

/-- `flipOctet` preserves every octet under RFC 1035 section 2.3.3 `Dns.foldCase`. -/
theorem flipOctet_foldCase (octet bits : U8) :
    Dns.foldCase (UInt8.ofBitVec (flipOctet octet bits).bv) =
      Dns.foldCase (UInt8.ofBitVec octet.bv) := by
  unfold flipOctet
  split
  · rename_i h
    have hletter : (97 ≤ octet.bv.toNat ∧ octet.bv.toNat ≤ 122) ∨
        (65 ≤ octet.bv.toNat ∧ octet.bv.toNat ≤ 90) := by
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨by scalar_tac, by scalar_tac⟩
      · right; exact ⟨by scalar_tac, by scalar_tac⟩
    exact xor32_foldCase_bv octet.bv hletter
  · rfl

private theorem withCaseLabel_foldCase (a : Array U8 255#usize) (case : Array U8 32#usize)
    (at_ tag : Nat) :
    ∀ (n : Nat) (k : Nat) (out : names.Name), tag + 1 - k = n →
      (∀ j (hj : j < 255),
        Dns.foldCase (UInt8.ofBitVec (out.wire.val[j]'(by rw [out.wire.property]; exact hj)).bv) =
          Dns.foldCase (UInt8.ofBitVec (a.val[j]'(by rw [a.property]; exact hj)).bv)) →
      ∀ j (hj : j < 255),
        Dns.foldCase (UInt8.ofBitVec ((withCaseLabel a case out at_ tag k).wire.val[j]'(by
            rw [(withCaseLabel a case out at_ tag k).wire.property]; exact hj)).bv) =
          Dns.foldCase (UInt8.ofBitVec (a.val[j]'(by rw [a.property]; exact hj)).bv) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro k out hn hfc j hj
  rw [withCaseLabel]
  by_cases hle : k ≤ tag
  · simp only [hle, ↓reduceIte]
    refine ih (tag + 1 - (k + 1)) (by omega) (k + 1) _ rfl (fun j' hj' => ?_) j hj
    by_cases hilt : at_ + k < 255
    · simp only [hilt, ↓reduceDIte, Std.Array.set_val_eq, UScalar.ofNatCore_val_eq]
      by_cases heq : at_ + k = j'
      · subst heq
        simp only [List.getElem_set_self]
        exact flipOctet_foldCase _ _
      · simp only [List.getElem_set_ne heq]
        exact hfc j' hj'
    · simp only [hilt, ↓reduceDIte]
      exact hfc j' hj'
  · simp only [hle, ↓reduceIte]
    exact hfc j hj

private theorem withCaseLoop_foldCase (a : Array U8 255#usize) (case : Array U8 32#usize)
    (len : Nat) :
    ∀ (n : Nat) (at_ : Nat) (out : names.Name), len - at_ = n →
      (∀ j (hj : j < 255),
        Dns.foldCase (UInt8.ofBitVec (out.wire.val[j]'(by rw [out.wire.property]; exact hj)).bv) =
          Dns.foldCase (UInt8.ofBitVec (a.val[j]'(by rw [a.property]; exact hj)).bv)) →
      ∀ j (hj : j < 255),
        Dns.foldCase (UInt8.ofBitVec ((withCaseLoop a case out len at_).wire.val[j]'(by
            rw [(withCaseLoop a case out len at_).wire.property]; exact hj)).bv) =
          Dns.foldCase (UInt8.ofBitVec (a.val[j]'(by rw [a.property]; exact hj)).bv) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro at_ out hn hfc j hj
  rw [withCaseLoop]
  by_cases hlt : at_ < len
  · simp only [hlt, ↓reduceDIte]
    by_cases ha : at_ < 255
    · simp only [ha, ↓reduceDIte]
      by_cases hz : (a.val[at_]'(by rw [a.property]; exact ha)).val = 0
      · simp only [hz, ↓reduceIte]
        exact hfc j hj
      · simp only [hz, ↓reduceIte]
        refine ih (len - (at_ + (a.val[at_]'(by rw [a.property]; exact ha)).val + 1))
          (by omega) _ _ rfl (fun j' hj' => ?_) j hj
        exact withCaseLabel_foldCase a case at_ _ _ 1 out rfl hfc j' hj'
    · simp only [ha, ↓reduceDIte]
      exact hfc j hj
  · simp only [hlt, ↓reduceDIte]
    exact hfc j hj

/-- `names::Name::with_case` preserves wire length and every wire octet under
RFC 1035 section 2.3.3 `Dns.foldCase`. -/
theorem with_case_preserves_foldCase (self cased : names.Name) (case : Array U8 32#usize)
    (hwc : names.Name.with_case self case = ok cased) :
    cased.len = self.len ∧
      ∀ i < cased.len.val,
        Dns.foldCase (UInt8.ofBitVec (cased.wire.val.getD i 0#u8).bv) =
          Dns.foldCase (UInt8.ofBitVec (self.wire.val.getD i 0#u8).bv) := by
  rw [with_case_eq, ok.injEq] at hwc
  subst hwc
  have hlen : (withCase self case).len = self.len :=
    withCaseLoop_len self.wire case self.len.val _ 0 self rfl
  refine ⟨hlen, fun i hi => ?_⟩
  have hi255 : i < 255 := by
    have hb := self.len.hBounds
    simp only [UScalarTy.numBits] at hb
    rw [hlen] at hi
    omega
  have hget1 : (withCase self case).wire.val.getD i 0#u8 =
      (withCase self case).wire.val[i]'(by rw [(withCase self case).wire.property]; exact hi255) := by
    simp [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [(withCase self case).wire.property]; exact hi255)]
  have hget2 : self.wire.val.getD i 0#u8 =
      self.wire.val[i]'(by rw [self.wire.property]; exact hi255) := by
    simp [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [self.wire.property]; exact hi255)]
  rw [hget1, hget2]
  exact withCaseLoop_foldCase self.wire case self.len.val _ 0 self rfl (fun _ _ => rfl) i hi255

end DnsEngineNames
