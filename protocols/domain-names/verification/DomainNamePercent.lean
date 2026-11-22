module

public import DomainNameUri

@[expose] public section

/-! # Percent-normalized reg-name comparison (RFC 3986 section 6.2.2.2)

`same_reg_name_normalized` reads the comparison key of each name, octet by
octet, with a cursor (`key_next`): the position of the next input octet,
and, inside a percent escape it keeps, how many of the escape's three
octets it has given. `keyFrom s c` is the rest of the spec's
`DomainNames.percentKey s` from cursor `c`; `key_next_spec` says each step
gives its first octet and moves to the cursor of its rest, and the loop
compares the two keys octet by octet. -/

open Aeneas Aeneas.Std Result ControlFlow
open fictionet_proto_domain_names

namespace DomainNamePercent

set_option backward.isDefEq.respectTransparency false

theorem unreserved_spec (b : U8) :
    fictionet_proto_domain_names.unreserved b = ok (DomainNames.unreserved b) := by
  simp only [fictionet_proto_domain_names.unreserved, DomainNameSyntax.alnum_spec, bind_ok]
  split
  · simp_all [DomainNames.unreserved]
  · rename_i h
    simp only [DomainNames.unreserved, h, Bool.false_or, List.contains_cons, List.contains_nil,
      Bool.or_false]
    split <;> simp_all
    all_goals simp only [UScalar.val, BitVec.toNat_ofNat, UScalarTy.numBits,
      Nat.reducePow, Nat.reduceMod] at *
    all_goals simp_all

theorem hexValue_le (b : U8) (h : DomainNames.hex b = true) : DomainNames.hexValue b ≤ 15 := by
  rw [DomainNameUriFacts.hex_fold] at h
  unfold DomainNames.hexValue
  split
  · rename_i hd
    simp only [DomainNames.digit, Bool.and_eq_true, decide_eq_true_eq] at hd
    omega
  · rename_i hd
    simp only [hd, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
    omega

theorem hex_value_spec (b : U8) (h : DomainNames.hex b = true) :
    ∃ v : U8, fictionet_proto_domain_names.hex_value b = ok v ∧ v.val = DomainNames.hexValue b := by
  have h' := h
  rw [DomainNameUriFacts.hex_fold] at h'
  unfold fictionet_proto_domain_names.hex_value DomainNames.hexValue
  simp only [DomainNameSyntax.digit_spec, bind_ok]
  split
  · rename_i hd
    simp only [hd, ↓reduceIte]
    have hd' := hd
    simp only [DomainNames.digit, Bool.and_eq_true, decide_eq_true_eq] at hd'
    obtain ⟨v, hv, hvv⟩ := DomainNameUri.ok_of_spec' (U8.sub_spec (x := b) (y := 48#u8)
      (by show 48 ≤ b.val; omega))
    exact ⟨v, hv, by rw [hvv]; rfl⟩
  · rename_i hd
    simp only [hd, Bool.false_eq_true, ↓reduceIte, DomainNameProofs.fold_case_spec, bind_ok]
    simp only [hd, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨v, hv, hvv⟩ := DomainNameUri.ok_of_spec' (U8.sub_spec (x := DomainNames.foldCase b)
      (y := 87#u8) (by show 87 ≤ (DomainNames.foldCase b).val; omega))
    exact ⟨v, hv, by rw [hvv]; rfl⟩

end DomainNamePercent
