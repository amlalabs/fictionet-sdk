module

public import DomainNamesProofs.Effect.Uri
public import DomainNamesProofs.Lemmas.Syntax
public import DomainNamesProofs.Lemmas.UriFacts

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open fictionet_proto_domain_names
open DomainNamesProofs.Effect

namespace DomainNameUri

set_option backward.isDefEq.respectTransparency false

theorem isHex_eq (b : U8) : isHex b = DomainNames.hex b := by
  rw [DomainNameUriFacts.hex_fold]; rfl

theorem hexVal_eq (b : U8) : hexVal b = DomainNames.hexValue b := rfl

theorem isRegNameChar_eq (b : U8) :
    isRegNameChar b = (DomainNames.unreserved b || DomainNames.subDelimiter b) := by
  have hbeq : ∀ c : U8, (b == c) = (b.val == c.val) := fun c => by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩
  unfold isRegNameChar DomainNames.unreserved DomainNames.subDelimiter
  rw [DomainNameSyntax.isAlnum_eq]
  cases DomainNames.alnum b with
  | true => simp
  | false =>
    simp only [Bool.false_or, List.contains_cons, List.contains_nil, Bool.or_false, hbeq,
      UScalar.ofNatCore_val_eq, Bool.or_assoc]

theorem isRegName_eq (s : List U8) : isRegName s = DomainNames.regName s := by
  generalize hk : s.length = k
  induction k using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    cases s with
    | nil => rfl
    | cons b rest =>
      unfold isRegName DomainNames.regName
      by_cases hp : (b.val == 37) = true
      · simp only [hp, ↓reduceIte]
        cases rest with
        | nil => rfl
        | cons hi r1 =>
          cases r1 with
          | nil => rfl
          | cons lo tail =>
            simp only [isHex_eq, ih tail.length (by simp at hk; omega) tail rfl]
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, isRegNameChar_eq,
          ih rest.length (by simp at hk; omega) rest rfl]

theorem hex_spec (b : U8) : fictionet_proto_domain_names.hex b = ok (DomainNames.hex b) := by
  rw [hex_effect, isHex_eq]

/-- RFC 3986 section 2.1: the value of a validated hexadecimal digit, which
`hex` accepts; the translated `hex_value` reads it with no overflow. -/
theorem hex_value_spec (b : U8) (h : DomainNames.hex b = true) :
    ∃ v : U8, fictionet_proto_domain_names.hex_value b = ok v ∧
      v.val = DomainNames.hexValue b :=
  hex_value_effect b (by rwa [isHex_eq])

theorem reg_name_character_spec (b : U8) :
    fictionet_proto_domain_names.reg_name_character b =
      ok (DomainNames.unreserved b || DomainNames.subDelimiter b) := by
  rw [reg_name_character_effect, isRegNameChar_eq]

theorem reg_name_spec (s : Slice U8) :
    fictionet_proto_domain_names.reg_name s = ok (DomainNames.regName s.val) := by
  rw [reg_name_effect, isRegName_eq]

theorem same_reg_name_spec (a b : Slice U8) :
    fictionet_proto_domain_names.same_reg_name a b =
      ok (DomainNames.sameRegName .caseOnly a.val b.val) := by
  rw [same_reg_name_effect, isRegName_eq, isRegName_eq]
  rfl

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
