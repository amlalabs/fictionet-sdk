import Asn1.Facts.ProtoSpec
import Library
import FictionetProtoAsn1

/-!
# The DER SET order check meets X.680 8.6

`Open::admit`, the check a constructed frame of the `Value` parser makes on
each child's tag, against `Asn1Spec.Tag.lt` (X.680 8.6, the canonical tag
order X.690 10.3 requires of a SET's components under DER): in a frame
ordered as a SET, a child is admitted exactly when its tag comes after the
previous child's tag, and refused with `SetOrder` otherwise.
-/

open Aeneas Aeneas.Std Result fictionet_proto_asn1

namespace Asn1SetOrder

/-- The class discriminant `Open::admit` compares, as the spec's class bits. -/
theorem disc_bits (c : asn1.Class) :
    (IScalar.hcast .U8 (asn1.Class.read_discriminant c)).val =
      (Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant c).val.toNat).bits := by
  cases c <;> simp [asn1.Class.read_discriminant, IScalar.hcast_val_eq, Asn1Spec.TagClass.ofBits,
    Asn1Spec.TagClass.bits]

theorem bits_inj (x y : Asn1Spec.TagClass) : x = y ↔ x.bits = y.bits := by
  cases x <;> cases y <;> simp [Asn1Spec.TagClass.bits]

/-- X.680 8.6 and X.690 10.3. In a frame of the translated `Value` parser
that holds a SET's components in canonical order (`ordered`), under DER,
whose previous child had tag `p`, a child with tag `t` is admitted exactly
when `Asn1Spec.Tag.lt` puts `t` after `p`, and is refused with `SetOrder`
otherwise. -/
theorem set_order_rfc (o : asn1.Open) (p t : asn1.Tag)
    (hstr : asn1.Tag.string o.tag = ok false) (hord : o.ordered = true)
    (hprev : o.previous = some p) :
    ∃ r o', asn1.Open.admit o t .Der = ok (r, o') ∧
      (r = .Ok () ↔ Asn1Spec.Tag.lt
        ⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant p.class).val.toNat, p.number.val⟩
        ⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant t.class).val.toNat, t.number.val⟩) ∧
      (r ≠ .Ok () → r = .Err .SetOrder) := by
  have hD : asn1.Rules.Insts.CoreCmpPartialEqRules.eq .Der .Der = ok true := by
    simp [asn1.Rules.Insts.CoreCmpPartialEqRules.eq]
  simp only [asn1.Open.admit, hstr, hprev, hD, hord, bind_ok, lift, Bool.false_eq_true,
    ↓reduceIte, Bool.true_and]
  have hp : (IScalar.hcast .U8 (read_discriminant p.class)).val =
      (Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant p.class).val.toNat).bits :=
    disc_bits p.class
  have ht : (IScalar.hcast .U8 (read_discriminant t.class)).val =
      (Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant t.class).val.toNat).bits :=
    disc_bits t.class
  generalize IScalar.hcast .U8 (read_discriminant p.class) = B at hp ⊢
  generalize IScalar.hcast .U8 (read_discriminant t.class) = A at ht ⊢
  have hlt : Asn1Spec.Tag.lt
      ⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant p.class).val.toNat, p.number.val⟩
      ⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant t.class).val.toNat, t.number.val⟩ ↔
      (B.val < A.val ∨ (B.val = A.val ∧ p.number.val < t.number.val)) := by
    simp only [Asn1Spec.Tag.lt, bits_inj, hp, ht]
  by_cases hc : B > A ∨ (B = A ∧ p.number ≥ t.number)
  · have hc' : (decide (B > A) || (decide (B = A) && decide (p.number ≥ t.number))) = true := by
      simpa using hc
    have hc2 : A.val < B.val ∨ (B.val = A.val ∧ t.number.val ≤ p.number.val) := by
      rcases hc with h | ⟨h1, h2⟩
      · left; scalar_tac
      · right; exact ⟨by rw [h1], by scalar_tac⟩
    have hrun : (B ≤ A → B = A ∧ t.number.val ≤ p.number.val) := by
      intro h
      rcases hc2 with h2 | ⟨h2, h3⟩
      · have : B.val ≤ A.val := by scalar_tac
        omega
      · exact ⟨UScalar.eq_of_val_eq h2, h3⟩
    refine ⟨.Err .SetOrder, { o with ordered := true, previous := some p }, by simpa using hrun,
      ?_, fun _ => rfl⟩
    rw [hlt]
    constructor
    · intro h; cases h
    · intro h; exfalso; omega
  · have hc' : (decide (B > A) || (decide (B = A) && decide (p.number ≥ t.number))) = false := by
      simpa using hc
    have hc2 : ¬ (A.val < B.val ∨ (B.val = A.val ∧ t.number.val ≤ p.number.val)) := by
      simp only [not_or, not_and] at hc
      intro h
      rcases h with h | ⟨h1, h2⟩
      · exact hc.1 (by scalar_tac)
      · exact hc.2 (UScalar.eq_of_val_eq h1) (by scalar_tac)
    have hrun : B.val ≤ A.val ∧ (B = A → p.number.val < t.number.val) := by
      refine ⟨by omega, fun hBA => ?_⟩
      have : B.val = A.val := by rw [hBA]
      omega
    refine ⟨.Ok (), { o with ordered := true, previous := some t }, by simpa using hrun, ?_,
      fun h => absurd rfl h⟩
    rw [hlt]
    simp only [true_iff]
    omega

#print axioms set_order_rfc

end Asn1SetOrder
