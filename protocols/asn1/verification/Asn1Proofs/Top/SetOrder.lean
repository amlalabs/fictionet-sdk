import Asn1.Facts.ProtoSpec
import Library
import Asn1Proofs.Effect.Base

/-!
# The DER SET order check meets X.680 8.6

`Open::admit`, the check a constructed frame of the `Value` parser makes on
each child's tag, against `Asn1Spec.Tag.lt` (X.680 8.6, the canonical tag
order X.690 10.3 requires of a SET's components under DER): in a frame
ordered as a SET, a child is admitted exactly when its tag comes after the
previous child's tag, and refused with `SetOrder` otherwise.
-/

open Aeneas Aeneas.Std Result fictionet_proto_asn1 Asn1Proofs.Effect

namespace Asn1SetOrder

/-- The class discriminant `Open::admit` compares, as the spec's class bits. -/
theorem disc_bits (c : asn1.Class) :
    (IScalar.hcast .U8 (asn1.Class.read_discriminant c)).val =
      (Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant c).val.toNat).bits := by
  rw [IScalar.hcast_val_eq, class_disc_val c]
  cases c <;> decide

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
  have heff := open_admit_der_effect o p t hstr hord hprev
  dsimp only at heff
  have hlt : Asn1Spec.Tag.lt
      ⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant p.class).val.toNat, p.number.val⟩
      ⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant t.class).val.toNat, t.number.val⟩ ↔
      ((IScalar.hcast .U8 (asn1.Class.read_discriminant p.class)).val <
          (IScalar.hcast .U8 (asn1.Class.read_discriminant t.class)).val ∨
        ((IScalar.hcast .U8 (asn1.Class.read_discriminant p.class)).val =
          (IScalar.hcast .U8 (asn1.Class.read_discriminant t.class)).val ∧
          p.number.val < t.number.val)) := by
    simp only [Asn1Spec.Tag.lt, bits_inj, disc_bits]
  by_cases hc : (IScalar.hcast .U8 (asn1.Class.read_discriminant p.class)).val <
      (IScalar.hcast .U8 (asn1.Class.read_discriminant t.class)).val ∨
    ((IScalar.hcast .U8 (asn1.Class.read_discriminant p.class)).val =
      (IScalar.hcast .U8 (asn1.Class.read_discriminant t.class)).val ∧
      p.number.val < t.number.val)
  · simp only [hc, ↓reduceIte] at heff
    exists .Ok (), { o with ordered := true, previous := some t }
    refine ⟨heff, ?_, fun h => absurd rfl h⟩
    rw [hlt]; exact ⟨fun _ => hc, fun _ => rfl⟩
  · simp only [hc, ↓reduceIte] at heff
    exists .Err .SetOrder, { o with ordered := true, previous := some p }
    refine ⟨heff, ?_, fun _ => rfl⟩
    rw [hlt]; exact ⟨fun h => (by cases h), fun h => absurd h hc⟩

#print axioms set_order_rfc

end Asn1SetOrder
