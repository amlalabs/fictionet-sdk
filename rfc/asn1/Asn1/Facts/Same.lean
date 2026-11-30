import Asn1.Facts.Satisfiable
import Asn1.Spec.Same

section

set_option autoImplicit false
namespace Asn1Spec
theorem sameItems_refl (s : Schema) : ∀ (vs : List Value), SameItems s vs vs
  | [] => SameItems.nil
  | _ :: vs => SameItems.cons SameValue.refl (sameItems_refl s vs)

theorem sameFields_refl : ∀ (fs : List (Schema × Presence)) (vs : List (Option Value)),
    vs.length = fs.length → SameFields fs vs vs
  | [], [], _ => SameFields.nil
  | (_, _) :: fs, none :: vs, h => SameFields.none (sameFields_refl fs vs (by simpa using h))
  | (_, _) :: fs, some _ :: vs, h =>
    SameFields.some SameValue.refl (sameFields_refl fs vs (by simpa using h))

/-- `SameValue s` is an equivalence on values, for every schema `s`. -/
theorem sameValue_equivalence (s : Schema) : Equivalence (SameValue s) :=
  ⟨fun _ => SameValue.refl, SameValue.symm, SameValue.trans⟩

end Asn1Spec

end
