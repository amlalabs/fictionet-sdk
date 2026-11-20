import Asn1EngineSpec
import Asn1Codec
import FictionetProtoAsn1.Groups.asn1_mask_closure

open Aeneas Aeneas.Std Result fictionet_proto_asn1

/-!
The property the translated contents checker must have to refine the
protocol specification: `Asn1Spec.Engine.ContentsCheckCorrect`, stated over
the translated `Check`. It is a statement and has no proof yet. The Rust
checker does not meet it for TeletexString, UniversalString, BMPString,
escape sequences in UTF8String and IA5String, and second 60 of a
GeneralizedTime.
-/

namespace Asn1Codec

/-- Feed contents octets to the translated checker, then finish it. -/
noncomputable def checkFrom (rules : asn1.Rules) :
    asn1.Check → List U8 → Result (core.result.Result Unit asn1.Error)
  | check, [] => asn1.Check.finish check rules
  | check, octet :: rest => do
    let (result, next) ← asn1.Check.advance_byte check octet rules
    match result with
    | .Ok _ => checkFrom rules next rest
    | .Err error => ok (.Err error)

/-- The translated checker's verdict on the whole contents of one primitive
element under DER. -/
noncomputable def checkContents (tag : asn1.Tag) (contents : List U8) :
    Result (core.result.Result Unit asn1.Error) := do
  let check ← asn1.Check.new tag
  checkFrom .Der check contents

/-- Engine refines protocol specification, for the contents of a primitive
universal element under DER: the translated checker accepts only contents
of a value (`Asn1Spec.PrimDecodes`), and accepts all such contents within
the engine's limits. -/
def CheckRefines : Prop :=
  ∀ (tag : asn1.Tag) (contents : List U8) (kind : Asn1Spec.PrimKind),
    tag.class = .Universal → Asn1Spec.Engine.primKind tag.number.val = some kind →
    (checkContents tag contents = ok (.Ok ()) →
      ∃ value, Asn1Spec.PrimDecodes kind (contents.map fun octet => UInt8.ofNat octet.val) value) ∧
    (Asn1Spec.Engine.ContentsWithinLimits tag.number.val
        (contents.map fun octet => UInt8.ofNat octet.val) →
      (∃ value,
        Asn1Spec.PrimDecodes kind (contents.map fun octet => UInt8.ofNat octet.val) value) →
      checkContents tag contents = ok (.Ok ()))

end Asn1Codec
