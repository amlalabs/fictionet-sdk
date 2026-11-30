import X509.Facts.CrlParser
import X509.Facts.CrlValidation

section

/-!
# The CRL encoder and CRL processing contracts are satisfiable

* `refCrlEncode_meets_spec`: the encoder that outputs the CRL's encoding
  exactly when the CRL conforms meets `CrlEncoderSpec` (RFC 5280 5).
* `crlStatus_meets_spec`: the section 6.3 procedure `crlStatus` meets
  `CrlProcessingSpec` (RFC 5280 6.3: "functionally equivalent to the
  external behavior resulting from this procedure").
-/

namespace X509Spec
namespace Properties

open Crl

open Classical in
/-- Encode the CRL exactly when it conforms. -/
noncomputable def refCrlEncode (ctx : CrlIssuanceContext) : Option Bytes :=
  if CrlConforming ctx then some ctx.current.parsed.encode else none

theorem refCrlEncode_meets_spec : CrlEncoderSpec refCrlEncode := by
  intro ctx
  unfold refCrlEncode
  by_cases h : CrlConforming ctx
  · simp [h]
  · simp [h]

theorem crlStatus_meets_spec : CrlProcessingSpec crlStatus := fun _ _ _ => rfl

end Properties
end X509Spec

end
