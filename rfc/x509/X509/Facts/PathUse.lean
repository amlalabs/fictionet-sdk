import X509.Facts.PathProofs
import X509.Spec.PathUse

section

namespace X509Spec.Path
open Classical
/- RFC text (verbatim):
RFC 5280 6.1:
   This text describes an algorithm for X.509 path processing.  A
   conforming implementation MUST include an X.509 path processing
   procedure that is functionally equivalent to the external behavior of
   this algorithm.  However, support for some of the certificate
   extensions processed in this algorithm are OPTIONAL for compliant
   implementations.  Clients that do not support these extensions MAY
   omit the corresponding steps in the path validation algorithm.
-/
/-- The algorithm `validate` is a path validator with no further limit. -/
theorem validate_meets_spec (cfg : Config) : PathValidatorSpec cfg Augmentation.none (validate cfg) := by
  intro anchor time path result
  simp [Augmentation.none, validate_ok_iff]

end X509Spec.Path

end
