import X509.Facts.PathExamples
import X509.Facts.PathUse

section

/-!
# The path validation contract is satisfiable, and rejecting every path breaks it

RFC 5280 6 and 6.1: "A conforming implementation MUST include an X.509
path processing procedure that is functionally equivalent to the external
behavior of this algorithm." `PathValidatorSpec cfg aug check` states it,
with the further limits section 6.2 allows as `aug`.

* `pathValidatorSpec_satisfiable`: for every configuration there is a
  validator that meets the contract with no further limit (the reference
  `validate` of `X509PathSpec`).
* `pathRejectAll_fails`: a validator that fails every path does not meet the
  contract with no further limit: the one-certificate path of
  `X509PathExamples` validates.
* `pathRejectAll_meets_empty_augmentation`: it does meet the contract when the
  augmentation keeps no path. RFC 5280 6.2 lets an implementation "further
  limit the set of valid certification paths" and states no lower bound,
  so this is what the RFC says; it is reported, not changed.
-/

namespace X509Spec
namespace Properties

open Path

theorem pathValidatorSpec_satisfiable (cfg : Config) :
    ∃ check, PathValidatorSpec cfg Augmentation.none check :=
  ⟨validate cfg, validate_meets_spec cfg⟩

open Path.Examples in
/-- RFC 5280 6.1: some path validates under the example configuration. -/
theorem example_path_validates :
    ∃ path result, Validates config anchor (day 2) path result := by
  obtain ⟨result, ok, -⟩ := accepts_at_notAfter
  exact ⟨_, result, validate_ok_iff.mp ok⟩

open Path.Examples in
/-- A validator that fails every path does not meet the contract of
sections 6 and 6.1 when no further limit applies. -/
theorem pathRejectAll_fails (reason : TrustAnchor → DateTime → Candidate → Failure) :
    ¬ PathValidatorSpec config Augmentation.none (fun a t p => .error (reason a t p)) := by
  intro h
  obtain ⟨path, result, hv⟩ := example_path_validates
  have := (h anchor (day 2) path result).mpr ⟨hv, trivial⟩
  cases this

/-- RFC 5280 6.2 lets the further limits exclude every path; a validator that
fails every path then meets the contract. -/
theorem pathRejectAll_meets_empty_augmentation (cfg : Config)
    (reason : TrustAnchor → DateTime → Candidate → Failure) :
    PathValidatorSpec cfg ⟨fun _ _ _ _ => False⟩ (fun a t p => .error (reason a t p)) := by
  intro anchor time path result
  simp

end Properties
end X509Spec

end
