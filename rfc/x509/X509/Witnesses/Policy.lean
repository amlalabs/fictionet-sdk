import Asn1.Witnesses.Fixtures
import X509.Witnesses.Fixtures

section

namespace X509Spec.Path.Examples
/-- Mapping preserves the originating issuer-domain policy at wrap-up.
An unrelated user policy does not match the surviving mapped branch. -/
theorem accepts_mapped_policy :
    let ca := processPolicies alphabet rootPolicy [red, blue] true
    let mapped := applyMappings alphabet ca [(red, gold)] true
    let target := processPolicies alphabet mapped [gold] true
    userPolicies [target, mapped, rootPolicy] [red, blue] = [red] := by decide +kernel

theorem inhibits_mapping :
    let ca := processPolicies alphabet rootPolicy [red] true
    let mapped := applyMappings alphabet ca [(red, gold)] false
    processPolicies alphabet mapped [gold] true = [] := by decide +kernel

theorem any_policy_respects_inhibition :
    processPolicies alphabet rootPolicy [oidAnyPolicy] false = [] ∧
    userPolicies [processPolicies alphabet rootPolicy [oidAnyPolicy] true, rootPolicy]
      [red, gold] = [red, gold] := by decide +kernel

theorem fallback_is_global :
    let previous : PolicyLevel := [rootPolicy.headD ⟨⟨[]⟩, [], []⟩, ⟨red, [gold], [oidAnyPolicy]⟩]
    processPolicies alphabet previous [gold] true = [⟨gold, [gold], [red]⟩] := by decide +kernel

end X509Spec.Path.Examples

end
