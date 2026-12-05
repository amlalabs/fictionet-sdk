import DomainNamesProofs.Lemmas.Host

open Aeneas Aeneas.Std Result ControlFlow
open fictionet_proto_domain_names
open DomainNamesProofs.Effect

namespace DomainNameIdentity

set_option backward.isDefEq.respectTransparency false

theorem digits_spec (s : Slice U8) :
    fictionet_proto_domain_names.digits s = ok (!s.val.isEmpty && s.val.all DomainNames.digit) :=
  digits_effect s

/-- RFC 1123 section 2.1's "#": a nonempty run of digits, whatever its value. -/
theorem quad_form_spec (s : Slice U8) :
    fictionet_proto_domain_names.quad_part s .Form =
      ok ((fun p : Wire.Bytes => !p.isEmpty && p.all DomainNames.digit) s.val) :=
  quad_part_effect s .Form

theorem dotted_form_spec (s : Slice U8) :
    fictionet_proto_domain_names.dotted_quad s .Form = ok (DomainNames.dottedDecimalForm s.val) := by
  rw [dotted_quad_effect, DomainNameSyntax.isDottedQuad_form_eq]

theorem dotted_address_spec (s : Slice U8) :
    fictionet_proto_domain_names.dotted_quad s .Address = ok (DomainNames.dottedIPv4 s.val) := by
  rw [dotted_quad_effect, DomainNameSyntax.isDottedQuad_address_eq]

theorem dotted_uri_spec (s : Slice U8) :
    fictionet_proto_domain_names.dotted_quad s .UriOctet = ok (DomainNames.ipv4 s.val) := by
  rw [dotted_quad_effect, DomainNameSyntax.isDottedQuad_uri_eq]

/-- RFC 1123 section 2.1: `host_identity` classifies every octet string as
the spec's `hostIdentity` does. -/
theorem host_identity_spec (s : Slice U8) :
    fictionet_proto_domain_names.host_identity s =
      ok (match DomainNames.hostIdentity s.val with
        | .address => HostIdentity.Address
        | .name => HostIdentity.Name
        | .neither => HostIdentity.Neither) := by
  rw [host_identity_effect]
  simp only [hostIdResult, DomainNames.hostIdentity, DomainNameSyntax.isDottedQuad_form_eq,
    DomainNameSyntax.isDottedQuad_address_eq, DomainNameSyntax.isHostName_eq]
  change ok (if DomainNames.dottedDecimalForm s.val then
      if DomainNames.dottedIPv4 s.val then HostIdentity.Address else HostIdentity.Neither
    else if DomainNames.hostName (DomainNames.withoutRootDot s.val) &&
        !DomainNames.dottedDecimalForm (DomainNames.withoutRootDot s.val) then
      HostIdentity.Name else HostIdentity.Neither) = _
  cases DomainNames.dottedDecimalForm s.val <;> cases DomainNames.dottedIPv4 s.val <;>
    cases DomainNames.hostName (DomainNames.withoutRootDot s.val) <;>
    cases DomainNames.dottedDecimalForm (DomainNames.withoutRootDot s.val) <;> rfl

#print axioms host_identity_spec

end DomainNameIdentity
