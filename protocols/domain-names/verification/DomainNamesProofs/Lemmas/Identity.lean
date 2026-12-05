import DomainNamesProofs.Lemmas.Host

open Aeneas Aeneas.Std Result ControlFlow
open fictionet_proto_domain_names

namespace DomainNameIdentity

set_option backward.isDefEq.respectTransparency false

theorem digits_spec (s : Slice U8) :
    fictionet_proto_domain_names.digits s = ok (!s.val.isEmpty && s.val.all DomainNames.digit) := by
  unfold fictionet_proto_domain_names.digits
  simp only [core.slice.Slice.is_empty, bind_ok, Slice.length]
  by_cases h0 : s.val.length = 0
  · have he : s.val = [] := List.length_eq_zero_iff.mp h0
    simp [he]
  · have he : s.val.isEmpty = false := by
      apply Bool.eq_false_iff.mpr
      simpa [List.isEmpty_iff_length_eq_zero] using h0
    simp [h0, he, DomainNameHost.all_in_spec, DomainNameHost.classView]

/-- RFC 1123 section 2.1's "#": a nonempty run of digits, whatever its value. -/
theorem quad_form_spec (s : Slice U8) :
    fictionet_proto_domain_names.quad_part s .Form =
      ok ((fun p : Wire.Bytes => !p.isEmpty && p.all DomainNames.digit) s.val) := by
  simp only [fictionet_proto_domain_names.quad_part, digits_spec]

theorem dotted_form_spec (s : Slice U8) :
    fictionet_proto_domain_names.dotted_quad s .Form = ok (DomainNames.dottedDecimalForm s.val) := by
  rw [DomainNameSyntax.dotted_quad_spec .Form (fun p => !p.isEmpty && p.all DomainNames.digit)
    quad_form_spec]
  rfl

theorem dotted_address_spec (s : Slice U8) :
    fictionet_proto_domain_names.dotted_quad s .Address = ok (DomainNames.dottedIPv4 s.val) := by
  rw [DomainNameSyntax.dotted_quad_spec .Address _ DomainNameSyntax.quad_address_spec,
    DomainNameSyntaxFacts.quad_dotted]

theorem dotted_uri_spec (s : Slice U8) :
    fictionet_proto_domain_names.dotted_quad s .UriOctet = ok (DomainNames.ipv4 s.val) := by
  rw [DomainNameSyntax.dotted_quad_spec .UriOctet _ DomainNameSyntax.quad_uri_spec,
    DomainNameSyntaxFacts.quad_ipv4]

/-- RFC 1123 section 2.1: `host_identity` classifies every octet string as
the spec's `hostIdentity` does. -/
theorem host_identity_spec (s : Slice U8) :
    fictionet_proto_domain_names.host_identity s =
      ok (match DomainNames.hostIdentity s.val with
        | .address => HostIdentity.Address
        | .name => HostIdentity.Name
        | .neither => HostIdentity.Neither) := by
  obtain ⟨i, hi, hle, htake⟩ := DomainNameSyntax.root_dot_start_spec s
  obtain ⟨host, hh, hhv⟩ := DomainNameHost.to_index s i hle
  rw [htake] at hhv
  simp only [fictionet_proto_domain_names.host_identity, dotted_form_spec, dotted_address_spec,
    bind_ok, hi, Slice.index_SliceIndexRangeToUsizeSliceInst, hh, DomainNameSyntax.host_name_spec,
    hhv, DomainNames.hostIdentity]
  cases DomainNames.dottedDecimalForm s.val <;> cases DomainNames.dottedIPv4 s.val <;>
    cases DomainNames.hostName (DomainNames.withoutRootDot s.val) <;>
    cases DomainNames.dottedDecimalForm (DomainNames.withoutRootDot s.val) <;> rfl

#print axioms host_identity_spec

end DomainNameIdentity
