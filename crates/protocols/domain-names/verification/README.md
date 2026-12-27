Regenerate this crate's translation from the repository root with
`cargo xtask aeneas proto-domain-names`, then run `lake build` in this directory.
The translation is `crates/protocols/domain-names/verification/FictionetProtoDomainNames.lean`;
the crate uses nothing from core. The spec is `rfc/domain-names`.

- `DomainNameProofs.lean`: the shared domain specification's label and wire
  lengths, label boundaries, octet folding and comparison obligations over
  `crates/protocols/domain-names/src/lib.rs`.
- `DomainNameSyntax.lean`: preferred labels and names, host labels and names,
  optional root dots and SNI hostname syntax over the same translation.
  `DomainNameSyntaxFacts.lean` derives the text and wire length relationship
  and label splitting facts from the spec without importing the translation.
- `DomainNameEncoding.lean`: direct DNS encoding into a fixed buffer,
  including the final root octet and the returned span's length bound.
  `DomainNameEncodingFacts.lean` relates the spec's byte encoding and wire length.
- `DomainNameSni.lean`: SNI lists with a fixed type bitmap, exact wire size limits
  and the proved hostname validator. `DomainNameSniFacts.lean` relates bitmap
  traversal to the spec's duplicate and payload conditions.
- `DomainNameUri.lean`: registered-name syntax, complete percent triplets and
  case-only registered-name comparison. `DomainNameUriFacts.lean` states the
  specification's scanner recurrence without importing translated code.
- `DomainNameMatch.lean`: certificate DNS-ID matching under the whole-leftmost
  wildcard policy and Common Name fallback gated by identifier presence.
  `DomainNameMatchFacts.lean` proves the label-by-label matcher equals the
  spec's `dnsIdMatch` without importing translated code.
- `DomainNameHost.lean`: URI hosts (registered names, bracketed IPv6 and
  IPvFuture literals), HTTP Host field values with a decimal port, and http URI
  hosts. `DomainNameHostFacts.lean` relates colon groups, the first double
  colon and the Host value's end to the spec's list definitions.
- `DomainNameIdentity.lean`: RFC 1123 section 2.1's host identity: the
  dotted-decimal form, dotted IPv4 addresses and URI IPv4 addresses, and
  `host_identity`, which checks a host string for the dotted-decimal form
  before treating it as a name, as the spec's `hostIdentity` does.
- `DomainNameConforms.lean`: certificate DNS name syntax and `conforms`, the
  translated `fictionet_proto_domain_names` meeting every field of
  `DomainNames.Conforms` on every input. The inputs are the translated slices,
  viewed by projecting their octets; the choices are the whole-leftmost wildcard,
  RFC 5280 preferred name syntax for certificate names, either Common Name
  fallback setting and case-only reg-name comparison.
- `DomainNameRfc.lean`: the top theorems restated with the map from translated
  values to the spec's values written inside each statement (a label slice as
  its octets, an SNI entry as its type and payload, translated enums as the
  spec's constructors), and `conforms_rfc`, `DomainNames.Conforms` stated the
  same way.
- `ProtoDomainNamesAcceptance.lean`: the RFC acceptance test (`crates/base/core/verification/README.md`)
  of these theorems, and `#rfc_coverage` over every rule of `DomainNames`.
  Not covered: `OutputCase` and `InputCase` (DNS compression and a name
  store's kept case, which this crate has neither of), `AsciiBoundary` (the
  IDNA owner's obligation), and `percentKey` (percent-normalized reg-name
  comparison, optional in RFC 3986 section 6.2.2.2; the crate compares case
  only).
