import DomainNamesProofs.Lemmas.Encoding
import DomainNamesProofs.Lemmas.Sni
import DomainNamesProofs.Lemmas.Match
import DomainNamesProofs.Lemmas.Host

open Aeneas Aeneas.Std Result ControlFlow
open fictionet_proto_domain_names

namespace DomainNameConforms

set_option backward.isDefEq.respectTransparency false

local notation "labelInst" => fictionet_proto_domain_names.Label.Insts.Fictionet_proto_domain_namesLabelBytes
local notation "serverInst" =>
  fictionet_proto_domain_names.ServerName.Insts.Fictionet_proto_domain_namesServerNameView

/-- The spec identity a translated `DnsIdentity` stands for. -/
def identityView : fictionet_proto_domain_names.DnsIdentity → DomainNames.DnsIdentity
  | .Host => .host
  | .Mailbox => .mailbox

/-- The spec encoding a translated `SanEncoding` stands for. -/
def encodingView : fictionet_proto_domain_names.SanEncoding → DomainNames.SanEncoding
  | .DnsName => .dnsName
  | .Rfc822Name => .rfc822Name
  | .Other => .other

theorem certificate_dns_name_spec (identity : fictionet_proto_domain_names.DnsIdentity)
    (encoding : fictionet_proto_domain_names.SanEncoding) (s : Slice U8) :
    ∃ answer, fictionet_proto_domain_names.certificate_dns_name identity encoding s = ok answer ∧
      (answer = true ↔ DomainNames.certificateDnsName false (identityView identity)
        (encodingView encoding) s.val) := by
  cases identity <;> cases encoding <;>
    simp [fictionet_proto_domain_names.certificate_dns_name, identityView, encodingView,
      DomainNames.certificateDnsName, DomainNameSyntax.host_name_spec]

#print axioms certificate_dns_name_spec

/-- Each spec identity as the translated argument the caller passes. -/
def identityArg : DomainNames.DnsIdentity → fictionet_proto_domain_names.DnsIdentity
  | .host => .Host
  | .mailbox => .Mailbox

/-- Each spec encoding as the translated argument the caller passes. -/
def encodingArg : DomainNames.SanEncoding → fictionet_proto_domain_names.SanEncoding
  | .dnsName => .DnsName
  | .rfc822Name => .Rfc822Name
  | .other => .Other

/-- Each spec presence fact as the translated argument the caller passes. -/
def presenceArg : Bool → fictionet_proto_domain_names.Presence
  | false => .Absent
  | true => .Present

/-- The spec presence facts as the translated argument the caller passes. -/
def identifiersArg (ids : DomainNames.PresentedIdentifiers) : fictionet_proto_domain_names.PresentedIdentifiers :=
  { dns_id := presenceArg ids.dnsId, srv_id := presenceArg ids.srvId,
    uri_id := presenceArg ids.uriId,
    supported_application_id := presenceArg ids.supportedApplicationId }

theorem presence_round (b : Bool) : DomainNameMatch.presenceView (presenceArg b) = b := by
  cases b <;> rfl

theorem identity_round (i : DomainNames.DnsIdentity) : identityView (identityArg i) = i := by
  cases i <;> rfl

theorem encoding_round (e : DomainNames.SanEncoding) : encodingView (encodingArg e) = e := by
  cases e <;> rfl

theorem identifiers_round (ids : DomainNames.PresentedIdentifiers) :
    DomainNameMatch.identifiersView (identifiersArg ids) = ids := by
  obtain ⟨dns, srv, uri, application⟩ := ids
  simp only [DomainNameMatch.identifiersView, identifiersArg, presence_round]

/-- The translated argument types, viewed only by projecting their stored octets,
label slices and SNI entries. -/
def inputs : DomainNames.Inputs where
  Octets := Slice U8
  Names := Slice fictionet_proto_domain_names.Label
  ServerNames := Slice fictionet_proto_domain_names.ServerName
  octets := fun s => s.val
  names := DomainNameProofs.nameView
  serverNames := DomainNameSni.serverNamesView

/-- The policy `fictionet_proto_domain_names` implements: RFC 6125's whole-leftmost
wildcard for matching, RFC 5280's preferred name syntax for certificate names,
the caller's Common Name fallback flag and case-only reg-name comparison. -/
def choices (allow : Bool) : DomainNames.Choices :=
  ⟨DomainNames.wholeLeftmost, false, allow, .caseOnly⟩

/-- Every observation is a translated function, with `Result` read as `Option`. -/
def implementation (allow : Bool) : DomainNames.Implementation inputs where
  labelValid l := Option.ofResult (fictionet_proto_domain_names.label_valid l)
  nameValid n := Option.ofResult (fictionet_proto_domain_names.name_valid labelInst n)
  uncompressed n := (Option.ofResult (fictionet_proto_domain_names.uncompressed labelInst n)).map
    (fun answer => answer.map (fun entry => entry.1.val.take entry.2.val))
  foldCase b := Option.ofResult (fictionet_proto_domain_names.fold_case b)
  caseEqual a b := Option.ofResult (fictionet_proto_domain_names.case_equal a b)
  sameName a b := Option.ofResult (fictionet_proto_domain_names.same_name labelInst a b)
  preferredLabel l := Option.ofResult (fictionet_proto_domain_names.preferred_label l)
  preferredName s := Option.ofResult (fictionet_proto_domain_names.preferred_name s)
  hostLabel l := Option.ofResult (fictionet_proto_domain_names.host_label l)
  hostName s := Option.ofResult (fictionet_proto_domain_names.host_name s)
  absoluteHostName s := Option.ofResult (fictionet_proto_domain_names.absolute_host_name s)
  sniHostName s := Option.ofResult (fictionet_proto_domain_names.sni_host_name s)
  sniListValid ns := Option.ofResult (fictionet_proto_domain_names.sni_list_valid serverInst ns)
  certificateDnsName i e s :=
    Option.ofResult (fictionet_proto_domain_names.certificate_dns_name (identityArg i) (encodingArg e) s)
  dnsIdMatch p r := Option.ofResult (fictionet_proto_domain_names.dns_id_match p r)
  commonNameMatch ids cn r :=
    Option.ofResult (fictionet_proto_domain_names.common_name_match allow (identifiersArg ids) cn r)
  regName s := Option.ofResult (fictionet_proto_domain_names.reg_name s)
  uriHost s := Option.ofResult (fictionet_proto_domain_names.uri_host s)
  httpHost s := Option.ofResult (fictionet_proto_domain_names.http_host s)
  httpUriHost s := Option.ofResult (fictionet_proto_domain_names.http_uri_host s)
  sameRegName a b := Option.ofResult (fictionet_proto_domain_names.same_reg_name a b)

/-- The translated `fictionet_proto_domain_names` meets every field of the shared spec's
`Conforms` on every input, with either Common Name fallback setting. -/
theorem conforms (allow : Bool) :
    DomainNames.Conforms inputs (choices allow) (implementation allow) where
  labelSyntax l := by
    show Option.ofResult (fictionet_proto_domain_names.label_valid l) = _
    rw [DomainNameProofs.label_valid_spec]; rfl
  nameSyntax n := by
    show Option.ofResult (fictionet_proto_domain_names.name_valid labelInst n) = _
    rw [DomainNameProofs.name_valid_spec]; rfl
  directEncoding n := by
    obtain ⟨answer, he, hv, _⟩ := DomainNameEncoding.uncompressed_spec n
    show (Option.ofResult (fictionet_proto_domain_names.uncompressed labelInst n)).map _ = _
    rw [he]
    exact congrArg some hv
  octetCase b := by
    show Option.ofResult (fictionet_proto_domain_names.fold_case b) = _
    rw [DomainNameProofs.fold_case_spec]; rfl
  byteComparison a b := by
    show Option.ofResult (fictionet_proto_domain_names.case_equal a b) = _
    rw [DomainNameProofs.case_equal_spec]; rfl
  labelComparison a b := by
    show Option.ofResult (fictionet_proto_domain_names.same_name labelInst a b) = _
    rw [DomainNameProofs.same_name_spec]; rfl
  originalLabel l := by
    show Option.ofResult (fictionet_proto_domain_names.preferred_label l) = _
    rw [DomainNameSyntax.preferred_label_spec]; rfl
  originalName s := by
    show Option.ofResult (fictionet_proto_domain_names.preferred_name s) = _
    rw [DomainNameSyntax.preferred_name_spec]; rfl
  hostLabelSyntax l := by
    show Option.ofResult (fictionet_proto_domain_names.host_label l) = _
    rw [DomainNameSyntax.host_label_spec]; rfl
  hostNameSyntax s := by
    show Option.ofResult (fictionet_proto_domain_names.host_name s) = _
    rw [DomainNameSyntax.host_name_spec]; rfl
  absoluteNameSyntax s := by
    show Option.ofResult (fictionet_proto_domain_names.absolute_host_name s) = _
    rw [DomainNameSyntax.absolute_host_name_spec]; rfl
  sniSyntax s := by
    show Option.ofResult (fictionet_proto_domain_names.sni_host_name s) = _
    rw [DomainNameSyntax.sni_host_name_spec]; rfl
  sniListSyntax ns := by
    show Option.ofResult (fictionet_proto_domain_names.sni_list_valid serverInst ns) = _
    rw [DomainNameSni.sni_list_valid_spec]; rfl
  certificateSyntax i e s := by
    obtain ⟨answer, he, hs⟩ := certificate_dns_name_spec (identityArg i) (encodingArg e) s
    refine ⟨answer, by show Option.ofResult _ = _; rw [he]; rfl, ?_⟩
    rw [identity_round, encoding_round] at hs
    exact hs
  certificateMatching p r := by
    obtain ⟨answer, he, hs⟩ := DomainNameMatch.dns_id_match_spec p r
    exact ⟨answer, by show Option.ofResult _ = _; rw [he]; rfl, hs⟩
  commonNameFallback ids cn r := by
    obtain ⟨answer, he, hs⟩ := DomainNameMatch.common_name_match_spec allow (identifiersArg ids) cn r
    refine ⟨answer, by show Option.ofResult _ = _; rw [he]; rfl, ?_⟩
    rw [identifiers_round] at hs
    exact hs
  regNameSyntax s := by
    show Option.ofResult (fictionet_proto_domain_names.reg_name s) = _
    rw [DomainNameUri.reg_name_spec]; rfl
  uriHostSyntax s := by
    show Option.ofResult (fictionet_proto_domain_names.uri_host s) = _
    rw [DomainNameHost.uri_host_spec]; rfl
  hostFieldSyntax s := by
    show Option.ofResult (fictionet_proto_domain_names.http_host s) = _
    rw [DomainNameHost.http_host_spec]; rfl
  httpUriSyntax s := by
    show Option.ofResult (fictionet_proto_domain_names.http_uri_host s) = _
    rw [DomainNameHost.http_uri_host_spec]; rfl
  regNameComparison a b := by
    show Option.ofResult (fictionet_proto_domain_names.same_reg_name a b) = _
    rw [DomainNameUri.same_reg_name_spec]; rfl

#print axioms conforms

end DomainNameConforms
