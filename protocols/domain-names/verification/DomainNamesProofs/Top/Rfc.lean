import DomainNamesProofs.Lemmas.Conforms
import DomainNamesProofs.Lemmas.Identity

/-! # The translated crate against `rfc/domain-names`, stated directly

Each theorem here states that a translated function of
`fictionet_proto_domain_names` meets a rule of `DomainNames` (the RFC spec in
`rfc/domain-names`), with the map from the translated values to the spec's
values written inside the statement: a label slice is the list of its octets,
an SNI entry its name type and payload, a translated enum the spec's
constructor of the same name. `conforms_rfc` states the whole
`DomainNames.Conforms` the same way. The proofs are the theorems of the other
modules of this package; `ProtoDomainNamesAcceptance.lean` checks the statements. -/

open Aeneas Aeneas.Std Result ControlFlow
open fictionet_proto_domain_names

namespace DomainNameRfc

set_option backward.isDefEq.respectTransparency false

local notation "labelInst" =>
  fictionet_proto_domain_names.Label.Insts.Fictionet_proto_domain_namesLabelBytes
local notation "serverInst" =>
  fictionet_proto_domain_names.ServerName.Insts.Fictionet_proto_domain_namesServerNameView

/-- RFC 1035 sections 2.3.4 and 3.1; RFC 2181 section 11: label lengths and
the expanded wire length of the name the label slices spell. -/
theorem name_valid_rfc (ls : Slice fictionet_proto_domain_names.Label) :
    fictionet_proto_domain_names.name_valid labelInst ls =
      ok (DomainNames.nameValid (ls.val.map (fun l => l.octets.val))) :=
  DomainNameProofs.name_valid_spec ls

/-- RFC 1035 section 3.1; RFC 4343 section 4.1: the direct encoding, which
fits the 255-octet buffer. -/
theorem uncompressed_rfc (ls : Slice fictionet_proto_domain_names.Label) :
    ∃ answer, fictionet_proto_domain_names.uncompressed labelInst ls = ok answer ∧
      answer.map (fun entry => entry.1.val.take entry.2.val) =
        DomainNames.uncompressed (ls.val.map (fun l => l.octets.val)) ∧
      ∀ output used, answer = some (output, used) → used.val ≤ 255 :=
  DomainNameEncoding.uncompressed_spec ls

/-- RFC 1035 section 3.1; RFC 4343 sections 2 and 3: labels compared in
order, ASCII case only. -/
theorem same_name_rfc (a b : Slice fictionet_proto_domain_names.Label) :
    fictionet_proto_domain_names.same_name labelInst a b =
      ok (DomainNames.sameName (a.val.map (fun l => l.octets.val)) (b.val.map (fun l => l.octets.val))) :=
  DomainNameProofs.same_name_spec a b

/-- RFC 6066 section 3: the server name list. -/
theorem sni_list_valid_rfc (ns : Slice fictionet_proto_domain_names.ServerName) :
    fictionet_proto_domain_names.sni_list_valid serverInst ns =
      ok (DomainNames.sniListValid (ns.val.map (fun n => ⟨n.name_type, n.payload.val⟩))) :=
  DomainNameSni.sni_list_valid_spec ns

/-- RFC 5280 section 4.2.1.6: certificate DNS names, with no wildcard
patterns accepted (the application's choice). -/
theorem certificate_dns_name_rfc (identity : fictionet_proto_domain_names.DnsIdentity)
    (encoding : fictionet_proto_domain_names.SanEncoding) (s : Slice U8) :
    ∃ answer, fictionet_proto_domain_names.certificate_dns_name identity encoding s = ok answer ∧
      (answer = true ↔ DomainNames.certificateDnsName false
        (match identity with
          | .Host => DomainNames.DnsIdentity.host
          | .Mailbox => DomainNames.DnsIdentity.mailbox)
        (match encoding with
          | .DnsName => DomainNames.SanEncoding.dnsName
          | .Rfc822Name => DomainNames.SanEncoding.rfc822Name
          | .Other => DomainNames.SanEncoding.other) s.val) := by
  cases identity <;> cases encoding <;> exact DomainNameConforms.certificate_dns_name_spec _ _ s

/-- RFC 6125 section 6.4.4: Common Name fallback, under the presence of
every identifier the translated argument records. -/
theorem common_name_match_rfc (allow : Bool) (ids : fictionet_proto_domain_names.PresentedIdentifiers)
    (cn reference : Slice U8) :
    ∃ answer, fictionet_proto_domain_names.common_name_match allow ids cn reference = ok answer ∧
      (answer = true ↔ DomainNames.commonNameMatch DomainNames.wholeLeftmost allow
        ⟨match ids.dns_id with | .Absent => false | .Present => true,
          match ids.srv_id with | .Absent => false | .Present => true,
          match ids.uri_id with | .Absent => false | .Present => true,
          match ids.supported_application_id with | .Absent => false | .Present => true⟩
        cn.val reference.val) := by
  obtain ⟨dns, srv, uri, application⟩ := ids
  cases dns <;> cases srv <;> cases uri <;> cases application <;>
    exact DomainNameMatch.common_name_match_spec allow _ cn reference

/-- Every field of `DomainNames.Conforms`, for the translated argument types
viewed by projection and the translated functions with `Result` read as
`Option`, under RFC 6125's whole-leftmost wildcard, RFC 5280's preferred name
syntax for certificate names, either Common Name fallback setting and
case-only reg-name comparison. -/
theorem conforms_rfc (allow : Bool) :
    DomainNames.Conforms
      { Octets := Slice U8
        Names := Slice fictionet_proto_domain_names.Label
        ServerNames := Slice fictionet_proto_domain_names.ServerName
        octets := fun s => s.val
        names := fun ls => ls.val.map (fun l => l.octets.val)
        serverNames := fun ns => ns.val.map (fun n => ⟨n.name_type, n.payload.val⟩) }
      ⟨DomainNames.wholeLeftmost, false, allow, .caseOnly⟩
      { labelValid := fun l => Option.ofResult (fictionet_proto_domain_names.label_valid l)
        nameValid := fun n => Option.ofResult (fictionet_proto_domain_names.name_valid labelInst n)
        uncompressed := fun n =>
          (Option.ofResult (fictionet_proto_domain_names.uncompressed labelInst n)).map
            (fun answer => answer.map (fun entry => entry.1.val.take entry.2.val))
        foldCase := fun b => Option.ofResult (fictionet_proto_domain_names.fold_case b)
        caseEqual := fun a b => Option.ofResult (fictionet_proto_domain_names.case_equal a b)
        sameName := fun a b => Option.ofResult (fictionet_proto_domain_names.same_name labelInst a b)
        preferredLabel := fun l => Option.ofResult (fictionet_proto_domain_names.preferred_label l)
        preferredName := fun s => Option.ofResult (fictionet_proto_domain_names.preferred_name s)
        hostLabel := fun l => Option.ofResult (fictionet_proto_domain_names.host_label l)
        hostName := fun s => Option.ofResult (fictionet_proto_domain_names.host_name s)
        absoluteHostName := fun s =>
          Option.ofResult (fictionet_proto_domain_names.absolute_host_name s)
        sniHostName := fun s => Option.ofResult (fictionet_proto_domain_names.sni_host_name s)
        sniListValid := fun ns =>
          Option.ofResult (fictionet_proto_domain_names.sni_list_valid serverInst ns)
        certificateDnsName := fun i e s =>
          Option.ofResult (fictionet_proto_domain_names.certificate_dns_name
            (match i with
              | .host => fictionet_proto_domain_names.DnsIdentity.Host
              | .mailbox => fictionet_proto_domain_names.DnsIdentity.Mailbox)
            (match e with
              | .dnsName => fictionet_proto_domain_names.SanEncoding.DnsName
              | .rfc822Name => fictionet_proto_domain_names.SanEncoding.Rfc822Name
              | .other => fictionet_proto_domain_names.SanEncoding.Other) s)
        dnsIdMatch := fun p r => Option.ofResult (fictionet_proto_domain_names.dns_id_match p r)
        commonNameMatch := fun ids cn r =>
          Option.ofResult (fictionet_proto_domain_names.common_name_match allow
            { dns_id := match ids.dnsId with | false => .Absent | true => .Present
              srv_id := match ids.srvId with | false => .Absent | true => .Present
              uri_id := match ids.uriId with | false => .Absent | true => .Present
              supported_application_id :=
                match ids.supportedApplicationId with | false => .Absent | true => .Present }
            cn r)
        regName := fun s => Option.ofResult (fictionet_proto_domain_names.reg_name s)
        uriHost := fun s => Option.ofResult (fictionet_proto_domain_names.uri_host s)
        httpHost := fun s => Option.ofResult (fictionet_proto_domain_names.http_host s)
        httpUriHost := fun s => Option.ofResult (fictionet_proto_domain_names.http_uri_host s)
        sameRegName := fun a b => Option.ofResult (fictionet_proto_domain_names.same_reg_name a b) } :=
  DomainNameConforms.conforms allow

#print axioms name_valid_rfc
#print axioms uncompressed_rfc
#print axioms same_name_rfc
#print axioms sni_list_valid_rfc
#print axioms certificate_dns_name_rfc
#print axioms common_name_match_rfc
#print axioms conforms_rfc

end DomainNameRfc
