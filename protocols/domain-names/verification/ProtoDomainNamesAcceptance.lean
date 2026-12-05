import RfcAcceptance
import DomainNamesProofs.Top.Rfc

/-! # RFC acceptance of the domain name codec

The translated `fictionet_proto_domain_names` against `DomainNames`
(`rfc/domain-names`: RFC 1035, 1123, 2181, 3986, 4343, 5280, 6066, 6125 and
9110). Witnesses and refutations use the RFCs' own examples where they have
them: "A.ISI.EDU" and the space name (RFC 1035 section 2.3.1), "3com"
(RFC 1123 section 2.1), "WWW.Example.Com" (RFC 6125 section 6.4),
"192.0.2.1" and "[2001:db8::1]" (the documentation addresses), and the root
name.

Not covered: `OutputCase` and `InputCase` constrain DNS compression and the
case kept by a name store, which this crate has neither of (the DNS message
encoder and the zone store own them); `AsciiBoundary` is the IDNA owner's
obligation before names reach this ASCII interface; `percentKey` defines
percent-normalized reg-name comparison, which RFC 3986 section 6.2.2.2 makes
optional and this crate does not select (it compares case only,
`sameRegName .caseOnly`). `hexValue` is covered by `DomainNameUri.hex_value_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_domain_names

/-- An ASCII example as a translated octet slice. -/
def ascii (s : String) (h : (DomainNames.text s).length ≤ 4294967295 := by decide +kernel) :
    Slice U8 :=
  Slice.from (DomainNames.text s) (by scalar_tac)

/-- The root name: no labels. -/
def rootName : Slice fictionet_proto_domain_names.Label := Slice.from [] (by simp)

#rfc_acceptance DomainNameRfc.conforms_rfc
  (witness := ⟨true, trivial⟩)
  (mutant fictionet_proto_domain_names.fold_case := fun b => ok b)
  (refutes := fun claim => by
    have h := (claim true).octetCase 65#u8
    revert h
    decide +kernel)
  (pin := 11585812773745085255)

#rfc_acceptance DomainNameProofs.label_valid_spec
  (witness := ⟨ascii "A", trivial⟩)
  (mutant fictionet_proto_domain_names.label_valid := fun _ => ok false)
  (refutes := fun claim => by
    have h := claim (ascii "A")
    simp only [ok.injEq] at h
    revert h
    decide +kernel)
  (pin := 16460898544106286986)

#rfc_acceptance DomainNameRfc.name_valid_rfc
  (witness := ⟨rootName, trivial⟩)
  (mutant fictionet_proto_domain_names.name_valid := fun _ _ => ok false)
  (refutes := fun claim => by
    have h := claim rootName
    simp only [ok.injEq] at h
    revert h
    decide +kernel)
  (pin := 9742377468458071101)

#rfc_acceptance DomainNameRfc.uncompressed_rfc
  (witness := ⟨rootName, trivial⟩)
  (mutant fictionet_proto_domain_names.uncompressed := fun _ _ => ok none)
  (refutes := fun claim => by
    obtain ⟨answer, ha, hm, -⟩ := claim rootName
    simp only [ok.injEq] at ha
    subst ha
    revert hm
    decide +kernel)
  (pin := 18437916500554567946)

#rfc_acceptance DomainNameProofs.fold_case_spec
  (witness := ⟨65#u8, trivial⟩)
  (mutant fictionet_proto_domain_names.fold_case := fun b => ok b)
  (refutes := fun claim => by
    have h := claim 65#u8
    simp only [ok.injEq] at h
    revert h
    decide +kernel)
  (pin := 10258577039690105871)

#rfc_acceptance DomainNameProofs.case_equal_spec
  (witness := ⟨ascii "WWW.Example.Com", ascii "www.example.com", trivial⟩)
  (mutant fictionet_proto_domain_names.case_equal := fun _ _ => ok false)
  (refutes := fun claim => by
    have h := claim (ascii "WWW.Example.Com") (ascii "www.example.com")
    simp only [ok.injEq] at h
    revert h
    decide +kernel)
  (pin := 17466000003939102304)

#rfc_acceptance DomainNameRfc.same_name_rfc
  (witness := ⟨rootName, rootName, trivial⟩)
  (mutant fictionet_proto_domain_names.same_name := fun _ _ _ => ok false)
  (refutes := fun claim => by
    have h := claim rootName rootName
    simp only [ok.injEq] at h
    revert h
    decide +kernel)
  (pin := 5412859508984327424)

#rfc_acceptance DomainNameSyntax.letter_spec
  (witness := ⟨65#u8, trivial⟩)
  (mutant fictionet_proto_domain_names.letter := fun _ => ok false)
  (refutes := fun claim => by
    have h := claim 65#u8
    simp only [ok.injEq] at h
    revert h
    decide +kernel)
  (pin := 1270294694026944607)

#rfc_acceptance DomainNameSyntax.digit_spec
  (witness := ⟨48#u8, trivial⟩)
  (mutant fictionet_proto_domain_names.digit := fun _ => ok false)
  (refutes := fun claim => by
    have h := claim 48#u8
    simp only [ok.injEq] at h
    revert h
    decide +kernel)
  (pin := 6523464858177796178)

#rfc_acceptance DomainNameSyntax.alnum_spec
  (witness := ⟨48#u8, trivial⟩)
  (mutant fictionet_proto_domain_names.alnum := fun _ => ok false)
  (refutes := fun claim => by
    have h := claim 48#u8
    simp only [ok.injEq] at h
    revert h
    decide +kernel)
  (pin := 14912154977787278786)

#rfc_acceptance DomainNameSyntax.host_label_spec
  (witness := ⟨ascii "3com", trivial⟩)
  (mutant fictionet_proto_domain_names.host_label := fun _ => ok false)
  (refutes := fun claim => by
    have h := claim (ascii "3com")
    simp only [ok.injEq] at h
    revert h
    decide +kernel)
  (pin := 14448909724402114053)

#rfc_acceptance DomainNameSyntax.preferred_label_spec
  (witness := ⟨ascii "ISI", trivial⟩)
  (mutant fictionet_proto_domain_names.preferred_label := fun _ => ok false)
  (refutes := fun claim => by
    have h := claim (ascii "ISI")
    simp only [ok.injEq] at h
    revert h
    decide +kernel)
  (pin := 9469860944103116967)

#rfc_acceptance DomainNameSyntax.preferred_name_spec
  (witness := ⟨ascii " ", trivial⟩)
  (mutant fictionet_proto_domain_names.preferred_name := fun _ => ok false)
  (refutes := fun claim => by
    have h := claim (ascii " ")
    simp only [ok.injEq] at h
    revert h
    decide +kernel)
  (pin := 17187492979892425218)

#rfc_acceptance DomainNameSyntax.host_name_spec
  (witness := ⟨ascii "A.ISI.EDU", trivial⟩)
  (mutant fictionet_proto_domain_names.host_name := fun _ => ok false)
  (refutes := fun claim => by
    have h := claim (ascii "A.ISI.EDU")
    simp only [ok.injEq] at h
    revert h
    decide +kernel)
  (pin := 8793586427155410721)

#rfc_acceptance DomainNameSyntax.absolute_host_name_spec
  (witness := ⟨ascii "A.ISI.EDU.", trivial⟩)
  (mutant fictionet_proto_domain_names.absolute_host_name := fun _ => ok false)
  (refutes := fun claim => by
    have h := claim (ascii "A.ISI.EDU.")
    simp only [ok.injEq] at h
    revert h
    decide +kernel)
  (pin := 16605066469022689188)

#rfc_acceptance DomainNameSyntax.sni_host_name_spec
  (witness := ⟨ascii "example.com", trivial⟩)
  (mutant fictionet_proto_domain_names.sni_host_name := fun _ => ok false)
  (refutes := fun claim => by
    have h := claim (ascii "example.com")
    simp only [ok.injEq] at h
    revert h
    decide +kernel)
  (pin := 18133052104022243680)

#rfc_acceptance DomainNameIdentity.dotted_address_spec
  (witness := ⟨ascii "192.0.2.1", trivial⟩)
  (mutant fictionet_proto_domain_names.dotted_quad := fun _ _ => ok false)
  (refutes := fun claim => by
    have h := claim (ascii "192.0.2.1")
    simp only [ok.injEq] at h
    revert h
    decide +kernel)
  (pin := 17204079170101223935)

#rfc_acceptance DomainNameIdentity.dotted_form_spec
  (witness := ⟨ascii "999.0.2.1", trivial⟩)
  (mutant fictionet_proto_domain_names.dotted_quad := fun _ _ => ok false)
  (refutes := fun claim => by
    have h := claim (ascii "999.0.2.1")
    simp only [ok.injEq] at h
    revert h
    decide +kernel)
  (pin := 5994613311566121955)

#rfc_acceptance DomainNameIdentity.dotted_uri_spec
  (witness := ⟨ascii "192.0.2.1", trivial⟩)
  (mutant fictionet_proto_domain_names.dotted_quad := fun _ _ => ok false)
  (refutes := fun claim => by
    have h := claim (ascii "192.0.2.1")
    simp only [ok.injEq] at h
    revert h
    decide +kernel)
  (pin := 7712889123442588301)

#rfc_acceptance DomainNameIdentity.host_identity_spec
  (witness := ⟨ascii "192.0.2.1", trivial⟩)
  (mutant fictionet_proto_domain_names.host_identity := fun _ => ok .Name)
  (refutes := fun claim => by
    have h := claim (ascii "192.0.2.1")
    simp only [ok.injEq] at h
    have hv : DomainNames.hostIdentity (ascii "192.0.2.1").val = .address := by decide +kernel
    rw [hv] at h
    cases h)
  (pin := 1155381997686320891)

#rfc_acceptance DomainNameRfc.sni_list_valid_rfc
  (witness := ⟨Slice.from [⟨0#u8, ascii "example.com"⟩] (by scalar_tac), trivial⟩)
  (mutant fictionet_proto_domain_names.sni_list_valid := fun _ _ => ok false)
  (refutes := fun claim => by
    have h := claim (Slice.from [⟨0#u8, ascii "example.com"⟩] (by scalar_tac))
    simp only [ok.injEq] at h
    revert h
    decide +kernel)
  (pin := 16929955945259401591)

#rfc_acceptance DomainNameRfc.certificate_dns_name_rfc
  (witness := ⟨.Host, .DnsName, ascii "example.com", trivial⟩)
  (mutant fictionet_proto_domain_names.certificate_dns_name := fun _ _ _ => ok false)
  (refutes := fun claim => by
    obtain ⟨answer, ha, hiff⟩ := claim .Host .DnsName (ascii "example.com")
    simp only [ok.injEq] at ha
    subst ha
    exact Bool.false_ne_true (hiff.mpr ⟨rfl, rfl, Or.inl (by decide +kernel)⟩))
  (pin := 8878740227359274278)

#rfc_acceptance DomainNameMatch.dns_id_match_spec
  (witness := ⟨ascii "WWW.Example.Com", ascii "www.example.com", trivial⟩)
  (mutant fictionet_proto_domain_names.dns_id_match := fun _ _ => ok false)
  (refutes := fun claim => by
    obtain ⟨answer, ha, hiff⟩ := claim (ascii "WWW.Example.Com") (ascii "www.example.com")
    simp only [ok.injEq] at ha
    subst ha
    exact Bool.false_ne_true (hiff.mpr DomainNames.exact_dnsId_example))
  (pin := 8267426636263649701)

#rfc_acceptance DomainNameRfc.common_name_match_rfc
  (witness := ⟨true, ⟨.Absent, .Absent, .Absent, .Absent⟩, ascii "WWW.Example.Com",
    ascii "www.example.com", trivial⟩)
  (mutant fictionet_proto_domain_names.common_name_match := fun _ _ _ _ => ok false)
  (refutes := fun claim => by
    obtain ⟨answer, ha, hiff⟩ := claim true ⟨.Absent, .Absent, .Absent, .Absent⟩
      (ascii "WWW.Example.Com") (ascii "www.example.com")
    simp only [ok.injEq] at ha
    subst ha
    exact Bool.false_ne_true (hiff.mpr ⟨rfl, rfl, DomainNames.exact_dnsId_example⟩))
  (pin := 16601665465675195529)

#rfc_acceptance DomainNameUri.hex_spec
  (witness := ⟨97#u8, trivial⟩)
  (mutant fictionet_proto_domain_names.hex := fun _ => ok false)
  (refutes := fun claim => by
    have h := claim 97#u8
    simp only [ok.injEq] at h
    revert h
    decide +kernel)
  (pin := 904975776088186730)

#rfc_acceptance DomainNameUri.hex_value_spec
  (witness := ⟨97#u8, by decide +kernel, trivial⟩)
  (mutant fictionet_proto_domain_names.hex_value := fun _ => ok 0#u8)
  (refutes := fun claim => by
    obtain ⟨v, hv, hval⟩ := claim 97#u8 (by decide +kernel)
    simp only [ok.injEq] at hv
    subst hv
    revert hval
    decide +kernel)
  (pin := 16552458405327611667)

#rfc_acceptance DomainNameUri.reg_name_character_spec
  (witness := ⟨45#u8, trivial⟩)
  (mutant fictionet_proto_domain_names.reg_name_character := fun _ => ok false)
  (refutes := fun claim => by
    have h := claim 45#u8
    simp only [ok.injEq] at h
    revert h
    decide +kernel)
  (pin := 1843042414143630793)

#rfc_acceptance DomainNameUri.reg_name_spec
  (witness := ⟨ascii "www.example.org", trivial⟩)
  (mutant fictionet_proto_domain_names.reg_name := fun _ => ok false)
  (refutes := fun claim => by
    have h := claim (ascii "www.example.org")
    simp only [ok.injEq] at h
    revert h
    decide +kernel)
  (pin := 2508416107547784227)

#rfc_acceptance DomainNameSyntax.dec_octet_spec
  (witness := ⟨ascii "192", trivial⟩)
  (mutant fictionet_proto_domain_names.dec_octet := fun _ => ok false)
  (refutes := fun claim => by
    have h := claim (ascii "192")
    simp only [ok.injEq] at h
    revert h
    decide +kernel)
  (pin := 13005571875051078004)

#rfc_acceptance DomainNameHost.h16_spec
  (witness := ⟨ascii "db8", trivial⟩)
  (mutant fictionet_proto_domain_names.h16 := fun _ => ok false)
  (refutes := fun claim => by
    have h := claim (ascii "db8")
    simp only [ok.injEq] at h
    revert h
    decide +kernel)
  (pin := 5435788049466028761)

#rfc_acceptance DomainNameHost.ipv6_spec
  (witness := ⟨ascii "::ffff:192.0.2.1", trivial⟩)
  (mutant fictionet_proto_domain_names.ipv6 := fun _ => ok false)
  (refutes := fun claim => by
    have h := claim (ascii "::ffff:192.0.2.1")
    simp only [ok.injEq] at h
    revert h
    decide +kernel)
  (pin := 10534531810274129191)

#rfc_acceptance DomainNameHost.ipv_future_spec
  (witness := ⟨ascii "v1.a:b", trivial⟩)
  (mutant fictionet_proto_domain_names.ipv_future := fun _ => ok false)
  (refutes := fun claim => by
    have h := claim (ascii "v1.a:b")
    simp only [ok.injEq] at h
    revert h
    decide +kernel)
  (pin := 4695972333924208279)

#rfc_acceptance DomainNameHost.ip_literal_spec
  (witness := ⟨ascii "[2001:db8::1]", trivial⟩)
  (mutant fictionet_proto_domain_names.ip_literal := fun _ => ok false)
  (refutes := fun claim => by
    have h := claim (ascii "[2001:db8::1]")
    simp only [ok.injEq] at h
    revert h
    decide +kernel)
  (pin := 2451161201408962956)

#rfc_acceptance DomainNameHost.uri_host_spec
  (witness := ⟨ascii "[2001:db8::1]", trivial⟩)
  (mutant fictionet_proto_domain_names.uri_host := fun _ => ok false)
  (refutes := fun claim => by
    have h := claim (ascii "[2001:db8::1]")
    simp only [ok.injEq] at h
    revert h
    decide +kernel)
  (pin := 10409792271025811471)

#rfc_acceptance DomainNameHost.http_host_spec
  (witness := ⟨ascii "[2001:db8::1]:443", trivial⟩)
  (mutant fictionet_proto_domain_names.http_host := fun _ => ok false)
  (refutes := fun claim => by
    have h := claim (ascii "[2001:db8::1]:443")
    simp only [ok.injEq] at h
    revert h
    decide +kernel)
  (pin := 5782949184292937213)

#rfc_acceptance DomainNameHost.http_uri_host_spec
  (witness := ⟨ascii "www.example.org", trivial⟩)
  (mutant fictionet_proto_domain_names.http_uri_host := fun _ => ok false)
  (refutes := fun claim => by
    have h := claim (ascii "www.example.org")
    simp only [ok.injEq] at h
    revert h
    decide +kernel)
  (pin := 2159934204108224345)

#rfc_acceptance DomainNameUri.same_reg_name_spec
  (witness := ⟨ascii "WWW.Example.Com", ascii "www.example.com", trivial⟩)
  (mutant fictionet_proto_domain_names.same_reg_name := fun _ _ => ok false)
  (refutes := fun claim => by
    have h := claim (ascii "WWW.Example.Com") (ascii "www.example.com")
    simp only [ok.injEq] at h
    revert h
    decide +kernel)
  (pin := 5931181863559647322)

#rfc_coverage (spec := DomainNames.Spec.Part)
  DomainNames.labelValid => DomainNameProofs.label_valid_spec
  DomainNames.wireLength => DomainNameRfc.name_valid_rfc
  DomainNames.nameValid => DomainNameRfc.name_valid_rfc
  DomainNames.uncompressed => DomainNameRfc.uncompressed_rfc
  DomainNames.foldCase => DomainNameProofs.fold_case_spec
  DomainNames.canonical => DomainNameProofs.case_equal_spec
  DomainNames.caseEqual => DomainNameProofs.case_equal_spec
  DomainNames.sameName => DomainNameRfc.same_name_rfc
  DomainNames.OutputCase => not covered
  DomainNames.InputCase => not covered
  DomainNames.letter => DomainNameSyntax.letter_spec
  DomainNames.digit => DomainNameSyntax.digit_spec
  DomainNames.alnum => DomainNameSyntax.alnum_spec
  DomainNames.hostLabel => DomainNameSyntax.host_label_spec
  DomainNames.preferredLabel => DomainNameSyntax.preferred_label_spec
  DomainNames.labels => DomainNameSyntax.host_name_spec
  DomainNames.preferredName => DomainNameSyntax.preferred_name_spec
  DomainNames.hostName => DomainNameSyntax.host_name_spec
  DomainNames.absoluteHostName => DomainNameSyntax.absolute_host_name_spec
  DomainNames.dottedIPv4 => DomainNameIdentity.dotted_address_spec
  DomainNames.sniHostName => DomainNameSyntax.sni_host_name_spec
  DomainNames.dottedDecimalForm => DomainNameIdentity.dotted_form_spec
  DomainNames.withoutRootDot => DomainNameIdentity.host_identity_spec
  DomainNames.hostIdentity => DomainNameIdentity.host_identity_spec
  DomainNames.sniListValid => DomainNameRfc.sni_list_valid_rfc
  DomainNames.StarExpansion => DomainNameMatch.dns_id_match_spec
  DomainNames.certificateDnsName => DomainNameRfc.certificate_dns_name_rfc
  DomainNames.AsciiBoundary => not covered
  DomainNames.wholeLeftmost => DomainNameMatch.dns_id_match_spec
  DomainNames.aLabel => DomainNameMatch.dns_id_match_spec
  DomainNames.WildcardPosition => DomainNameMatch.dns_id_match_spec
  DomainNames.dnsIdMatch => DomainNameMatch.dns_id_match_spec
  DomainNames.prohibitsCommonNameFallback => DomainNameRfc.common_name_match_rfc
  DomainNames.commonNameMatch => DomainNameRfc.common_name_match_rfc
  DomainNames.hex => DomainNameUri.hex_spec
  DomainNames.unreserved => DomainNameUri.reg_name_character_spec
  DomainNames.subDelimiter => DomainNameUri.reg_name_character_spec
  DomainNames.regName => DomainNameUri.reg_name_spec
  DomainNames.decOctet => DomainNameSyntax.dec_octet_spec
  DomainNames.ipv4 => DomainNameIdentity.dotted_uri_spec
  DomainNames.split => DomainNameHost.ipv6_spec
  DomainNames.h16 => DomainNameHost.h16_spec
  DomainNames.ipv6Pieces => DomainNameHost.ipv6_spec
  DomainNames.doubleColon => DomainNameHost.ipv6_spec
  DomainNames.ipv6 => DomainNameHost.ipv6_spec
  DomainNames.ipvFuture => DomainNameHost.ipv_future_spec
  DomainNames.ipLiteral => DomainNameHost.ip_literal_spec
  DomainNames.uriHost => DomainNameHost.uri_host_spec
  DomainNames.httpHost => DomainNameHost.http_host_spec
  DomainNames.httpUriHost => DomainNameHost.http_uri_host_spec
  DomainNames.hexValue => DomainNameUri.hex_value_spec
  DomainNames.percentKey => not covered
  DomainNames.sameRegName => DomainNameUri.same_reg_name_spec
  DomainNames.Conforms => DomainNameRfc.conforms_rfc
