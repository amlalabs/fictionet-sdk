import X509.Facts.Parser

section

/-!
# The certificate encoder contract is satisfiable, and encoding nothing breaks it

`EncoderSpec encode` (RFC 5280 4.1, 4.2, the issuer rules): given the facts
only the issuer knows, the encoder produces exactly the DER encoding of
every conforming certificate and nothing for any other.

* `refEncode_meets_spec`: the encoder that outputs `p.encode` exactly for
  conforming certificates meets the contract.
* `selfSigned_conforming`: a self-signed v3 certificate with no extensions
  is conforming under an issuance context that states its facts
  (`selfContext`), so
* `encodeNothing_fails`: an encoder that never outputs anything does not
  meet the contract.
-/

namespace X509Spec
namespace Properties

open Classical in
/-- Encode exactly the conforming certificates. -/
noncomputable def refEncode (ctx : IssuanceContext) (p : Parsed) : Option Bytes :=
  if Conforming ctx p then some p.encode else none

/-- RFC 5280 4.1, 4.2: the encoder contract is satisfiable. -/
theorem refEncode_meets_spec : EncoderSpec refEncode := by
  intro ctx p
  unfold refEncode
  by_cases h : Conforming ctx p
  · simp [h]
  · simp [h]

/-! ## A conforming certificate -/

/-- The name `dc=r`. -/
def selfName : DName := [[⟨oidDomainComponent, Str.der ⟨.ia5, [114]⟩⟩]]

open Path.Examples in
/-- A self-signed v3 certificate: the example leaf with the issuer's name as
its subject. -/
def selfCert : Parsed :=
  ⟨⟨⟨2, 1, ⟨⟨[1, 3, 101, 112]⟩, none⟩, selfName, ⟨.utc (day 1), .utc (day 2)⟩, selfName,
    ⟨⟨⟨[1, 3, 101, 112]⟩, none⟩, [true]⟩, none, none, none⟩, ⟨⟨[1, 3, 101, 112]⟩, none⟩,
    Algorithms.octetBits leafSignature⟩, []⟩

theorem wf_children {t : Tag} {cs : List Node} (h : Node.IsDer held (.cons t cs)) :
    ∀ d ∈ cs, Node.IsDer held d :=
  Asn1Spec.Node.IsDer.children h

open Path.Examples in
theorem selfCert_syntax : selfCert.cert.Syntax := by
  have h := leafSyntax
  rw [leaf_eq] at h
  obtain ⟨o1, o2, o3, hi, -, hb, ha, he, hwf⟩ := h
  refine ⟨o1, o2, o3, hi, hi, hb, ha, he, ?_⟩
  -- the leaf's DER value, child by child
  have top := wf_children hwf
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at top
  obtain ⟨htbs, halg, hbits⟩ := top
  have tbs := wf_children htbs
  simp only [List.mem_cons, List.mem_nil_iff, or_false, List.mem_append, optDer] at tbs
  change Node.IsDer held (seqDer [TBSCertificate.der _, AlgorithmIdentifier.der _, bitsDer _])
  refine seqDer_isDer (lengthEncodable_lt (by decide +kernel)) ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, halg, hbits⟩
  change Node.IsDer held (seqDer ([Node.cons (Asn1Spec.Tag.ctx 0) [intDer 2]] ++ [intDer 1, AlgorithmIdentifier.der _,
    DName.der selfName, Validity.der _, DName.der selfName, SubjectPublicKeyInfo.der _]))
  refine seqDer_isDer (lengthEncodable_lt (by decide +kernel)) ?_
  have hv := tbs (Node.cons (Asn1Spec.Tag.ctx 0) [intDer 2]) (by simp)
  have hs := tbs (intDer 1) (by simp)
  have ha := tbs (AlgorithmIdentifier.der ⟨⟨[1, 3, 101, 112]⟩, none⟩) (by simp)
  have hn := tbs (DName.der selfName) (by simp [selfName])
  have hval := tbs (Validity.der ⟨.utc (day 1), .utc (day 2)⟩) (by simp)
  have hk := tbs (SubjectPublicKeyInfo.der ⟨⟨⟨[1, 3, 101, 112]⟩, none⟩, [true]⟩) (by simp)
  intro d hd
  simp only [List.singleton_append, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- A name matching for the example: the `NameMatching` of the path
examples' configuration. -/
abbrev selfMatching : NameMatching := Path.Examples.config.nameMatching

theorem selfName_match : DnMatch selfMatching selfName selfName := by
  refine ⟨rfl, ?_⟩
  intro index within
  change index < 1 at within
  have zero : index = 0 := by omega
  subst index
  refine ⟨rfl, ?_⟩
  intro attributeValue hmem
  change attributeValue ∈ [⟨oidDomainComponent, Str.der ⟨.ia5, [114]⟩⟩] at hmem
  obtain rfl := List.mem_singleton.mp hmem
  refine ⟨_, List.mem_singleton_self _, rfl, ?_⟩
  unfold NameMatching.valueMatch
  rw [ite_eq_left (Or.inl rfl)]
  exact ⟨[114], [114], rfl, rfl, rfl⟩

open Path.Examples in
/-- The issuer's record of issuing `selfCert`. -/
def selfIssued : IssuedCertificate where
  parsed := selfCert
  decoded := ⟨selfCert_syntax, trivial⟩
  issuer := 0
  subject := 0
  signingKey := ⟨⟨⟨[1, 3, 101, 112]⟩, none⟩, [true]⟩
  issuedAt := day 1
  issuedAtValid := Properties.dateTime_valid_of (by simp [day])
    (by simp [day, Asn1Spec.ValidDate, Asn1Spec.daysInMonth]) (by simp [day]) (by simp [day])
    (by simp [day]) rfl

/-- The issuer's facts when it issues `selfCert` and nothing else: it
supports every extension, has issued only this certificate and no CRL,
verified no names, ends no status maintenance, and binds no identity. -/
def selfContext : IssuanceContext where
  current := selfIssued
  supportsExtension _ := True
  certificates c := c = selfIssued
  crls _ := False
  matching := selfMatching
  namingDomain _ := 0
  verifiedNames _ := False
  purposeAllocations _ := False
  distributionCrl _ := none
  retrieves _ := none
  directoryCrls _ _ := False
  statusMaintenanceEnds := none
  statusMaintenanceTimeValid _ h := by cases h
  validPaths _ _ := False
  pathTimesValid _ _ h := h.elim
  selfSigned := true
  signsCertificates := false
  signsCrls := false
  legacyEncoding _ := False
  crlIssuedByCertIssuer _ := False
  crlIssuerIsDirectoryEntry _ := False
  accessVia _ := .other
  ldapCrlLocation _ _ _ := False
  ldapCertLocation _ _ _ := False
  boundIdentities _ := False

theorem selfContext_selfSigned : selfContext.SelfSigned selfCert :=
  ⟨rfl, rfl, selfName_match⟩

theorem selfCert_no_violation : ∀ r, ¬ selfCert.Violates r := by
  intro r
  cases r <;>
    simp [Parsed.Violates, Parsed.HasV, Parsed.Has, Parsed.pairs, Parsed.extensions, Parsed.tbs, selfCert,
      selfName, intContent, intBytes, AttributeValueOk, directoryStringBound, oidDomainComponent,
      oidAtCountryName, oidAtSerialNumber, oidAtDnQualifier, oidEmailAddress, oidAtCommonName, oidAtName,
      oidAtSurname, oidAtGivenName, oidAtInitials, oidAtGenerationQualifier, oidAtLocalityName,
      oidAtStateOrProvinceName, oidAtOrganizationName, oidAtOrganizationalUnitName, oidAtTitle,
      oidAtPseudonym, idAt, Parsed.CriticalOid, Parsed.HasOid, Parsed.isCA, Parsed.keyUsageBit,
      Parsed.AltName, Parsed.Subtree, Parsed.Policy, Parsed.DistPoints, Parsed.NameAt, Parsed.ATVs,
      Time.dateTime, Path.Examples.day]
  exact ⟨_, rfl⟩

theorem selfCert_no_caOnly : ∀ r, ¬ selfCert.ViolatesCaOnly r := by
  intro r
  cases r
  simp [Parsed.ViolatesCaOnly, selfCert, Parsed.tbs]

theorem selfCert_no_issuance : ∀ r, ¬ selfCert.ViolatesIssuance selfContext r := by
  have ss := selfContext_selfSigned
  intro r
  cases r
  case contextFactsInconsistent =>
    simp only [Parsed.ViolatesIssuance]
    rintro (h | h | h | h | ⟨ds, d, crl, hds, -⟩)
    · exact h rfl
    · exact h rfl
    · exact h.2 ss
    · simp [selfContext] at h
    · simp [Parsed.DistPoints, Parsed.HasV, Parsed.Has, Parsed.pairs, Parsed.extensions, Parsed.tbs,
        selfCert] at hds
  case directoryStringEncoding =>
    simp only [Parsed.ViolatesIssuance]
    rintro ⟨a, s, hsome, -, -, -, hcase⟩
    have ha : a = ⟨oidDomainComponent, Str.der ⟨.ia5, [114]⟩⟩ := by
      rcases hcase with ⟨⟨r, hr, har⟩, -⟩ | ⟨⟨n, r, halt, -⟩, -⟩
      · simp only [selfCert, Parsed.tbs, selfName, List.mem_singleton] at hr
        subst hr
        simpa using har
      · simp [Parsed.AltName, Parsed.HasV, Parsed.Has, Parsed.pairs, Parsed.extensions, Parsed.tbs,
          selfCert] at halt
    subst ha
    simp [directoryStringBound, oidDomainComponent, oidAtName, oidAtSurname, oidAtGivenName, oidAtInitials,
      oidAtGenerationQualifier, oidAtCommonName, oidAtLocalityName, oidAtStateOrProvinceName,
      oidAtOrganizationName, oidAtOrganizationalUnitName, oidAtTitle, oidAtPseudonym, idAt] at hsome
  case authorityKeyIdentifierMissing =>
    simp only [Parsed.ViolatesIssuance]
    exact fun h => h.1 ss
  all_goals
    simp [Parsed.ViolatesIssuance, selfContext, IssuanceContext.CertSigner, IssuanceContext.CrlSigner,
      Parsed.HasV, Parsed.Has, Parsed.pairs, Parsed.extensions, Parsed.tbs, Parsed.isCA, Parsed.Subtree,
      Parsed.DistPoints, Parsed.keyUsagePresent, Parsed.keyUsageBit, Parsed.SubjectAltName, selfIssued,
      oidDomainComponent, oidEmailAddress, selfCert, selfName]

/-- RFC 5280 4.1, 4.2: `selfCert` is a certificate a conforming CA may issue
under `selfContext`. -/
theorem selfSigned_conforming : Conforming selfContext selfCert :=
  ⟨⟨selfCert_syntax, trivial⟩, selfCert_no_violation, selfCert_no_caOnly, selfCert_no_issuance⟩

/-- An encoder that never produces output does not meet `EncoderSpec`. -/
theorem encodeNothing_fails : ¬ EncoderSpec (fun _ _ => none) := by
  intro h
  have := ((h selfContext selfCert).1).mpr selfSigned_conforming
  cases this

end Properties
end X509Spec

end
