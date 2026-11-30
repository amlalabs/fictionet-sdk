import Charsets.Iso2022
import Charsets.PrepFacts
import Charsets.Repertoire
import X509.Facts.PathExamples

section

namespace X509Spec
open Classical
export Asn1Spec (digits2 digits4 utf8Encode Oid StringKind Node Node.prim Node.cons Node.tag Node.encode Node.encodeAll Node.IsDer Tag Tag.univ
  Tag.ctx TagClass SetOfOrder lexLe)
export Charsets.Iso2022 (held)
noncomputable section
/-! ## RFC examples

Certificate components from RFC 5280 Appendix C are compared with their
published DER lengths and bytes. These check the spec's name, time and
extension encodings; they do not assert cryptographic validity of the
historical sample signatures.
-/

/- RFC text (verbatim):
RFC 5280 Appendix C.1:
C.1.  RSA Self-Signed Certificate

   This appendix contains an annotated hex dump of a 578 byte version 3
   certificate.  The certificate contains the following information:

   (a)  the serial number is 17;
   (b)  the certificate is signed with RSA and the SHA-1 hash algorithm;
   (c)  the issuer's distinguished name is
        cn=Example CA,dc=example,dc=com;
   (d)  the subject's distinguished name is
        cn=Example CA,dc=example,dc=com;
   (e)  the certificate was issued on April 30, 2004 and expired on
        April 30, 2005;
   (f)  the certificate contains a 1024-bit RSA public key;
   (g)  the certificate contains a subject key identifier extension
        generated using method (1) of Section 4.2.1.2; and
   (h)  the certificate is a CA certificate (as indicated through the
        basic constraints extension).
-/
def exampleCaName : DName :=
  [[⟨oidDomainComponent, Str.der ⟨.ia5, "com".toUTF8.toList⟩⟩],
   [⟨oidDomainComponent, Str.der ⟨.ia5, "example".toUTF8.toList⟩⟩],
   [⟨oidAtCommonName, Str.der ⟨.printable, "Example CA".toUTF8.toList⟩⟩]]

end
namespace MailExamples
end MailExamples
end X509Spec

end

section

namespace X509Spec.Path.Examples

/- No RFC rule: a test value for the path validation examples -/
def red : Oid := ⟨[1, 2, 3]⟩
/- No RFC rule: a test value for the path validation examples -/
def gold : Oid := ⟨[1, 2, 4]⟩
/- No RFC rule: a test value for the path validation examples -/
def blue : Oid := ⟨[1, 2, 5]⟩
/- No RFC rule: a test value for the path validation examples -/
def alphabet : List Oid := [oidAnyPolicy, red, gold, blue]

/- No RFC rule: a test value for the path validation examples -/
/-- The example policy with a status source that reports the example leaf
revoked, and every other certificate's status unknown. -/
def revokedConfig : Config :=
  { config with revocation := .requireGood fun _ _ _ _ cert =>
      if cert.encode == leaf.encode then .revoked else .unknown }

private theorem candidateInputs : InputsOk anchor (day 2) candidate :=
  ⟨timeValid 2 (by decide) (by decide), by decide,
    by simp [Candidate.certificates, candidate, anchor, TrustAnchor.encoding]⟩

/-- The leaf alone, from the example anchor, fails path validation with
`revoked` under `revokedConfig`. -/
private theorem candidate_revoked :
    validate revokedConfig anchor (day 2) candidate = .error .revoked := by
  have recognition : revokedConfig.recognition = config.recognition := rfl
  have names : revokedConfig.nameMatching = config.nameMatching := rfl
  have signatures : revokedConfig.signature = config.signature := rfl
  have verifiers : revokedConfig.verifier = config.verifier := rfl
  have explicitPolicy : revokedConfig.requireExplicitPolicy = config.requireExplicitPolicy := rfl
  have mapping : revokedConfig.inhibitMapping = config.inhibitMapping := rfl
  have anyPolicy : revokedConfig.inhibitAnyPolicy = config.inhibitAnyPolicy := rfl
  have state : initialState revokedConfig anchor candidate = initialState config anchor candidate := by
    unfold initialState; rw [explicitPolicy, mapping, anyPolicy]
  have syntactic : certificateOk revokedConfig leaf := by
    unfold certificateOk; rw [recognition]; exact leafBasic.1
  have issuer : issuedBy revokedConfig (initialState revokedConfig anchor candidate) leaf := by
    unfold issuedBy; rw [names, state]; exact leafBasic.2.1
  have signed : signatureValid revokedConfig (initialState revokedConfig anchor candidate) leaf := by
    unfold signatureValid; rw [signatures, verifiers, state]; exact leafBasic.2.2.1
  have valid : validAt (day 2) leaf := leafBasic.2.2.2.1
  have notGood : ¬ revocationOk revokedConfig.revocation (day 2)
      (initialState revokedConfig anchor candidate) leaf := by
    simp [revocationOk, revokedConfig, Parsed.encode]
  have failure : revocationFailure revokedConfig.revocation (day 2)
      (initialState revokedConfig anchor candidate) leaf = .revoked := by
    simp [revocationFailure, revokedConfig, Parsed.encode]
  unfold validate
  rw [ite_eq_left candidateInputs]
  change (do
    checkCertificate revokedConfig (day 2) (initialState revokedConfig anchor candidate) leaf true
      (certificatePolicies revokedConfig (initialState revokedConfig anchor candidate) leaf true)
    _) = _
  simp [checkCertificate, syntactic, issuer, signed, valid, notGood, failure, bind,
    Except.bind]

/-- Section 6.1.3(a)(3) on a whole path: the leaf, sent alone, is a path a
TLS service could select from the example store, and path validation fails
it with `revoked` once the status source reports it revoked. -/
theorem revoked_path_rejected :
    ∃ path, TlsCertificate.SelectedPath ⟨[anchor], []⟩ [leaf.encode] anchor path ∧
      validate revokedConfig anchor (day 2) path = .error .revoked :=
  ⟨candidate, ⟨List.mem_singleton_self _, [], rfl, rfl, by simp [candidate]⟩, candidate_revoked⟩

/-- The leaf alone, as a path, fails with `revoked`. -/
theorem candidate_leaf_revoked :
    validate revokedConfig anchor (day 2) ⟨[], leaf⟩ = .error .revoked := candidate_revoked

/-- Every path a TLS service can select for the leaf alone from the example
store starts at the example anchor, has no intermediates, has the leaf's
encoding as its target, and passes the input checks. -/
theorem leaf_selected {anchor' : TrustAnchor} {path : Candidate}
    (selected : TlsCertificate.SelectedPath ⟨[anchor], []⟩ [leaf.encode] anchor' path) :
    anchor' = anchor ∧ path.intermediates = [] ∧ path.target.encode = leaf.encode ∧
      InputsOk anchor' (day 2) path := by
  obtain ⟨mem, rest, entries, _, inStore⟩ := selected
  obtain ⟨same, restNil⟩ := List.cons.inj entries
  subst restNil
  have isAnchor : anchor' = anchor := List.mem_singleton.mp mem
  subst isAnchor
  obtain ⟨intermediates, target⟩ := path
  cases intermediates with
  | cons ca _ =>
    rcases inStore ca (List.mem_cons_self ..) with absent | absent <;> simp at absent
  | nil =>
    refine ⟨rfl, rfl, same.symm, candidateInputs.1, by simp [Candidate.certificates], ?_⟩
    intro cert mem'
    simp only [Candidate.certificates, List.nil_append, List.mem_singleton] at mem'
    subst mem'
    have leafOk := candidateInputs.2.2 leaf (by simp [Candidate.certificates, candidate])
    simp only at same ⊢
    rw [← same]
    exact leafOk

/-- The last step of a walk never reports `pathInput`: that failure is only
the input check's. -/
theorem checkCertificate_not_pathInput (cfg : Config) (time : DateTime) (state : State)
    (cert : Parsed) (final : Bool) (policies : PolicyLevel) :
    checkCertificate cfg time state cert final policies ≠ .error .pathInput := by
  unfold checkCertificate revocationFailure
  repeat' split
  all_goals simp_all

theorem walk_target_not_pathInput (cfg : Config) (time : DateTime) (target : Parsed)
    (state : State) : walk cfg time target state [] ≠ .error .pathInput := by
  simp only [walk, bind, Except.bind]
  cases h : checkCertificate cfg time state target true (certificatePolicies cfg state target true) with
  | error e =>
    intro same
    simp only [Except.error.injEq] at same
    subst same
    exact checkCertificate_not_pathInput _ _ _ _ _ _ h
  | ok _ =>
    simp only
    split <;> simp

/- No RFC rule: a test value for the path validation examples -/
def withExtensions (parsed : Parsed) (values : List ExtValue) : Parsed :=
  ⟨{ parsed.cert with tbsCertificate := { parsed.tbs with
      extensions := some (values.map fun value => ⟨value.oid, false, value.der.encode⟩) } },
    values.map ExtnContent.known⟩

/- No RFC rule: a test value for the path validation examples -/
def dnsName : Bytes := "WWW.Example.Com".toUTF8.toList
/- No RFC rule: a test value for the path validation examples -/
def dnsLeaf : Parsed := withExtensions leaf [.subjectAltName [.dNSName dnsName]]

theorem dnsLeafName : dnsLeaf.SubjectAltName (.dNSName dnsName) :=
  ⟨[.dNSName dnsName], ⟨false, _, List.mem_singleton_self _, rfl⟩, List.mem_singleton_self _⟩

/- No RFC rule: the labels of the example reference identifier -/
def exampleLabels : List (List Nat) :=
  [Charsets.Punycode.ascii "www", Charsets.Punycode.ascii "example", Charsets.Punycode.ascii "com"]

/-! ## A TLS server leaf (RFC 8446 section 4.4.2.4, RFC 5280 sections 4.2.1.6 and 6, RFC 6125)

The example leaf with one subjectAltName naming the server's IPv4 address,
192.0.2.1 (RFC 5737's documentation range). The extension is not critical:
4.2.1.6 requires criticality only when the subject field is empty. A client
that connected to that address authenticates the leaf, sent alone, against
the example anchor. -/

/- No RFC rule: a test value for the path validation examples -/
/-- The server's IPv4 address. -/
def serverAddress : Bytes := [192, 0, 2, 1]

/- No RFC rule: a test value for the path validation examples -/
/-- The leaf's subjectAltName. -/
def serverAltName : ExtValue := .subjectAltName [.iPAddress serverAddress]

/- No RFC rule: a test value for the path validation examples -/
/-- The Ed25519 signature of the RFC 8032 7.1 TEST 1 private key on the
server leaf's DER tbsCertificate (`server_signature_verifies` checks it). -/
def serverLeafSignature : Bytes := [10, 91, 235, 55, 55, 6, 89, 68, 112, 59, 82, 116, 116, 35, 207, 247,
  200, 207, 51, 24, 18, 236, 245, 253, 44, 28, 71, 60, 14, 250, 139, 185,
  232, 137, 197, 20, 173, 213, 6, 77, 59, 112, 11, 169, 38, 54, 216, 196,
  193, 152, 245, 63, 247, 159, 75, 114, 212, 3, 103, 130, 236, 65, 17, 2]

/- No RFC rule: a test value for the path validation examples -/
/-- The example leaf with the server's subjectAltName, signed again. -/
def serverLeaf : Parsed :=
  let unsigned := withExtensions leaf [serverAltName]
  ⟨{ unsigned.cert with signatureValue := Algorithms.octetBits serverLeafSignature },
    unsigned.contents⟩

/- No RFC rule: a test value for the path validation examples -/
/-- The example policy, with its signature and status fixtures bound to
`serverLeaf` instead of `leaf`. -/
def serverConfig : Config :=
  { config with
    signature := fun alg key tbs signature =>
      alg.algorithm = algorithm.algorithm ∧
      alg.der.encode = algorithm.der.encode ∧ key.der.encode = issuerKey.der.encode ∧
      tbs = serverLeaf.tbs.der.encode ∧ signature = serverLeaf.cert.signatureValue
    revocation := .requireGood fun _ time _ key cert =>
      if time == day 2 && key.der.encode == issuerKey.der.encode &&
          cert.encode == serverLeaf.encode
        then .good else .unknown }

/- No RFC rule: a test value for the path validation examples -/
def serverCandidate : Candidate := ⟨[], serverLeaf⟩

/-- The subjectAltName's encoding is one well-formed DER value. -/
private theorem serverAltName_wf : serverAltName.der.IsDer held := by
  change (seqDer [.prim (Asn1Spec.Tag.ctx 7) serverAddress]).IsDer held
  refine Properties.seqDer_isDer (Properties.lengthEncodable_lt (by decide +kernel)) ?_
  simp only [List.mem_singleton, forall_eq]
  exact Properties.ctxPrim_isDer (Properties.lengthEncodable_lt (by decide +kernel))

/-- The leaf's extension block, `[3] { SEQUENCE { the subjectAltName } }`. -/
private theorem serverExtensions_wf :
    (Node.cons (Asn1Spec.Tag.ctx 3) [seqDer ([serverAltName].map fun value =>
      Extension.der ⟨value.oid, false, value.der.encode⟩)]).IsDer held := by
  have oidWF : (oidDer oidSubjectAltName).IsDer held :=
    Properties.oidDer_isDer (by simp [oidSubjectAltName, idCe, Asn1Spec.Oid.valid])
      (Properties.lengthEncodable_lt (by decide +kernel))
  have octetsWF : (octetsDer serverAltName.der.encode).IsDer held :=
    Properties.octetsDer_isDer _ (Properties.lengthEncodable_lt (by decide +kernel))
  have extWF : (Extension.der ⟨serverAltName.oid, false, serverAltName.der.encode⟩).IsDer held := by
    refine Properties.seqDer_isDer (Properties.lengthEncodable_lt (by decide +kernel)) ?_
    intro d member
    simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact oidWF
    · exact octetsWF
  refine Properties.ctxCons_isDer (Properties.lengthEncodable_lt (by decide +kernel)) ?_
  simp only [List.mem_singleton, forall_eq]
  refine Properties.seqDer_isDer (Properties.lengthEncodable_lt (by decide +kernel)) ?_
  simp only [List.map_cons, List.map_nil, List.mem_singleton, forall_eq]
  exact extWF

theorem serverLeafSyntax : serverLeaf.cert.Syntax := by
  have base := leafSyntax
  obtain ⟨o1, o2, o3, n1, n2, t1, t2, _, wf⟩ := base
  refine ⟨o1, o2, o3, n1, n2, t1, t2, ?_, ?_⟩
  · intro es same
    simp only [serverLeaf, withExtensions, Parsed.tbs, Option.some.injEq] at same
    subst same
    simp [serverAltName, ExtValue.oid, oidSubjectAltName, idCe, Asn1Spec.Oid.valid]
  · change (seqDer [leaf.tbs.der, algorithm.der, bitsDer (Algorithms.octetBits leafSignature)]).IsDer held
      at wf
    have kids := Asn1Spec.Node.IsDer.children wf
    have tbsWF := kids leaf.tbs.der (by simp)
    have algWF := kids algorithm.der (by simp)
    have bitsWF : (bitsDer (Algorithms.octetBits serverLeafSignature)).IsDer held :=
      Properties.bitsDer_isDer _ (Properties.lengthEncodable_lt (by decide +kernel))
    change (seqDer [Node.cons (Asn1Spec.Tag.ctx 0) [intDer 2], intDer 1, algorithm.der, rootName.der,
      (Validity.der ⟨.utc (day 1), .utc (day 2)⟩), leafName.der, leafKey.der]).IsDer held at tbsWF
    have fields := Asn1Spec.Node.IsDer.children tbsWF
    change (seqDer [seqDer [Node.cons (Asn1Spec.Tag.ctx 0) [intDer 2], intDer 1, algorithm.der, rootName.der,
      (Validity.der ⟨.utc (day 1), .utc (day 2)⟩), leafName.der, leafKey.der,
      Node.cons (Asn1Spec.Tag.ctx 3) [seqDer ([serverAltName].map fun value =>
        Extension.der ⟨value.oid, false, value.der.encode⟩)]],
      algorithm.der, bitsDer (Algorithms.octetBits serverLeafSignature)]).IsDer held
    refine Properties.seqDer_isDer (Properties.lengthEncodable_lt (by decide +kernel)) ?_
    intro d member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · refine Properties.seqDer_isDer (Properties.lengthEncodable_lt (by decide +kernel)) ?_
      intro d member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact serverExtensions_wf
        | exact fields _ (by simp)
    · exact algWF
    · exact bitsWF

theorem serverPairs :
    serverLeaf.pairs = [(⟨oidSubjectAltName, false, serverAltName.der.encode⟩, .known serverAltName)] :=
  rfl

/-- Only the subjectAltName is present. -/
theorem serverHasV {v : ExtValue} (has : serverLeaf.HasV v) : v = serverAltName := by
  obtain ⟨_, _, member, _⟩ := has
  rw [serverPairs] at member
  simp only [List.mem_singleton, Prod.mk.injEq, ExtnContent.known.injEq] at member
  exact member.2

/-- RFC 5280 4.1.1.3 with RFC 8410 6 and RFC 8032 5.1.7: the server leaf's
signature verifies under the anchor's Ed25519 key. -/
theorem server_signature_verifies :
    Algorithms.SignatureVerifies serverConfig.verifier serverLeaf.cert.signatureAlgorithm issuerKey
      serverLeaf.tbs.der.encode serverLeaf.cert.signatureValue := by
  intro _
  refine ⟨.ed25519, .ed25519 issuerPublicKey, .ed25519, .ed25519 issuerPublicKey, trivial,
    fun _ => ⟨serverLeafSignature, rfl, ?_⟩⟩
  show CryptoSpec.ed25519Verify false (Algorithms.toWire issuerPublicKey)
    (Algorithms.toWire serverLeaf.tbs.der.encode) (Algorithms.toWire serverLeafSignature) = true
  decide +kernel

private theorem serverBasic :
    BasicOk serverConfig (day 2) (initialState serverConfig anchor serverCandidate) serverLeaf true []
      := by
  refine ⟨⟨⟨serverLeafSyntax, ?_⟩, by simp [Parsed.extensions, serverLeaf,
      withExtensions, Parsed.tbs], ?_⟩, ?_,
      ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, server_signature_verifies⟩, ?_, ?_, ?_,
      Or.inl (by decide)⟩
  · simp only [serverLeaf, withExtensions, Parsed.extensions, Parsed.tbs, List.map_cons,
      List.map_nil, Option.getD_some, ContentsMatch]
    refine ⟨?_, trivial⟩
    split
    · exact ⟨serverAltName, rfl, rfl, ⟨by simp, by simp [GeneralName.Syntax]⟩, serverAltName_wf,
        rfl⟩
    · rename_i unknown
      exact absurd (by simp [serverConfig, config, Recognition.full, knownExtensionOids,
        serverAltName, ExtValue.oid]) unknown
  · intro rule
    cases rule <;> simp [Parsed.Must, Parsed.Has, Parsed.NameAt, serverPairs, serverConfig, config,
      Recognition.full, serverAltName]
    rename_i site
    cases site <;> simp
  · change DnMatch matching rootName rootName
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
  · simp [validAt, Parsed.InValidityPeriod, DateTime.Le, DateTime.key, lexLe, serverLeaf,
      withExtensions, leaf, Parsed.tbs, day, Time.dateTime]
  · change (if _ then RevocationStatus.good else .unknown) = .good
    decide +kernel
  · right
    simp [initialNamesAllow, serverConfig, config, SubtreesMustReject, initialState]

theorem server_accepts :
    ∃ result, validate serverConfig anchor (day 2) serverCandidate = .ok result := by
  refine ⟨targetResult serverConfig (initialState serverConfig anchor serverCandidate) serverLeaf [],
    ?_⟩
  apply validate_ok_iff.mpr
  refine ⟨⟨timeValid 2 (by decide) (by decide), by decide, ?_⟩, ?_⟩
  · simp [Candidate.certificates, serverCandidate, anchor, TrustAnchor.encoding]
  · apply Processes.target serverBasic
    left
    have none_ : ¬ ∃ mapping, serverLeaf.HasV (.policyConstraints (some 0) mapping) := by
      rintro ⟨_, has⟩
      cases serverHasV has
    simp [targetExplicit, none_, initialState, serverConfig, config, serverCandidate,
      Candidate.certificates]

end X509Spec.Path.Examples

end
