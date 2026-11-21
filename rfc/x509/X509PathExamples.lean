import X509TlsCertificate
import X509Properties.Content

namespace X509Spec.Path.Examples

/- No RFC rule: a test value for the path validation examples -/
private def red : Oid := ⟨[1, 2, 3]⟩
/- No RFC rule: a test value for the path validation examples -/
private def gold : Oid := ⟨[1, 2, 4]⟩
/- No RFC rule: a test value for the path validation examples -/
private def blue : Oid := ⟨[1, 2, 5]⟩
/- No RFC rule: a test value for the path validation examples -/
private def alphabet : List Oid := [oidAnyPolicy, red, gold, blue]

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

/- No RFC rule: a test value for the path validation examples -/
private def rootName : DName :=
  [[⟨oidDomainComponent, Str.der ⟨.ia5, [114]⟩⟩]]

/- No RFC rule: a test value for the path validation examples -/
private def leafName : DName :=
  [[⟨oidDomainComponent, Str.der ⟨.ia5, [108]⟩⟩]]

/- No RFC rule: a test value for the path validation examples -/
def day (date : Nat) : DateTime := ⟨2026, 1, date, 0, 0, 0, []⟩

/- No RFC rule: a test value for the path validation examples -/
private def algorithm : AlgorithmIdentifier := ⟨⟨[1, 3, 101, 112]⟩, none⟩
/- No RFC rule: a test value for the path validation examples -/
/- No RFC rule: a test value for the path validation examples -/
/-- The issuer's Ed25519 public key: the public key of RFC 8032 7.1 TEST 1. -/
def issuerPublicKey : Bytes := [215, 90, 152, 1, 130, 177, 10, 183, 213, 75, 254, 211, 201, 100, 7, 58,
  14, 225, 114, 243, 218, 166, 35, 37, 175, 2, 26, 104, 247, 7, 81, 26]
/- No RFC rule: a test value for the path validation examples -/
private def issuerKey : SubjectPublicKeyInfo := ⟨algorithm, Algorithms.octetBits issuerPublicKey⟩
/- No RFC rule: a test value for the path validation examples -/
private def leafKey : SubjectPublicKeyInfo := ⟨algorithm, [true]⟩

/- No RFC rule: a test value for the path validation examples -/
/-- The Ed25519 signature of the RFC 8032 7.1 TEST 1 private key on the
leaf's DER tbsCertificate (`leaf_signature_verifies` checks it). -/
def leafSignature : Bytes := [232, 64, 212, 132, 1, 183, 155, 184, 204, 139, 20, 80, 206, 113, 36, 136,
  169, 139, 15, 21, 143, 103, 72, 173, 152, 82, 106, 197, 203, 55, 160, 233,
  240, 58, 0, 28, 139, 119, 57, 189, 229, 85, 135, 82, 196, 245, 1, 25,
  163, 9, 155, 60, 16, 69, 178, 228, 84, 222, 218, 116, 110, 136, 115, 1]

/- No RFC rule: a test value for the path validation examples -/
def leaf : Parsed :=
  ⟨⟨⟨2, 1, algorithm, rootName, ⟨.utc (day 1), .utc (day 2)⟩, leafName,
    leafKey, none, none, none⟩, algorithm, Algorithms.octetBits leafSignature⟩, []⟩

/- No RFC rule: a test value for the path validation examples -/
def anchor : TrustAnchor := .key rootName issuerKey
/- No RFC rule: a test value for the path validation examples -/
private def candidate : Candidate := ⟨[], leaf⟩

/- No RFC rule: a test value for the path validation examples -/
private def matching : NameMatching where
  comparesLegacy _ := false
  teletexToUnicode _ := none
  otherMatch _ a b := a = b
  otherSymm _ _ _ := Eq.symm
  otherTrans _ _ _ _ := Eq.trans
  otherWithin _ _ := False
  boundedWithin _ _ := False

/- No RFC rule: a test value for the path validation examples -/
/-- A signature and a status fixture bound to this one leaf, issuer key,
and instant. The example checks the path relation's inputs and outputs. -/
def config : Config where
  recognition := Recognition.full
  nameMatching := matching
  signature alg key tbs signature :=
    alg.algorithm = algorithm.algorithm ∧
    alg.der.encode = algorithm.der.encode ∧ key.der.encode = issuerKey.der.encode ∧
    tbs = leaf.tbs.der.encode ∧ signature = leaf.cert.signatureValue
  verifier := ⟨false, false, false⟩
  revocation := .requireGood fun _ time _ key cert =>
    if time == day 2 && key.der.encode == issuerKey.der.encode && cert.encode == leaf.encode
      then .good else .unknown
  legacyCA _ := False

private theorem nameSyntax (b : UInt8) : DName.Syntax
    [[⟨oidDomainComponent, Str.der ⟨.ia5, [b]⟩⟩]] := by
  simp [DName.Syntax, RDN.Syntax, Asn1Spec.SetOfOrder, oidDomainComponent,
    Asn1Spec.Oid.valid]

private theorem timeValid (d : Nat) (lo : 1 ≤ d) (hi : d ≤ 31) : (day d).Valid :=
  Properties.dateTime_valid_of (by simp [day])
    (by simp [day, Asn1Spec.ValidDate, Asn1Spec.daysInMonth]; omega)
    (by simp [day]) (by simp [day]) (by simp [day]) rfl

theorem leafSyntax : leaf.cert.Syntax := by
  have signatureOid : algorithm.algorithm.valid := by
    simp [algorithm, Asn1Spec.Oid.valid]
  have utcValid (d : Nat) (lo : 1 ≤ d) (hi : d ≤ 31) : UtcOk (day d) :=
    Properties.utcOk_of (by simp [day]) (by simp [day])
      (by simp [day, Asn1Spec.ValidDate, Asn1Spec.daysInMonth]; omega) (by simp [day])
      (by simp [day]) (by simp [day]) rfl
  refine ⟨signatureOid, signatureOid, signatureOid, nameSyntax _, nameSyntax _,
    utcValid 1 (by decide) (by decide), utcValid 2 (by decide) (by decide), ?_, ?_⟩
  · simp [leaf]
  · have algWF : algorithm.der.IsDer held := by
      change (seqDer [oidDer ⟨[1, 3, 101, 112]⟩]).IsDer held
      refine Properties.seqDer_isDer (Properties.lengthEncodable_lt (by decide +kernel)) ?_
      simp only [List.mem_singleton, forall_eq]
      exact Properties.oidDer_isDer signatureOid (Properties.lengthEncodable_lt (by decide +kernel))
    have nameWF (b : UInt8) (hb : b = 114 ∨ b = 108) :
        (DName.der [[⟨oidDomainComponent, Str.der ⟨.ia5, [b]⟩⟩]]).IsDer held := by
      have stringWF : (Str.der ⟨.ia5, [b]⟩).IsDer held :=
        Properties.ia5Der_isDer (by rcases hb with rfl | rfl <;> decide)
      have codeWF : (oidDer oidDomainComponent).IsDer held :=
        Properties.oidDer_isDer (by simp [oidDomainComponent, Asn1Spec.Oid.valid])
          (Properties.lengthEncodable_lt (by decide +kernel))
      change (seqDer [setDer [seqDer [oidDer oidDomainComponent, Str.der ⟨.ia5, [b]⟩]]]).IsDer held
      have pairWF : (seqDer [oidDer oidDomainComponent, Str.der ⟨.ia5, [b]⟩]).IsDer held := by
        refine Properties.seqDer_isDer (Properties.lengthEncodable_lt ?_) ?_
        · rcases hb with rfl | rfl <;> decide +kernel
        · intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact codeWF
          · exact stringWF
      refine Properties.seqDer_isDer (Properties.lengthEncodable_lt ?_) ?_
      · rcases hb with rfl | rfl <;> decide +kernel
      simp only [List.mem_singleton, forall_eq]
      refine Properties.setDer_isDer (Properties.lengthEncodable_lt ?_) (Properties.setOrder_single _) ?_
      · rcases hb with rfl | rfl <;> decide +kernel
      simp only [List.mem_singleton, forall_eq]
      exact pairWF
    change (seqDer [leaf.tbs.der, algorithm.der, bitsDer (Algorithms.octetBits leafSignature)]).IsDer held
    refine Properties.seqDer_isDer (Properties.lengthEncodable_lt (by decide +kernel)) ?_
    have tbsWF : leaf.tbs.der.IsDer held := by
      change (seqDer [Node.cons (Asn1Spec.Tag.ctx 0) [intDer 2], intDer 1, algorithm.der, rootName.der,
        (Validity.der ⟨.utc (day 1), .utc (day 2)⟩), leafName.der, leafKey.der]).IsDer held
      refine Properties.seqDer_isDer (Properties.lengthEncodable_lt (by decide +kernel)) ?_
      have versionWF : (Node.cons (Asn1Spec.Tag.ctx 0) [intDer 2]).IsDer held := by
        refine Properties.ctxCons_isDer (Properties.lengthEncodable_lt (by decide +kernel)) ?_
        simp only [List.mem_singleton, forall_eq]
        exact Properties.intDer_isDer 2 (Properties.lengthEncodable_lt (by decide +kernel))
      have validityWF : (Validity.der ⟨.utc (day 1), .utc (day 2)⟩).IsDer held := by
        refine Properties.seqDer_isDer (Properties.lengthEncodable_lt (by decide +kernel)) ?_
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact Properties.utcDer_isDer (utcValid 1 (by decide) (by decide))
        · exact Properties.utcDer_isDer (utcValid 2 (by decide) (by decide))
      have keyWF : leafKey.der.IsDer held := by
        change (seqDer [algorithm.der, bitsDer [true]]).IsDer held
        refine Properties.seqDer_isDer (Properties.lengthEncodable_lt (by decide +kernel)) ?_
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact algWF
        · exact Properties.bitsDer_isDer [true] (Properties.lengthEncodable_lt (by decide +kernel))
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact versionWF
      · exact Properties.intDer_isDer 1 (Properties.lengthEncodable_lt (by decide +kernel))
      · exact algWF
      · exact nameWF 114 (.inl rfl)
      · exact validityWF
      · exact nameWF 108 (.inr rfl)
      · exact keyWF
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact tbsWF
    · exact algWF
    · exact Properties.bitsDer_isDer _ (Properties.lengthEncodable_lt (by decide +kernel))

/-- RFC 5280 4.1.1.3 with RFC 8410 6 and RFC 8032 5.1.7: the leaf's
signature verifies under the anchor's Ed25519 key. -/
theorem leaf_signature_verifies :
    Algorithms.SignatureVerifies config.verifier leaf.cert.signatureAlgorithm issuerKey
      leaf.tbs.der.encode leaf.cert.signatureValue := by
  intro _
  refine ⟨.ed25519, .ed25519 issuerPublicKey, .ed25519, .ed25519 issuerPublicKey, trivial,
    fun _ => ⟨leafSignature, rfl, ?_⟩⟩
  show CryptoSpec.ed25519Verify false (Algorithms.toWire issuerPublicKey)
    (Algorithms.toWire leaf.tbs.der.encode) (Algorithms.toWire leafSignature) = true
  decide +kernel

private theorem leafBasic :
    BasicOk config (day 2) (initialState config anchor candidate) leaf true [] := by
  refine ⟨⟨⟨leafSyntax, trivial⟩, List.nodup_nil, ?_⟩, ?_,
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, leaf_signature_verifies⟩,
    ?_, ?_, ?_, Or.inl (by decide)⟩
  · intro rule
    cases rule <;> simp [Parsed.Must, Parsed.Has, Parsed.NameAt,
      Parsed.pairs, Parsed.extensions, Parsed.tbs, config, Recognition.full, leaf]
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
  · simp [validAt, Parsed.InValidityPeriod, DateTime.Le, DateTime.key, lexLe, leaf, Parsed.tbs, day,
      Time.dateTime]
  · change (if _ then RevocationStatus.good else .unknown) = .good
    decide +kernel
  · right
    simp [initialNamesAllow, config, SubtreesMustReject, initialState]

theorem accepts_at_notAfter :
    ∃ result, validate config anchor (day 2) candidate = .ok result ∧
      result.publicKey.subjectPublicKey = [true] := by
  refine ⟨targetResult config (initialState config anchor candidate) leaf [], ?_, rfl⟩
  apply validate_ok_iff.mpr
  refine ⟨⟨timeValid 2 (by decide) (by decide), by decide, ?_⟩, ?_⟩
  · simp [Candidate.certificates, candidate, anchor, TrustAnchor.encoding]
  · apply Processes.target leafBasic
    left
    simp [targetExplicit, Parsed.HasV, Parsed.Has, Parsed.pairs, Parsed.extensions, Parsed.tbs,
      leaf, initialState, config, candidate, Candidate.certificates]

/-- The TLS contract is satisfiable: a one-certificate client path,
presented as the exact DER of its leaf, authenticates against a store
holding its issuer's key. -/
theorem tls_client_authenticated (U : Charsets.Idna.Ucd) :
    ∃ (policy : Config) (store : TlsCertificate.TrustStore) (time : DateTime) (entries : List Bytes)
      (result : Result), TlsCertificate.Authenticated U policy store time .client entries result := by
  obtain ⟨result, ok, _⟩ := accepts_at_notAfter
  have noExtensions (v : ExtValue) : ¬ leaf.HasV v := by
    rintro ⟨_, _, member, _⟩
    simp [Parsed.pairs, leaf] at member
  refine ⟨config, ⟨[anchor], []⟩, day 2, [leaf.encode], result, anchor, candidate,
    ⟨List.mem_singleton_self _, [], rfl, rfl, by simp [candidate]⟩, validate_ok_iff.mp ok, trivial,
    fun bs has => absurd has (noExtensions _), fun purposes has => absurd has (noExtensions _)⟩

theorem revoked_certificate_rejected :
    let revoked := { config with revocation := .requireGood (fun _ _ _ _ _ => .revoked) }
    checkCertificate revoked (day 2) (initialState config anchor candidate) leaf true [] =
      .error .revoked := by
  let revoked := { config with revocation := .requireGood (fun _ _ _ _ _ => .revoked) }
  change checkCertificate revoked (day 2) (initialState config anchor candidate) leaf true [] =
    .error .revoked
  have syntactic : certificateOk revoked leaf := leafBasic.1
  have issuer : issuedBy revoked (initialState config anchor candidate) leaf := leafBasic.2.1
  have signed : signatureValid revoked (initialState config anchor candidate) leaf := leafBasic.2.2.1
  simp [checkCertificate, syntactic, issuer, signed, leafBasic.2.2.2.1, revocationOk,
    revocationFailure, revoked]

/-- Section 6.1.3(a)(3): a certificate whose status is unknown fails with
`revocation`, not `revoked`. -/
theorem unknown_status_rejected :
    let unknown := { config with revocation := .requireGood (fun _ _ _ _ _ => .unknown) }
    checkCertificate unknown (day 2) (initialState config anchor candidate) leaf true [] =
      .error .revocation := by
  let unknown := { config with revocation := .requireGood (fun _ _ _ _ _ => .unknown) }
  change checkCertificate unknown (day 2) (initialState config anchor candidate) leaf true [] =
    .error .revocation
  have syntactic : certificateOk unknown leaf := leafBasic.1
  have issuer : issuedBy unknown (initialState config anchor candidate) leaf := leafBasic.2.1
  have signed : signatureValid unknown (initialState config anchor candidate) leaf := leafBasic.2.2.1
  simp [checkCertificate, syntactic, issuer, signed, leafBasic.2.2.2.1, revocationOk,
    revocationFailure, unknown]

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

/-- Review finding S9 on the revoked fixture: a service meeting `ServiceOk`
never reports `pathInput` (unknown_ca in TLS) for the leaf alone. A path
can be selected, so "no trusted chain" does not apply, and every selectable
path passes the input checks, so no path fails with `pathInput`. -/
theorem revoked_fixture_not_pathInput
    (check : DateTime → TlsCertificate.Peer → List Bytes → Except Failure Result)
    (U : Charsets.Idna.Ucd) (ok : TlsCertificate.ServiceOk U revokedConfig ⟨[anchor], []⟩ check)
    (peer : TlsCertificate.Peer) :
    check (day 2) peer [leaf.encode] ≠ .error .pathInput := by
  intro reported
  rcases ok.failure _ _ _ _ reported with ⟨_, none⟩ | ⟨a, path, selected, failed⟩ | ⟨bad, _⟩
  · obtain ⟨path, selected, _⟩ := revoked_path_rejected
    exact none ⟨anchor, path, selected⟩
  · obtain ⟨_, inter, _, inputs⟩ := leaf_selected selected
    unfold validate at failed
    rw [ite_eq_left inputs] at failed
    obtain ⟨intermediates, target⟩ := path
    simp only at inter
    subst inter
    exact walk_target_not_pathInput _ _ _ _ failed
  · cases bad

/-- The only other failure TLS reports as unknown_ca is `issuer`. On the
fixture a conforming service reports it only for a selectable path whose
target has the leaf's exact encoding but is not the leaf: the leaf itself
fails with `revoked`. -/
theorem revoked_fixture_issuer
    (check : DateTime → TlsCertificate.Peer → List Bytes → Except Failure Result)
    (U : Charsets.Idna.Ucd) (ok : TlsCertificate.ServiceOk U revokedConfig ⟨[anchor], []⟩ check)
    (peer : TlsCertificate.Peer)
    (reported : check (day 2) peer [leaf.encode] = .error .issuer) :
    ∃ path, TlsCertificate.SelectedPath ⟨[anchor], []⟩ [leaf.encode] anchor path ∧
      path.target.encode = leaf.encode ∧ path.target ≠ leaf ∧
      validate revokedConfig anchor (day 2) path = .error .issuer := by
  rcases ok.failure _ _ _ _ reported with ⟨bad, _⟩ | ⟨a, path, selected, failed⟩ | ⟨bad, _⟩
  · cases bad
  · obtain ⟨isAnchor, inter, enc, _⟩ := leaf_selected selected
    subst isAnchor
    refine ⟨path, selected, enc, fun same => ?_, failed⟩
    obtain ⟨intermediates, target⟩ := path
    simp only at inter same
    subst inter same
    rw [candidate_leaf_revoked] at failed
    cases failed
  · cases bad

/-- No path built from the leaf alone authenticates under `revokedConfig`,
for any peer and at any time: every such path ends at a target whose
encoding is the leaf's, and the status source reports that target revoked. -/
theorem revoked_leaf_unauthenticated (U : Charsets.Idna.Ucd) (time : DateTime)
    (peer : TlsCertificate.Peer) :
    ¬ ∃ result, TlsCertificate.Authenticated U revokedConfig ⟨[anchor], []⟩ time peer
      [leaf.encode] result := by
  rintro ⟨result, _, path, ⟨_, rest, entries, _, inStore⟩, ⟨_, processed⟩, _, _⟩
  obtain ⟨same, restNil⟩ := List.cons.inj entries
  subst restNil
  obtain ⟨intermediates, target⟩ := path
  cases intermediates with
  | cons ca _ =>
    rcases inStore ca (List.mem_cons_self ..) with absent | absent <;> simp at absent
  | nil =>
    cases processed with
    | target basic _ =>
      have status := basic.2.2.2.2.1
      simp only [Parsed.encode] at same
      simp [revocationOk, revokedConfig, Parsed.encode, ← same] at status

/- No RFC rule: a test value for the path validation examples -/
private def withExtensions (parsed : Parsed) (values : List ExtValue) : Parsed :=
  ⟨{ parsed.cert with tbsCertificate := { parsed.tbs with
      extensions := some (values.map fun value => ⟨value.oid, false, value.der.encode⟩) } },
    values.map ExtnContent.known⟩

/- No RFC rule: a test value for the path validation examples -/
private def dnsName : Bytes := "WWW.Example.Com".toUTF8.toList
/- No RFC rule: a test value for the path validation examples -/
private def dnsLeaf : Parsed := withExtensions leaf [.subjectAltName [.dNSName dnsName]]

private theorem dnsLeafName : dnsLeaf.SubjectAltName (.dNSName dnsName) :=
  ⟨[.dNSName dnsName], ⟨false, _, List.mem_singleton_self _, rfl⟩, List.mem_singleton_self _⟩

/- No RFC rule: the labels of the example reference identifier -/
private def exampleLabels : List (List Nat) :=
  [Charsets.Punycode.ascii "www", Charsets.Punycode.ascii "example", Charsets.Punycode.ascii "com"]

/-- An all-ASCII reference identifier is compared as it is: its labels have
no U-label to convert (RFC 9525 §6.3). -/
theorem matches_dns_san (U : Charsets.Idna.Ucd) :
    (TlsCertificate.Peer.serverDns "www.example.com".toUTF8.toList).matches U dnsLeaf := by
  refine ⟨[46].intercalate exampleLabels, [46].intercalate exampleLabels, dnsName,
    by decide +kernel, by decide +kernel, ⟨exampleLabels, exampleLabels, by decide +kernel, rfl, rfl, rfl, ?_⟩,
    dnsLeafName, ?_⟩
  · intro i l s hl hs
    rw [hl] at hs
    cases hs
    have member : l ∈ exampleLabels := List.mem_of_getElem? hl
    simp only [exampleLabels, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;>
      exact Or.inr ⟨by unfold AsciiOnly; decide +kernel, rfl⟩
  · have presented : TlsCertificate.dnsBytes dnsName = DomainNames.text "WWW.Example.Com" := by
      decide +kernel
    have reference : ([46].intercalate exampleLabels).map Wire.byte =
        DomainNames.text "www.example.com" := by decide +kernel
    rw [presented, reference]
    exact DomainNames.exact_dnsId_example

theorem ignores_issuer_alt_name (U : Charsets.Idna.Ucd) :
    ¬ (TlsCertificate.Peer.serverDns "www.example.com".toUTF8.toList).matches U
      (withExtensions leaf [.issuerAltName [.dNSName dnsName]]) := by
  rintro ⟨_, _, _, _, _, _, ⟨names, ⟨_, extension, member, _⟩, _⟩, _⟩
  have different : ExtnContent.known (ExtValue.issuerAltName [.dNSName dnsName]) ≠
      ExtnContent.known (ExtValue.subjectAltName names) := by simp
  exact different (congrArg Prod.snd (List.mem_singleton.mp member).symm)

theorem empty_permitted_subtree_rejects_target :
    let restricted := { config with permitted := fun form => if form = .dNSName then some [] else none }
    ¬ namesAllowed restricted (initialState config anchor candidate) dnsLeaf true := by
  intro restricted allowed
  rcases allowed with ⟨_, impossible⟩ | ⟨initial, _⟩
  · cases impossible
  · have present : dnsLeaf.ConstrainedName (.dNSName dnsName) := Or.inr (Or.inl dnsLeafName)
    obtain ⟨subtree, absent, _⟩ := initial.1 _ present [] rfl
    exact List.not_mem_nil absent

theorem path_length_zero_rejects_non_self_issued_ca :
    let state := { initialState config anchor candidate with remaining := 0 }
    let ca := withExtensions leaf [.basicConstraints true none]
    checkIntermediate config state ca = .error .pathLength := by
  intro state ca
  have mapping : mappingsOk ca := by
    simp [mappingsOk, policyMappings, extensionValues, ca, withExtensions]
  have authorized : caAuthorized config ca :=
    Or.inl ⟨rfl, none, false, _, List.mem_singleton_self _, rfl⟩
  have cannotContinue : ¬ pathLengthOk config state ca := by
    rintro (selfIssued | remaining)
    · obtain ⟨_, matchName⟩ := selfIssued
      have matchRdn := matchName 0 (by decide)
      obtain ⟨_, attrs⟩ := matchRdn
      obtain ⟨found, member, _, same⟩ := attrs _ (List.mem_singleton_self _)
      change found ∈ [⟨oidDomainComponent, Str.der ⟨.ia5, [108]⟩⟩] at member
      obtain rfl := List.mem_singleton.mp member
      change NameMatching.valueMatch matching oidDomainComponent
        (Str.der ⟨.ia5, [114]⟩) (Str.der ⟨.ia5, [108]⟩) at same
      unfold NameMatching.valueMatch at same
      rw [ite_eq_left (Or.inl rfl)] at same
      obtain ⟨issuer, subject, issuerDer, subjectDer, equal⟩ := same
      have issuerBytes : [114] = issuer := congrArg Str.content (Str.der_injective issuerDer)
      have subjectBytes : [108] = subject := congrArg Str.content (Str.der_injective subjectDer)
      subst issuer
      subst subject
      have mismatch : ¬ CiEq (Bytes.codes [114]) (Bytes.codes [108]) := by
        simp [CiEq, Bytes.codes, foldCase, isUpper]
      exact mismatch equal
    · exact Nat.not_lt_zero _ remaining
  simp [checkIntermediate, mapping, authorized, cannotContinue]

/-- The example's signature policy accepts only the Ed25519 identifier. -/
theorem config_signature_oid {alg key tbs signature}
    (accepted : config.signature alg key tbs signature) : alg.algorithm = ⟨[1, 3, 101, 112]⟩ :=
  accepted.1

/-- RFC 8446 section 4.4.2.4 with RFC 5280 section 6: the path of
`accepts_at_notAfter` authenticates the leaf, sent alone, as a TLS client
certificate when the example anchor is in the trust store. -/
theorem tls_client_leaf_authenticated (U : Charsets.Idna.Ucd) :
    ∃ result, TlsCertificate.Authenticated U config ⟨[anchor], []⟩ (day 2) .client
      [leaf.encode] result := by
  obtain ⟨result, validated, _⟩ := accepts_at_notAfter
  refine ⟨result, anchor, candidate, ⟨List.mem_singleton_self _, [], rfl, rfl, ?_⟩,
    validate_ok_iff.mp validated, trivial, ?_, ?_⟩
  · intro ca member
    simp [candidate] at member
  · intro bs has
    simp [candidate, leaf, Parsed.HasV, Parsed.Has, Parsed.pairs, Parsed.extensions, Parsed.tbs] at has
  · intro purposes has
    simp [candidate, leaf, Parsed.HasV, Parsed.Has, Parsed.pairs, Parsed.extensions, Parsed.tbs] at has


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
private def serverCandidate : Candidate := ⟨[], serverLeaf⟩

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

private theorem serverPairs :
    serverLeaf.pairs = [(⟨oidSubjectAltName, false, serverAltName.der.encode⟩, .known serverAltName)] :=
  rfl

/-- Only the subjectAltName is present. -/
private theorem serverHasV {v : ExtValue} (has : serverLeaf.HasV v) : v = serverAltName := by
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

/-- RFC 8446 section 4.4.2.4 with RFC 5280 section 6 and RFC 6125: the
server leaf, sent alone, authenticates as the TLS server at 192.0.2.1 when
the example anchor is in the trust store: a valid path from the anchor, a
subjectAltName with that address, and no key usage or extended key usage
that forbids signing for server authentication. -/
theorem tls_server_leaf_authenticated (U : Charsets.Idna.Ucd) :
    ∃ result, TlsCertificate.Authenticated U serverConfig ⟨[anchor], []⟩ (day 2)
      (.serverIp serverAddress) [serverLeaf.encode] result := by
  obtain ⟨result, validated⟩ := server_accepts
  refine ⟨result, anchor, serverCandidate, ⟨List.mem_singleton_self _, [], rfl, rfl, ?_⟩,
    validate_ok_iff.mp validated, ⟨Or.inl rfl, [.iPAddress serverAddress],
      ⟨false, ⟨oidSubjectAltName, false, serverAltName.der.encode⟩,
        by change _ ∈ serverLeaf.pairs; rw [serverPairs]; exact List.mem_singleton_self _, rfl⟩,
      List.mem_singleton_self _⟩, ?_, ?_⟩
  · intro ca member
    simp [serverCandidate] at member
  · intro bs has
    cases serverHasV has
  · intro purposes has
    cases serverHasV has

/-- RFC 8032 5.1.7 through RFC 5280 6.1.3(a)(1): the leaf with the server
leaf's signature does not verify, whatever the configuration's own
signature relation says. -/
theorem leaf_other_signature_rejected (verifier : Algorithms.VerifierChoices) :
    ¬ Algorithms.SignatureVerifies verifier leaf.cert.signatureAlgorithm issuerKey
      leaf.tbs.der.encode (Algorithms.octetBits serverLeafSignature) := by
  intro verifies
  obtain ⟨s, k, named, carried, _, reference⟩ :=
    verifies (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  obtain rfl := Algorithms.SignatureAlgorithm.of_ed25519 named rfl
  obtain rfl := Algorithms.PublicKey.of_ed25519 carried rfl
  obtain ⟨octets, same, accepts⟩ := reference trivial
  obtain rfl := Algorithms.octetBits_injective same.symm
  change CryptoSpec.ed25519Verify verifier.ed25519Cofactored (Algorithms.toWire issuerPublicKey)
    (Algorithms.toWire leaf.tbs.der.encode) (Algorithms.toWire serverLeafSignature) = true at accepts
  have refused : ∀ c, CryptoSpec.ed25519Verify c (Algorithms.toWire issuerPublicKey)
      (Algorithms.toWire leaf.tbs.der.encode) (Algorithms.toWire serverLeafSignature) = false := by
    intro c
    cases c <;> decide +kernel
  rw [refused] at accepts
  cases accepts

end X509Spec.Path.Examples
