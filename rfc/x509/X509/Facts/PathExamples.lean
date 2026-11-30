import X509.Facts.Content
import X509.Facts.TlsCertificate

section

namespace X509Spec.Path.Examples
/- No RFC rule: a test value for the path validation examples -/
def rootName : DName :=
  [[⟨oidDomainComponent, Str.der ⟨.ia5, [114]⟩⟩]]

/- No RFC rule: a test value for the path validation examples -/
def leafName : DName :=
  [[⟨oidDomainComponent, Str.der ⟨.ia5, [108]⟩⟩]]

/- No RFC rule: a test value for the path validation examples -/
def day (date : Nat) : DateTime := ⟨2026, 1, date, 0, 0, 0, []⟩

/- No RFC rule: a test value for the path validation examples -/
def algorithm : AlgorithmIdentifier := ⟨⟨[1, 3, 101, 112]⟩, none⟩
/- No RFC rule: a test value for the path validation examples -/
/- No RFC rule: a test value for the path validation examples -/
/-- The issuer's Ed25519 public key: the public key of RFC 8032 7.1 TEST 1. -/
def issuerPublicKey : Bytes := [215, 90, 152, 1, 130, 177, 10, 183, 213, 75, 254, 211, 201, 100, 7, 58,
  14, 225, 114, 243, 218, 166, 35, 37, 175, 2, 26, 104, 247, 7, 81, 26]
/- No RFC rule: a test value for the path validation examples -/
def issuerKey : SubjectPublicKeyInfo := ⟨algorithm, Algorithms.octetBits issuerPublicKey⟩
/- No RFC rule: a test value for the path validation examples -/
def leafKey : SubjectPublicKeyInfo := ⟨algorithm, [true]⟩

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
def candidate : Candidate := ⟨[], leaf⟩

/- No RFC rule: a test value for the path validation examples -/
def matching : NameMatching where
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

theorem timeValid (d : Nat) (lo : 1 ≤ d) (hi : d ≤ 31) : (day d).Valid :=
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

theorem leafBasic :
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

end X509Spec.Path.Examples

end
