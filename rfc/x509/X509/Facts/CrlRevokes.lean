import X509.Facts.CrlUse

section

/-!
# A version 2 CRL that revokes a certificate

`revokingCrl` is a version 2 CRL from `dc=r`, the issuer of the path
examples' leaf certificate, signed with the issuer's key (the RFC 8032 7.1
TEST 1 key, `Path.Examples.issuerPublicKey`). It has a next update, the
authority key identifier and CRL number extensions that section 5 requires,
a critical issuing distribution point asserting onlyContainsUserCerts, and
one entry: the leaf's serial number.

* `revokingCrl_conforming`: a conforming CRL issuer may issue it, under
  `revokingContext` (the issuer has issued the leaf, the leaf is revoked);
  so `crlEncodeNothing_fails`: an encoder that never produces output does
  not meet `CrlEncoderSpec`.

* `revokingCrl_checkable`: it decodes under full recognition and breaks no
  rule of section 5 that a CRL alone shows (`CrlCheckable`).
* `revokingCrl_signature`: its signature verifies with the issuer's key
  under the reference Ed25519 verifier.
* `crlStatus_revokes`: section 6.3 processing with that CRL in the cache
  finds the leaf revoked (reason unspecified).
* `crlProcessingSpec_revokes`, `crlAlwaysUnrevoked_fails`,
  `crlAlwaysUndetermined_fails`: so every implementation that meets
  `CrlProcessingSpec` reports the leaf revoked, and one that never finds a
  certificate revoked, or never determines a status, does not meet it.
-/

namespace X509Spec
namespace Properties

open Crl Path.Examples

/-! ## The CRL -/

/-- The authority key identifier: key identifier 07. -/
def revokingAkiValue : CrlExtValue := .authorityKeyIdentifier (some [7]) none none

/-- CRL number 1. -/
def revokingNumberValue : CrlExtValue := .crlNumber 1

def revokingAki : Extension := ⟨oidAuthorityKeyIdentifier, false, revokingAkiValue.der.encode⟩

def revokingNumber : Extension := ⟨oidCrlNumber, false, revokingNumberValue.der.encode⟩

/-- The issuing distribution point: the CRL covers end entity certificates
only (onlyContainsUserCerts, RFC 5280 5.2.5), every reason. -/
def revokingIdpValue : CrlExtValue := .issuingDistributionPoint ⟨none, true, false, none, false, false⟩

/-- RFC 5280 5.2.5: "The issuing distribution point is a critical CRL
extension". -/
def revokingIdp : Extension := ⟨oidIssuingDistributionPoint, true, revokingIdpValue.der.encode⟩

/-- The entry for serial number 1, revoked on day 1, with no entry
extensions. -/
def revokingEntry : RevokedCertificate := ⟨1, .utc (day 1), none⟩

def revokingTbs : TBSCertList :=
  ⟨some 1, ⟨⟨[1, 3, 101, 112]⟩, none⟩, selfName, .utc (day 1), some (.utc (day 2)), some [revokingEntry],
    some [revokingAki, revokingNumber, revokingIdp]⟩

/-- The Ed25519 signature of the RFC 8032 7.1 TEST 1 private key on the DER
tbsCertList of `revokingTbs` (`revokingCrl_signature` checks it). -/
def revokingSignature : Bytes := [80, 40, 227, 176, 182, 190, 164, 124, 16, 165, 122, 122, 226, 250, 188,
  30, 138, 213, 246, 192, 221, 184, 165, 24, 32, 6, 123, 90, 111, 53, 188, 194, 229, 119, 141, 135, 138,
  153, 93, 124, 34, 207, 52, 239, 108, 214, 4, 217, 34, 57, 109, 128, 202, 25, 70, 22, 20, 187, 79, 69,
  242, 27, 12, 11]

def revokingCrl : ParsedCrl :=
  ⟨⟨revokingTbs, ⟨⟨[1, 3, 101, 112]⟩, none⟩, Algorithms.octetBits revokingSignature⟩,
    [.known revokingAkiValue, .known revokingNumberValue, .known revokingIdpValue], [[]]⟩

/-! ## It decodes and breaks no rule -/

theorem intDer_wf (i : Int) (size : (intContent i).length < 128) : (intDer i).IsDer held :=
  intDer_isDer i (lengthEncodable_lt (by omega))

theorem octetsDer_wf (b : Bytes) (size : b.length < 128) : (octetsDer b).IsDer held :=
  octetsDer_isDer b (lengthEncodable_lt (by omega))

theorem oidDer_wf (o : Oid) (valid : o.valid) (size : o.content.length < 128) :
    (oidDer o).IsDer held :=
  oidDer_isDer valid (lengthEncodable_lt (by omega))

theorem revokingAkiValue_wf : revokingAkiValue.der.IsDer held := by
  apply cons_isDer (lengthEncodable_lt (by decide +kernel)) (by decide) ?_
  intro d hd
  simp [optDer] at hd
  subst hd
  exact ctxPrim_isDer (lengthEncodable_lt (by decide))

theorem revokingNumberValue_wf : revokingNumberValue.der.IsDer held :=
  intDer_wf 1 (by decide +kernel)

theorem oidValid_aki : oidAuthorityKeyIdentifier.valid := by
  simp [Asn1Spec.Oid.valid, oidAuthorityKeyIdentifier, idCe]

theorem oidValid_crlNumber : oidCrlNumber.valid := by
  simp [Asn1Spec.Oid.valid, oidCrlNumber, idCe]

theorem oidValid_idp : oidIssuingDistributionPoint.valid := by
  simp [Asn1Spec.Oid.valid, oidIssuingDistributionPoint, idCe]

theorem revokingIdpValue_wf : revokingIdpValue.der.IsDer held := by
  apply cons_isDer (lengthEncodable_lt (by decide +kernel)) (by decide) ?_
  intro d hd
  simp [optDer] at hd
  subst hd
  exact ctxPrim_isDer (lengthEncodable_lt (by decide))

theorem extension_wf (e : Extension) (valid : e.extnID.valid)
    (oidSize : e.extnID.content.length < 128) (valueSize : e.extnValue.length < 128)
    (size : Asn1Spec.LengthEncodable (Node.encodeAll ([oidDer e.extnID] ++
      (if e.critical then [boolDer true] else []) ++ [octetsDer e.extnValue])).length) :
    e.der.IsDer held := by
  unfold Extension.der
  apply cons_isDer size (by decide) ?_
  intro d hd
  simp only [List.mem_append, List.mem_singleton] at hd
  rcases hd with (rfl | hd) | rfl
  · exact oidDer_wf _ valid oidSize
  · split at hd
    · simp only [List.mem_singleton] at hd
      subst hd
      exact boolDer_isDer true
    · cases hd
  · exact octetsDer_wf _ valueSize

theorem revokingAki_wf : revokingAki.der.IsDer held :=
  extension_wf revokingAki oidValid_aki (by decide +kernel) (by decide +kernel) (lengthEncodable_lt (by decide +kernel))

theorem revokingNumber_wf : revokingNumber.der.IsDer held :=
  extension_wf revokingNumber oidValid_crlNumber (by decide +kernel) (by decide +kernel) (lengthEncodable_lt (by decide +kernel))

theorem revokingIdp_wf : revokingIdp.der.IsDer held :=
  extension_wf revokingIdp oidValid_idp (by decide +kernel) (by decide +kernel) (lengthEncodable_lt (by decide +kernel))

theorem revokingCrl_syntax : revokingCrl.crl.Syntax := by
  have h := leafSyntax
  rw [leaf_eq] at h
  obtain ⟨o1, o2, -, hi, -, hb, ha, -, hwf⟩ := h
  refine ⟨o1, o2, hi, hb, (fun n hn => by cases hn; exact ha), ?_, ?_, ?_⟩
  · intro rs hrs r hr
    cases hrs
    simp only [List.mem_singleton] at hr
    subst hr
    exact ⟨hb, fun es hes => by cases hes⟩
  · intro es hes
    cases hes
    refine ⟨by simp, ?_⟩
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact oidValid_aki
    · exact oidValid_crlNumber
    · exact oidValid_idp
  have top := wf_children hwf
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at top
  obtain ⟨htbs, halg, -⟩ := top
  have tbs := wf_children htbs
  simp only [List.mem_cons, List.mem_nil_iff, or_false, List.mem_append, optDer] at tbs
  have hn := tbs (DName.der selfName) (by simp [selfName])
  have hval := tbs (Validity.der ⟨.utc (day 1), .utc (day 2)⟩) (by simp)
  have times := wf_children hval
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at times
  change Node.IsDer held (seqDer [TBSCertList.der _, AlgorithmIdentifier.der _, bitsDer _])
  apply cons_isDer (lengthEncodable_lt (by decide +kernel)) (by decide) ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, halg, bitsDer_isDer _ (lengthEncodable_lt (by decide +kernel))⟩
  change Node.IsDer held (seqDer [intDer 1, AlgorithmIdentifier.der _, DName.der selfName, Time.der _, Time.der _,
    seqDer [seqDer [intDer 1, Time.der _]],
    .cons (Asn1Spec.Tag.ctx 0) [seqDer [revokingAki.der, revokingNumber.der, revokingIdp.der]]])
  apply cons_isDer (lengthEncodable_lt (by decide +kernel)) (by decide) ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨intDer_wf 1 (by decide +kernel), halg, hn, times.1, times.2, ?_, ?_⟩
  · apply cons_isDer (lengthEncodable_lt (by decide +kernel)) (by decide) ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq]
    apply cons_isDer (lengthEncodable_lt (by decide +kernel)) (by decide) ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨intDer_wf 1 (by decide +kernel), times.1⟩
  · apply cons_isDer (lengthEncodable_lt (by decide +kernel)) (by decide) ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq]
    apply cons_isDer (lengthEncodable_lt (by decide +kernel)) (by decide) ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨revokingAki_wf, revokingNumber_wf, revokingIdp_wf⟩

theorem revokingCrl_valid : revokingCrl.Valid CrlRecognition.full := by
  refine ⟨revokingCrl_syntax, ?_, ?_⟩
  · simp only [ParsedCrl.extensions, ParsedCrl.tbs, revokingCrl, revokingTbs, Option.getD_some,
      CrlContentsMatch, CrlRecognition.full, knownCrlExtensionOids, revokingAki, revokingNumber, revokingIdp]
    refine ⟨?_, ?_, ?_, trivial⟩
    · rw [ite_eq_left (by simp)]
      exact ⟨revokingAkiValue, rfl, show CrlExtDecodes _ _ _ from ⟨rfl, by simp [revokingAkiValue, CrlExtValue.Syntax, ExtValue.Syntax], revokingAkiValue_wf, rfl⟩⟩
    · rw [ite_eq_left (by simp)]
      exact ⟨revokingNumberValue, rfl, show CrlExtDecodes _ _ _ from ⟨rfl, show (0 : Int) ≤ 1 by decide, revokingNumberValue_wf, rfl⟩⟩
    · rw [ite_eq_left (by simp)]
      exact ⟨revokingIdpValue, rfl, show CrlExtDecodes _ _ _ from ⟨rfl,
        by simp [revokingIdpValue, CrlExtValue.Syntax, IssuingDistributionPoint.Syntax], revokingIdpValue_wf, rfl⟩⟩
  · simp [ParsedCrl.entries, ParsedCrl.tbs, revokingCrl, revokingTbs, EntriesMatch, EntryContentsMatch,
      RevokedCertificate.extensions, revokingEntry]

theorem revokingCrl_no_violation : ∀ r, ¬ revokingCrl.Violates r := by
  intro r
  cases r <;>
    simp [ParsedCrl.Violates, ParsedCrl.pairs, ParsedCrl.extensions, ParsedCrl.tbs, revokingCrl,
      revokingTbs, revokingEntry, revokingAki, revokingNumber, revokingIdp, revokingAkiValue,
      revokingNumberValue, revokingIdpValue, oidIssuingDistributionPoint,
      ParsedCrl.Has, ParsedCrl.HasV, ParsedCrl.HasOid, ParsedCrl.CriticalOid, ParsedCrl.entryPairs,
      ParsedCrl.entries, ParsedCrl.IsDelta, ParsedCrl.times, selfName, AttributeValueOk,
      directoryStringBound, oidDomainComponent, oidAtCountryName, oidAtSerialNumber, oidAtDnQualifier,
      oidEmailAddress, oidAtCommonName, oidAtName, oidAtSurname, oidAtGivenName, oidAtInitials,
      oidAtGenerationQualifier, oidAtLocalityName, oidAtStateOrProvinceName, oidAtOrganizationName,
      oidAtOrganizationalUnitName, oidAtTitle, oidAtPseudonym, idAt, Time.dateTime, day,
      oidAuthorityKeyIdentifier, oidCrlNumber, oidDeltaCrlIndicator, oidFreshestCrl,
      oidAuthorityInfoAccess, idCe, entryValues, RevokedCertificate.extensions]
  all_goals first | exact ⟨_, rfl⟩ | decide +kernel

theorem revokingCrl_no_issuerOnly : ∀ r, ¬ revokingCrl.ViolatesIssuerOnly r := by
  intro r
  cases r <;>
    simp [ParsedCrl.ViolatesIssuerOnly, ParsedCrl.tbs, revokingCrl, revokingTbs, ParsedCrl.times,
      ParsedCrl.entries, revokingEntry]

/-- RFC 5280 5: the CRL is one a conforming application must process as
section 6.3 says. -/
theorem revokingCrl_checkable : CrlCheckable revokingCrl :=
  ⟨revokingCrl_valid, revokingCrl_no_violation, revokingCrl_no_issuerOnly⟩

/-! ## Its signature verifies -/

/-- The issuer's key: the Ed25519 public key of RFC 8032 7.1 TEST 1. -/
def revokingIssuerKey : SubjectPublicKeyInfo :=
  ⟨⟨⟨[1, 3, 101, 112]⟩, none⟩, Algorithms.octetBits issuerPublicKey⟩

/-- RFC 5280 6.3.3 (g): the CRL's signature verifies with the issuer's key
over its DER tbsCertList, under the reference Ed25519 verifier (RFC 8032
5.1.7). -/
theorem revokingCrl_signature :
    CrlSignatureValid (Algorithms.SignatureVerifies ⟨false, false, false⟩) revokingIssuerKey revokingCrl := by
  refine ⟨rfl, ?_⟩
  intro _
  refine ⟨.ed25519, .ed25519 issuerPublicKey, .ed25519, .ed25519 issuerPublicKey, trivial,
    fun _ => ⟨revokingSignature, rfl, ?_⟩⟩
  show CryptoSpec.ed25519Verify false (Algorithms.toWire issuerPublicKey)
    (Algorithms.toWire revokingTbs.der.encode) (Algorithms.toWire revokingSignature) = true
  decide +kernel

/-! ## Section 6.3 finds the leaf revoked -/

/-- A delta CRL choice: the first candidate. -/
def firstDelta : DeltaChoice where
  pick ds := ds.head?
  available ds h := by cases ds with
    | nil => exact absurd rfl h
    | cons d ds => simp
  member ds d h := by cases ds with
    | nil => cases h
    | cons d' ds => simp at h; subst h; simp

/-- The relying party on day 1: full recognition, the reference Ed25519
verifier, the CRL in its cache, and, as step (f)'s result, a validated path
to `dc=r` with the issuer's key (the trust anchor of the path examples). -/
def revokingEnv : CrlEnvironment where
  recognition := CrlRecognition.full
  matching := selfMatching
  signature := Algorithms.SignatureVerifies ⟨false, false, false⟩
  time := day 1
  cache := [revokingCrl]
  deltaChoice := firstDelta
  issuerKey n k := n = selfName ∧ k = revokingIssuerKey

/-- The leaf of the path examples (serial number 1, issued by `dc=r`), with
delta CRLs not used. -/
def revokingInputs : CrlInputs := ⟨leaf, false⟩

theorem leaf_issuer : leaf.tbs.issuer = selfName := rfl

theorem revokingCrl_usable : revokingCrl.Usable CrlRecognition.full := by
  intro u
  cases u
  case unprocessableCriticalName site =>
    exact fun ⟨g, _, hn⟩ => hn (by cases g <;> rfl)
  all_goals
    simp [ParsedCrl.Unusable, ParsedCrl.pairs, ParsedCrl.extensions, ParsedCrl.tbs, revokingCrl,
      revokingTbs, revokingAki, revokingNumber, ParsedCrl.Has, ParsedCrl.HasV,
      ParsedCrl.HasOid, ParsedCrl.entryPairs, ParsedCrl.entries, revokingEntry,
      RevokedCertificate.extensions, CrlRecognition.full, oidAuthorityKeyIdentifier, oidCrlNumber,
      oidIssuingDistributionPoint, idCe, revokingIdp, knownCrlExtensionOids]

theorem revokingCrl_not_delta : ¬ revokingCrl.IsDelta := by
  simp [ParsedCrl.IsDelta, ParsedCrl.HasOid, ParsedCrl.extensions, ParsedCrl.tbs, revokingCrl, revokingTbs,
    revokingAki, revokingNumber, revokingIdp, oidAuthorityKeyIdentifier, oidCrlNumber, oidDeltaCrlIndicator,
    oidIssuingDistributionPoint, idCe]

theorem revokingCrl_idp : revokingCrl.idp? = some ⟨none, true, false, none, false, false⟩ := by
  simp [ParsedCrl.idp?, ParsedCrl.values,
    revokingCrl, revokingTbs, revokingAkiValue, revokingNumberValue, revokingIdpValue]

theorem leaf_not_ca : ¬ leaf.isCA := by
  rintro ⟨pl, crit, h⟩
  simp [Parsed.Has, Parsed.pairs, Parsed.extensions, Parsed.tbs, leaf] at h

theorem leaf_points : certDistributionPoints leaf = [] := by
  simp [certDistributionPoints, Path.extensionValues, leaf]

theorem revokingCrl_lookup : revokingCrl.lookup selfMatching leaf = some .unspecified := by
  have hm : IdentifiesIssuer selfMatching leaf (.directoryName selfName) :=
    Or.inl ⟨selfName, rfl, selfName_match⟩
  simp only [ParsedCrl.lookup, ParsedCrl.entryRecords, ParsedCrl.entryIssuers, ParsedCrl.entryPairs,
    ParsedCrl.entries, ParsedCrl.tbs, revokingCrl, revokingTbs, Option.getD_some, List.zip_cons_cons,
    List.zip_nil_right, List.map_cons, List.map_nil, entryIssuersFrom, entryCertificateIssuer?,
    entryValues, revokingEntry, RevokedCertificate.extensions, Option.getD_none,
    List.filterMap_nil, List.findSome?_nil, List.findSome?_cons]
  rw [ite_eq_left ⟨rfl, _, List.mem_singleton_self _, hm⟩]
  rfl

/-- RFC 5280 6.3.3: with the CRL in the cache, the procedure reports the
leaf revoked, reason unspecified (an entry with no reason code, step (i)). -/
theorem crlStatus_revokes : crlStatus revokingEnv revokingInputs = .reason .unspecified := by
  have hcont : Continues initialCrlState :=
    ⟨fun h => by simpa [initialCrlState, noReasons] using h 1 rfl, rfl⟩
  have hnotDet : ¬ Determined initialCrlState := by
    rintro (h | h)
    · simpa [initialCrlState, noReasons] using h 1 rfl
    · exact h rfl
  have hstepA : stepA revokingEnv revokingInputs revokingCrl = some none := by
    unfold stepA
    rw [ite_eq_right (fun h => by simp [NeedsDelta, revokingInputs] at h)]
    rw [ite_eq_right ?_]
    rintro ⟨n, hn, hle⟩
    simp only [ParsedCrl.tbs, revokingCrl, revokingTbs, Option.some.injEq] at hn
    subst hn
    exact hle (by simp [DateTime.Le, DateTime.key, lexLe, day, revokingEnv, Time.dateTime])
  have hcheck : IssuerScopeOk revokingEnv.matching revokingInputs.certificate
      (assumedPoint revokingInputs.certificate) revokingCrl ∧
      IdpScopeOk revokingEnv.matching revokingInputs.certificate
        (assumedPoint revokingInputs.certificate) revokingCrl ∧
      (∀ d, (none : Option ParsedCrl) = some d → DeltaScopeOk revokingEnv.matching revokingCrl d) ∧
      (∃ i, interimMask (assumedPoint revokingInputs.certificate) revokingCrl i = true ∧
        initialCrlState.reasonsMask i = false) ∧
      SignaturesOk revokingEnv revokingCrl none := by
    refine ⟨?_, ?_, ?_, ⟨1, ?_, rfl⟩, ?_⟩
    · exact selfName_match
    · unfold IdpScopeOk
      intro i hi
      rw [revokingCrl_idp] at hi
      cases hi
      refine ⟨?_, fun _ => leaf_not_ca, ?_, rfl⟩
      · intro n h
        cases h
      · intro h
        cases h
    · intro _ h
      cases h
    · simp [interimMask, revokingCrl_idp, assumedPoint, allReasons, legalReason]
    · exact ⟨revokingIssuerKey, ⟨rfl, rfl⟩, revokingCrl_signature, fun _ h => by cases h⟩
  have hproc : processCrl revokingEnv revokingInputs (assumedPoint revokingInputs.certificate)
      initialCrlState revokingCrl = ⟨ReasonSet.union noReasons
        (interimMask (assumedPoint revokingInputs.certificate) revokingCrl), .reason .unspecified⟩ := by
    unfold processCrl
    rw [ite_eq_right (not_not_intro ⟨revokingCrl_usable, revokingCrl_not_delta⟩), hstepA]
    simp only
    rw [ite_eq_left hcheck]
    simp [initialCrlState, revokingEnv, revokingInputs, revokingCrl_lookup]
  have hpts : processPoints revokingEnv revokingInputs initialCrlState
      (certDistributionPoints revokingInputs.certificate) = initialCrlState := by
    rw [show revokingInputs.certificate = leaf from rfl, leaf_points]
    rfl
  have hcache : processCache revokingEnv revokingInputs (assumedPoint revokingInputs.certificate)
      initialCrlState revokingEnv.cache = ⟨ReasonSet.union noReasons
        (interimMask (assumedPoint revokingInputs.certificate) revokingCrl), .reason .unspecified⟩ := by
    show processCache _ _ _ initialCrlState [revokingCrl] = _
    simp only [processCache]
    rw [ite_eq_left hcont, hproc]
  unfold crlStatus
  dsimp only
  rw [hpts, ite_eq_right hnotDet, hcache, ite_eq_left (show Determined _ from Or.inr (by simp))]


/-- RFC 5280 6.3: every implementation functionally equivalent to the
procedure reports the leaf revoked. -/
theorem crlProcessingSpec_revokes {impl : CrlEnvironment → CrlInputs → CertStatus}
    (h : CrlProcessingSpec impl) : impl revokingEnv revokingInputs = .reason .unspecified := by
  rw [h revokingEnv revokingInputs (fun c hc => by
    simp only [revokingEnv, List.mem_singleton] at hc
    subst hc
    exact revokingCrl_checkable)]
  exact crlStatus_revokes

/-- An implementation that never finds a certificate revoked does not meet
`CrlProcessingSpec`. -/
theorem crlAlwaysUnrevoked_fails : ¬ CrlProcessingSpec (fun _ _ => .unrevoked) := by
  intro h
  cases crlProcessingSpec_revokes h

/-- An implementation that never determines a status does not meet
`CrlProcessingSpec`. -/
theorem crlAlwaysUndetermined_fails : ¬ CrlProcessingSpec (fun _ _ => .undetermined) := by
  intro h
  cases crlProcessingSpec_revokes h

/-! ## A conforming CRL issuer issues it -/

/-- The issuer's record of the leaf: issued by entity 0 (`dc=r`) on day 1. -/
def leafIssued : IssuedCertificate where
  parsed := leaf
  decoded := ⟨leafSyntax, trivial⟩
  issuer := 0
  subject := 1
  signingKey := revokingIssuerKey
  issuedAt := day 1
  issuedAtValid := Properties.dateTime_valid_of (by simp [day])
    (by simp [day, Asn1Spec.ValidDate, Asn1Spec.daysInMonth]) (by simp [day]) (by simp [day])
    (by simp [day]) rfl

/-- The CRL as entity 0 issued it, signed with its key. -/
def revokingIssued : IssuedCrlRecord := ⟨revokingCrl, revokingCrl_syntax, 0, revokingIssuerKey⟩

/-- The issuer's facts: it has issued the leaf and this CRL and nothing
else; the CRL's scope is every certificate it issued (all end entity
certificates, so the CRL asserts onlyContainsUserCerts); the leaf is
revoked, reason unspecified; the CRL's one entry is the leaf; the issuer
has no other identities, no access locations, no delta CRLs. -/
def revokingContext : CrlIssuanceContext where
  current := revokingIssued
  crls c := c = revokingIssued
  certificates c := c = leafIssued
  matching := selfMatching
  namingDomain _ := 0
  scope _ _ := True
  revocation _ _ := some .unspecified
  entryFor _ i := if i = 0 then some leafIssued else none
  reasonAvailable _ := False
  invalidityDate _ := none
  issuerIdentities _ := False
  accessVia _ := .other
  retrieves _ := none
  ldapCertLocation _ _ _ := False
  deltaAt _ _ := False
  generatedAsDelta _ := False

theorem revokingCrl_entryPairs : revokingCrl.entryPairs = [(revokingEntry, [])] := by
  simp [ParsedCrl.entryPairs, ParsedCrl.entries, ParsedCrl.tbs, revokingCrl, revokingTbs,
    RevokedCertificate.extensions, revokingEntry]

theorem revokingContext_lists : revokingContext.ListsRevoked revokingIssued leafIssued :=
  ⟨none, ⟨0, revokingEntry, [], by simp [revokingIssued, revokingCrl_entryPairs], rfl, rfl⟩, by simp⟩

theorem earlier_irrefl (t : DateTime) : ¬ Earlier t t := by
  intro h
  apply h
  show lexLe _ _
  generalize t.key (max t.frac.length t.frac.length) = k
  induction k with
  | nil => trivial
  | cons a k ih => exact Or.inr ⟨rfl, ih⟩

theorem revokingIssued_idp : revokingIssued.parsed.idp? = some ⟨none, true, false, none, false, false⟩ :=
  revokingCrl_idp

theorem revokingIssued_not_delta : ¬ revokingIssued.parsed.IsDelta := revokingCrl_not_delta

theorem revokingCrl_no_aia : ∀ ads, ¬ revokingCrl.HasV (.authorityInfoAccess ads) := by
  rintro ads ⟨crit, e, he, -⟩
  simp [ParsedCrl.pairs, ParsedCrl.extensions, ParsedCrl.tbs, revokingCrl, revokingTbs,
    revokingAkiValue, revokingNumberValue, revokingIdpValue] at he

theorem revokingCrl_no_freshest : ∀ ds, ¬ revokingCrl.HasV (.freshestCRL ds) := by
  rintro ds ⟨crit, e, he, -⟩
  simp [ParsedCrl.pairs, ParsedCrl.extensions, ParsedCrl.tbs, revokingCrl, revokingTbs,
    revokingAkiValue, revokingNumberValue, revokingIdpValue] at he

/-- RFC 5280 5: no MUST of section 5 that needs the issuer's facts is
broken. -/
theorem revokingContext_no_violation : ∀ r, ¬ revokingContext.Violates r := by
  intro r
  cases r
  case contextFactsInconsistent =>
    rintro (h | ⟨i, r, cert, h1, h2, h3⟩)
    · exact h rfl
    · simp only [revokingContext, revokingIssued, ParsedCrl.entries, ParsedCrl.tbs, revokingCrl,
        revokingTbs, Option.getD_some] at h1 h2
      match i, h1, h2 with
      | 0, h1, h2 =>
        simp at h1 h2
        subst h1 h2
        exact h3 rfl
  case issuerDirectoryStringEncoding =>
    rintro ⟨a, s, hb, -, -, -, ⟨r, hr, ha⟩, -⟩
    simp only [revokingContext, revokingIssued, ParsedCrl.tbs, revokingCrl, revokingTbs, selfName,
      List.mem_singleton] at hr
    subst hr
    simp only [List.mem_singleton] at ha
    subst ha
    simp [directoryStringBound, oidDomainComponent, oidAtName, oidAtSurname, oidAtGivenName, oidAtInitials,
      oidAtGenerationQualifier, oidAtCommonName, oidAtLocalityName, oidAtStateOrProvinceName,
      oidAtOrganizationName, oidAtOrganizationalUnitName, oidAtTitle, oidAtPseudonym, idAt] at hb
  case issuerIdentityNotInAltName =>
    rintro ⟨g, h, -⟩
    exact h
  case completeCrlMissingEntry =>
    rintro ⟨-, cert, r, hc, -, -, -, -, hl⟩
    subst hc
    exact hl revokingContext_lists
  case crlNumberNotIncreasing =>
    rintro ⟨c, nc, n, hc, -, -, he, -⟩
    subst hc
    exact earlier_irrefl _ he
  case simultaneousNumberDiffers =>
    rintro ⟨c, hc, -, -, hd, -⟩
    subst hc
    exact revokingIssued_not_delta (hd.mpr revokingIssued_not_delta)
  case crlNumberReused =>
    rintro ⟨c, n, hc, -, -, he, -⟩
    subst hc
    exact he rfl
  case unspecifiedReasonInPartition =>
    rintro ⟨i, flags, cert, hi, hf, -⟩
    simp only [revokingContext, revokingIssued_idp, Option.some.injEq] at hi
    subst hi
    cases hf
  case idpNameNotInCertificate =>
    rintro ⟨i, n, cert, hi, hn, -⟩
    simp only [revokingContext, revokingIssued_idp, Option.some.injEq] at hi
    subst hi
    cases hn
  case idpWithoutNameMissingEntry =>
    rintro ⟨i, cert, r, -, -, hc, -, -, -, -, hl⟩
    subst hc
    exact hl revokingContext_lists
  case indirectFlagWrong =>
    simp only [CrlIssuanceContext.Violates]
    rintro (⟨⟨cert, hc, -, hne⟩, -⟩ | ⟨-, ⟨i, hi, hind⟩⟩)
    · subst hc
      exact hne rfl
    · simp only [revokingContext, revokingIssued_idp, Option.some.injEq] at hi
      subst hi
      cases hind
  case onlyUserCertsFlagMissing =>
    rintro ⟨-, -, h⟩
    exact h ⟨_, revokingIssued_idp, rfl⟩
  case onlyCACertsFlagMissing =>
    rintro ⟨-, h, -⟩
    exact leaf_not_ca (h leafIssued rfl trivial)
  case restrictedScopeOldVersion =>
    rintro ⟨-, cert, hc, -, hv⟩
    subst hc
    simp [leafIssued, leaf, Parsed.tbs] at hv
  case freshestScopeDiffers =>
    rintro ⟨ds, -, -, -, -, h, -⟩
    exact revokingCrl_no_freshest ds h
  case accessLocationForm =>
    rintro ⟨ads, -, h, -⟩
    exact revokingCrl_no_aia ads h
  case accessCertificateResource =>
    rintro ⟨ads, -, h, -⟩
    exact revokingCrl_no_aia ads h
  case ldapCertTarget =>
    rintro ⟨ads, -, -, -, -, h, -⟩
    exact revokingCrl_no_aia ads h
  case certificateIssuerDnMissing =>
    rintro ⟨i, e, ps, gs, cert, hp, hg, -⟩
    simp only [revokingContext, revokingIssued, revokingCrl_entryPairs] at hp
    match i, hp with
    | 0, hp =>
      simp at hp
      obtain ⟨-, rfl⟩ := hp
      simp [entryValues] at hg
  case entryIssuerMismatch =>
    rintro ⟨i, gs, cert, hg, hc, hn⟩
    have hissuers : revokingIssued.parsed.entryIssuers = [[.directoryName selfName]] := by
      show revokingCrl.entryIssuers = _
      rw [ParsedCrl.entryIssuers, revokingCrl_entryPairs]
      simp [entryIssuersFrom, entryCertificateIssuer?, entryValues, ParsedCrl.tbs, revokingCrl, revokingTbs]
    simp only [revokingContext, hissuers] at hg hc
    match i, hg, hc with
    | 0, hg, hc =>
      simp at hg hc
      subst hg hc
      exact hn ⟨selfName, List.mem_singleton_self _, selfName_match⟩
  all_goals
    simp only [CrlIssuanceContext.Violates]
    first
      | exact fun h => revokingIssued_not_delta h.1
      | exact fun h => h.1

/-- RFC 5280 5: the CRL is one a conforming CRL issuer may issue, under the
issuer's facts. -/
theorem revokingCrl_conforming : CrlConforming revokingContext :=
  ⟨revokingCrl_valid, revokingCrl_no_violation, revokingCrl_no_issuerOnly, revokingContext_no_violation⟩

/-- A CRL encoder that never produces output does not meet
`CrlEncoderSpec`. -/
theorem crlEncodeNothing_fails : ¬ CrlEncoderSpec (fun _ => none) := by
  intro h
  have := ((h revokingContext).1).mpr revokingCrl_conforming
  cases this

end Properties
end X509Spec

end
