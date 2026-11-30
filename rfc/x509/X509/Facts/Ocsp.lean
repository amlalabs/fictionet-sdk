import X509.Facts.CrlRevokes
import X509.Spec.OcspValidation

section

/-!
# The OCSP client contract is satisfiable; rejecting every response meets it

* `refAccept_meets_spec`: the client that accepts a response exactly when
  `Accepts` holds for some answer in it meets `OcspClientSpec`.
* `exampleOcsp_accepted`: a basic response from `dc=r`, signed with the
  issuer's key (the RFC 8032 7.1 TEST 1 key, checked by the reference
  Ed25519 verifier), answering "good" for the path examples' leaf under a
  CertID computed with SHA-1 (`CryptoSpec.sha1Digest`), is accepted on day
  1; so `refAccept_accepts_example`: the reference client returns a status
  for it.
* `ocspRejectAll_meets_spec`: a client that rejects every response also
  meets `OcspClientSpec`. RFC 6960 §3.2 states only what a client confirms
  before it accepts, and RFC 6960 §4.2.2.2 says "Additional acceptance or
  rejection criteria may apply to either the response itself or to the
  certificate used to validate the signature on the response". So no
  RFC 6960 MUST makes a client accept a response.
-/

namespace X509Spec
namespace Properties

open Ocsp Path.Examples

/-! ## A client that meets the contract -/

open Classical in
/-- Accept a response with the status of an answer that `Accepts` confirms. -/
noncomputable def refAccept (ctx : OcspClientContext) (response : Bytes) : Option Ocsp.CertStatus :=
  if h : ∃ s, Accepts ctx response s then some (Classical.choose h).certStatus else none

/-- RFC 6960 3.2: the OCSP client contract is satisfiable. -/
theorem refAccept_meets_spec : OcspClientSpec refAccept := by
  intro ctx response status h
  unfold refAccept at h
  split at h
  · rename_i hs
    cases h
    exact ⟨_, Classical.choose_spec hs, rfl⟩
  · cases h

/-- A client that rejects every response meets `OcspClientSpec`. -/
theorem ocspRejectAll_meets_spec : OcspClientSpec (fun _ _ => none) := by
  intro _ _ _ h
  cases h

/-! ## A response the reference client accepts -/

/-- SHA-1 (RFC 6234 6.1) of the crypto specification, on this spec's octets. -/
def sha1Octets (m : Bytes) : Bytes :=
  (CryptoSpec.sha1Digest (Algorithms.toWire m)).map fun b => UInt8.ofNat b.val

/-- id-sha1, 1.3.14.3.2.26, parameters absent. -/
def sha1Algorithm : AlgorithmIdentifier := ⟨⟨[1, 3, 14, 3, 2, 26]⟩, none⟩

/-- The relying party on day 1 asks the CA `dc=r` (by its key) about the
leaf, with a SHA-1 CertID; it trusts no other responder, and a thisUpdate
not later than now is recent enough. -/
def exampleOcspCtx : OcspClientContext where
  certificate := leaf
  issuerKey := revokingIssuerKey
  hashAlgorithm := sha1Algorithm
  hash := sha1Octets
  signature := Algorithms.SignatureVerifies ⟨false, false, false⟩
  localAuthority _ := False
  intendedSigner k := k = revokingIssuerKey
  recentEnough t := DateTime.Le t (day 1)
  time := day 1

/-- The leaf's CertID: SHA-1 of the DER issuer name, SHA-1 of the issuer's
key bits, serial number 1. -/
def exampleCertId : CertId :=
  ⟨sha1Algorithm,
    [225, 239, 131, 104, 11, 35, 101, 65, 249, 232, 195, 134, 202, 171, 210, 166, 255, 41, 37, 13],
    [91, 39, 170, 85, 137, 23, 151, 112, 228, 117, 117, 177, 98, 161, 222, 217, 123, 139, 252, 109], 1⟩

/-- RFC 6960 4.1.1: the CertID is the one the client computes. -/
theorem exampleCertId_request : exampleOcspCtx.request = exampleCertId := by
  have h1 : exampleOcspCtx.hash exampleOcspCtx.certificate.tbs.issuer.der.encode =
      [225, 239, 131, 104, 11, 35, 101, 65, 249, 232, 195, 134, 202, 171, 210, 166, 255, 41, 37, 13] := by
    decide +kernel
  have h2 : exampleOcspCtx.hash ((bitContent exampleOcspCtx.issuerKey.subjectPublicKey).drop 1) =
      [91, 39, 170, 85, 137, 23, 151, 112, 228, 117, 117, 177, 98, 161, 222, 217, 123, 139, 252, 109] := by
    decide +kernel
  unfold OcspClientContext.request certIdOf
  rw [h1, h2]
  rfl

/-- "good" for the leaf, valid from day 1 to day 2. -/
def exampleSingle : SingleResponse := ⟨exampleCertId, .good, day 1, some (day 2), none⟩

def exampleData : ResponseData := ⟨.byName selfName, day 1, [exampleSingle], none⟩

/-- The Ed25519 signature of the RFC 8032 7.1 TEST 1 private key on the DER
ResponseData. -/
def exampleOcspSignature : Bytes := [98, 17, 226, 93, 163, 7, 79, 244, 14, 87, 224, 136, 20, 44, 60, 48,
  48, 44, 228, 138, 25, 247, 209, 233, 93, 101, 220, 4, 240, 7, 130, 30, 238, 59, 157, 80, 36, 178, 46,
  101, 44, 198, 36, 245, 20, 218, 238, 227, 67, 246, 248, 69, 70, 137, 4, 40, 170, 30, 56, 146, 147, 116,
  202, 9]

def exampleBasic : BasicOcspResponse :=
  ⟨exampleData, ⟨⟨[1, 3, 101, 112]⟩, none⟩, Algorithms.octetBits exampleOcspSignature, none⟩

def exampleResponseBytes : ResponseBytes := ⟨idPkixOcspBasic, exampleBasic.der.encode⟩

/-- A successful response carrying the basic response. -/
def exampleOcsp : OcspResponse := ⟨0, some exampleResponseBytes⟩

theorem genOk_day {d : Nat} (lo : 1 ≤ d) (hi : d ≤ 31) : DateTime.Valid (day d) :=
  dateTime_valid_of (by simp [day]) (by simp [day, Asn1Spec.ValidDate, Asn1Spec.daysInMonth]; omega)
    (by simp [day]) (by simp [day]) (by simp [day]) rfl

theorem genDer_wf {d : Nat} (lo : 1 ≤ d) (hi : d ≤ 31) : (generalizedTimeDer (day d)).IsDer held :=
  genDer_isDer (genOk_day lo hi)
    (lengthEncodable_lt (by simp [genContent, Asn1Spec.digits2, Asn1Spec.digits4, day]))

theorem oidValid_basic : idPkixOcspBasic.valid := by simp [Asn1Spec.Oid.valid, idPkixOcspBasic]

theorem selfName_syntax_wf : selfName.Syntax ∧ (DName.der selfName).IsDer held := by
  have h := leafSyntax
  rw [leaf_eq] at h
  obtain ⟨-, -, -, hi, -, -, -, -, hwf⟩ := h
  refine ⟨hi, ?_⟩
  have top := wf_children hwf
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at top
  have tbs := wf_children top.1
  simp only [List.mem_cons, List.mem_nil_iff, or_false, List.mem_append, optDer] at tbs
  exact tbs (DName.der selfName) (by simp [selfName])

theorem exampleBasic_syntax : exampleBasic.Syntax := by
  refine ⟨⟨selfName_syntax_wf.1, genOk_day (by decide) (by decide), ?_, fun _ h => by cases h⟩,
    by simp [Asn1Spec.Oid.valid, exampleBasic], fun _ h => by cases h⟩
  intro s hs
  simp only [exampleBasic, exampleData, List.mem_singleton] at hs
  subst hs
  exact ⟨by simp [Asn1Spec.Oid.valid, exampleSingle, exampleCertId, sha1Algorithm], trivial, genOk_day (by decide) (by decide),
    fun d hd => by cases hd; exact genOk_day (by decide) (by decide), fun _ h => by cases h⟩

theorem exampleBasic_wf : exampleBasic.der.IsDer held := by
  have algWF : (AlgorithmIdentifier.der ⟨⟨[1, 3, 101, 112]⟩, none⟩).IsDer held := by
    have oid := oidDer_wf ⟨[1, 3, 101, 112]⟩ (by simp [Asn1Spec.Oid.valid]) (by decide +kernel)
    change (seqDer [oidDer ⟨[1, 3, 101, 112]⟩]).IsDer held
    apply cons_isDer (lengthEncodable_lt (by decide +kernel)) (by decide) ?_
    simpa using oid
  have shaWF : sha1Algorithm.der.IsDer held := by
    have oid := oidDer_wf ⟨[1, 3, 14, 3, 2, 26]⟩ (by simp [Asn1Spec.Oid.valid]) (by decide +kernel)
    change (seqDer [oidDer ⟨[1, 3, 14, 3, 2, 26]⟩]).IsDer held
    apply cons_isDer (lengthEncodable_lt (by decide +kernel)) (by decide) ?_
    simpa using oid
  change (seqDer [exampleData.der, AlgorithmIdentifier.der _, bitsDer _]).IsDer held
  apply cons_isDer (lengthEncodable_lt (by decide +kernel)) (by decide) ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, algWF, bitsDer_isDer _ (lengthEncodable_lt (by decide +kernel))⟩
  change (seqDer [Node.cons (Asn1Spec.Tag.ctx 1) [DName.der selfName], generalizedTimeDer (day 1),
    seqDer [seqDer [exampleCertId.der, Ocsp.CertStatus.der .good, generalizedTimeDer (day 1),
      Node.cons (Asn1Spec.Tag.ctx 0) [generalizedTimeDer (day 2)]]]]).IsDer held
  apply cons_isDer (lengthEncodable_lt (by decide +kernel)) (by decide) ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨cons_isDer (lengthEncodable_lt (by decide +kernel)) (by decide)
      (by simpa using selfName_syntax_wf.2), genDer_wf (by decide) (by decide), ?_⟩
  apply cons_isDer (lengthEncodable_lt (by decide +kernel)) (by decide) ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq]
  apply cons_isDer (lengthEncodable_lt (by decide +kernel)) (by decide) ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ctxPrim_isDer (lengthEncodable_lt (by decide)), genDer_wf (by decide) (by decide),
    cons_isDer (lengthEncodable_lt (by decide +kernel)) (by decide)
      (by simpa using genDer_wf (d := 2) (by decide) (by decide))⟩
  change (seqDer [sha1Algorithm.der, octetsDer _, octetsDer _, intDer 1]).IsDer held
  apply cons_isDer (lengthEncodable_lt (by decide +kernel)) (by decide) ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨shaWF, octetsDer_wf _ (by decide), octetsDer_wf _ (by decide), intDer_wf 1 (by decide +kernel)⟩

theorem exampleOcsp_syntax : exampleOcsp.Syntax := by
  refine ⟨Or.inl rfl, fun h => absurd rfl h, ?_⟩
  intro b hb
  cases hb
  exact ⟨oidValid_basic, fun _ => ⟨exampleBasic, exampleBasic_syntax, exampleBasic_wf, rfl⟩⟩

theorem exampleOcsp_wf : exampleOcsp.der.IsDer held := by
  change (seqDer [Node.prim (Asn1Spec.Tag.univ 10) (intContent 0), Node.cons (Asn1Spec.Tag.ctx 0) [exampleResponseBytes.der]]).IsDer held
  apply cons_isDer (lengthEncodable_lt (by decide +kernel)) (by decide) ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨Asn1Spec.Node.IsDer.prim (lengthEncodable_lt (by decide +kernel))
    (Asn1Spec.univ_ne_univ0 (by decide)) (Asn1Spec.universalNode_enumerated (intContent_ok 0)), ?_⟩
  apply cons_isDer (lengthEncodable_lt (by decide +kernel)) (by decide) ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq]
  change (seqDer [oidDer idPkixOcspBasic, octetsDer exampleBasic.der.encode]).IsDer held
  apply cons_isDer (lengthEncodable_lt (by decide +kernel)) (by decide) ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨oidDer_wf _ oidValid_basic (by decide +kernel), ?_⟩
  exact octetsDer_isDer _ (by unfold Asn1Spec.LengthEncodable; decide +kernel)

/-- RFC 6960 3.2 (2): the response's signature verifies with the CA's key over
its DER ResponseData. -/
theorem exampleOcsp_signature :
    Algorithms.SignatureVerifies ⟨false, false, false⟩ exampleBasic.signatureAlgorithm revokingIssuerKey
      exampleBasic.tbsResponseData.der.encode exampleBasic.signature := by
  intro _
  refine ⟨.ed25519, .ed25519 issuerPublicKey, .ed25519, .ed25519 issuerPublicKey, trivial,
    fun _ => ⟨exampleOcspSignature, rfl, ?_⟩⟩
  show CryptoSpec.ed25519Verify false (Algorithms.toWire issuerPublicKey)
    (Algorithms.toWire exampleData.der.encode) (Algorithms.toWire exampleOcspSignature) = true
  decide +kernel

theorem day_le_refl (d : Nat) : DateTime.Le (day d) (day d) := by
  show lexLe _ _
  generalize (day d).key _ = k
  induction k with
  | nil => trivial
  | cons a k ih => exact Or.inr ⟨rfl, ih⟩

/-- RFC 6960 3.2: the client confirms every item for the example response,
and its answer for the leaf is "good". -/
theorem exampleOcsp_accepted : Accepts exampleOcspCtx exampleOcsp.der.encode exampleSingle := by
  refine ⟨exampleOcsp, exampleResponseBytes, exampleBasic, exampleOcsp_syntax, exampleOcsp_wf, rfl, rfl, rfl,
    rfl, exampleBasic_syntax, exampleBasic_wf, rfl, ?_, List.mem_singleton_self _, ?_, day_le_refl 1, ?_⟩
  · exact ⟨revokingIssuerKey, Or.inr (Or.inl rfl), rfl, exampleOcsp_signature⟩
  · rw [exampleCertId_request]
    rfl
  · intro n hn
    cases hn
    simp [DateTime.Le, DateTime.key, lexLe, day, exampleOcspCtx]

/-- The reference client returns a status for the example response. -/
theorem refAccept_accepts_example : refAccept exampleOcspCtx exampleOcsp.der.encode ≠ none := by
  unfold refAccept
  have h : ∃ s, Accepts exampleOcspCtx exampleOcsp.der.encode s := ⟨_, exampleOcsp_accepted⟩
  simp [h]

end Properties
end X509Spec

end
