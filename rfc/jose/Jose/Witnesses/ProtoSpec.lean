module

import all Jose.Facts.Base64
import all Jose.Facts.ProtoSpec
import all Jose.Spec.Base64
import all Jose.Spec.ProtoSpec
import all Jose.Spec.Rfc
public import Jose.Witnesses.Fixtures
public import JsonProtoSpec.Grammar
import all JsonProtoSpec.Grammar
public import JsonProtoSpec.Lexical
import all JsonProtoSpec.Lexical
public import JsonProtoSpec.Properties
import all JsonProtoSpec.Properties

section

@[expose] public section

open Aeneas.Std Wire
namespace JoseProtoSpec.Satisfiable
/-- A validated compact JWS has exactly one payload. -/
theorem rfcCompactValidation_payload_unique {pad : JsonProtoSpec.Base64.PadBits}
    {policy : DuplicatePolicy} {supports : Bytes → Prop} {critical : CriticalChoice} {equation : Equation}
    {key wire content other : Bytes}
    (left : RfcCompactValidation pad policy supports critical equation key wire content)
    (right : RfcCompactValidation pad policy supports critical equation key wire other) :
    content = other :=
  compactValidation_payload_unique left right

/-- Encoding then decoding gives back the message: a JWS a producer creates
by RFC 7515 §5.1 is validated by §5.2 with the creator's public key, and its
payload is the one signed. The Ed25519 fact the recipient's check needs is
named (`correct`): the crypto specification does not prove RFC 8032's
sign-then-verify property in general. The recipient must support any
extension the header lists in `crit` (RFC 7515 §4.1.11, `understood`). -/
theorem creation_validates {reserved supports : Bytes → Prop} {critical : CriticalChoice}
    {equation : Equation} {signingKey protectedHeader content wire : Bytes}
    (creation : CompactCreation reserved signingKey protectedHeader content wire)
    (understood : ∀ fields, JoseObject protectedHeader fields →
      CriticalRecipient supports fields ∧ critical.Holds fields)
    (correct : CryptoSpec.ed25519Verify equation.usesCofactor (CryptoSpec.ed25519PublicKey signingKey)
      (signingInput base64url protectedHeader content)
      (CryptoSpec.ed25519Sign signingKey (signingInput base64url protectedHeader content)) = true) :
    RfcCompactValidation .reject .reject supports critical equation
      (CryptoSpec.ed25519PublicKey signingKey) wire content := by
  obtain ⟨fields, object, unique, alg, _⟩ := creation.protectedHeader
  obtain ⟨recipient, holds⟩ := understood fields object
  refine ⟨base64url protectedHeader, base64url content,
    base64url (CryptoSpec.ed25519Sign signingKey (signingInput base64url protectedHeader content)),
    protectedHeader, CryptoSpec.ed25519Sign signingKey (signingInput base64url protectedHeader content),
    fields, fields,
    base64url_no_dot _, base64url_no_dot _, base64url_no_dot _, ?_, decode64_base64url _, object, ?_,
    ⟨unique, ⟨utf8 "EdDSA", alg, rfl⟩, recipient⟩, holds, decode64_base64url _, decode64_base64url _,
    alg, correct⟩
  · rw [creation.serialized]
    simp [compact, signingInput]
  · simp only [resolveMembers]
    unfold NamesUnique at unique
    simp [unique]

/-- RFC 7519 §7.2 with every RFC-defined input fixed accepts the JWT, one
second before it expires, with no leeway. -/
theorem jwt_validation (recipient : Bytes) :
    RfcSignedJwtValidation .reject .reject .reject (fun _ => False) .acceptViolations .uncofactored
      publicKey recipient 1300819379 0 0 jwtWire jwtClaimsSet := by
  have noCrit : lookup (utf8 "crit") members = none := by decide
  have correct : CryptoSpec.ed25519Verify false publicKey (signingInput base64url header jwtClaims)
      (CryptoSpec.ed25519Sign privateKey (signingInput base64url header jwtClaims)) = true := by
    decide +kernel
  refine ⟨jwtClaims, claimsMembers, claimsMembers, ⟨base64url header, base64url jwtClaims,
    base64url (CryptoSpec.ed25519Sign privateKey (signingInput base64url header jwtClaims)),
    header, CryptoSpec.ed25519Sign privateKey (signingInput base64url header jwtClaims), members, members,
    base64url_no_dot _, base64url_no_dot _, base64url_no_dot _, ?_, decode64_base64url _, header_object,
    ?_, ?_, trivial, decode64_base64url _, decode64_base64url _, ?_⟩, claims_object, ?_, ?_, ?_⟩
  · simp [jwtWire, compact, signingInput]
  · simp [resolveMembers, members]
  · refine ⟨by unfold NamesUnique; decide, ⟨utf8 "EdDSA", by decide, rfl⟩, ?_⟩
    unfold CriticalRecipient
    rw [noCrit]
    trivial
  · refine ⟨?_, Or.inl (by decide), by decide, correct⟩
    unfold DirectJwtContent
    rw [show lookup (utf8 "cty") members = none by decide]
    trivial
  · have unique : (claimsMembers.map Prod.fst).Nodup := by decide
    simp [resolveMembers, unique]
  · refine ⟨by unfold NamesUnique; decide, ?_⟩
    simp only [OptionalClaim, jwtClaimsSet]
    rw [show lookup (utf8 "iss") claimsMembers = some (.text (utf8 "joe")) by decide,
      show lookup (utf8 "sub") claimsMembers = none by decide,
      show lookup (utf8 "aud") claimsMembers = none by decide,
      show lookup (utf8 "exp") claimsMembers = some (.number 1300819380) by decide,
      show lookup (utf8 "nbf") claimsMembers = none by decide,
      show lookup (utf8 "iat") claimsMembers = none by decide,
      show lookup (utf8 "jti") claimsMembers = none by decide]
    exact ⟨⟨_, rfl, rfl⟩, trivial, trivial, ⟨_, rfl, rfl⟩, trivial, trivial, trivial⟩
  · refine ⟨?_, by simp [jwtClaimsSet], by simp [jwtClaimsSet], ?_⟩
    · intro iss h
      simp only [jwtClaimsSet, Option.some.injEq] at h
      subst h
      intro colon
      exact absurd colon (by decide)
    · refine ⟨le_refl _, le_refl _, ?_, by simp [jwtClaimsSet]⟩
      intro exp h
      simp only [jwtClaimsSet, Option.some.injEq] at h
      subst h
      norm_num

/-- At the expiration time itself, with no leeway, the JWT is rejected
(RFC 7519 §4.1.4: "the current date/time MUST be before the expiration
date/time"), whatever claims a recipient would read. -/
theorem jwt_expired_refused (recipient : Bytes) (claims : Claims) :
    ¬ RfcSignedJwtValidation .reject .reject .reject (fun _ => False) .acceptViolations .uncofactored
      publicKey recipient 1300819380 0 0 jwtWire claims := by
  rintro ⟨message, rawClaims, members', compact, object, resolved, grammar, valid⟩
  have sameMessage : message = jwtClaims := by
    obtain ⟨h, p, s, _, _, _, _, dh, dp, _, split, _, _, _, _, _, decodedPayload, _, _⟩ := compact
    obtain ⟨_, samePayload, _⟩ := compact_split_unique dh dp (base64url_no_dot header)
      (base64url_no_dot jwtClaims) (split.symm.trans (show jwtWire = base64url header ++ [dot] ++
        base64url jwtClaims ++ [dot] ++
        base64url (CryptoSpec.ed25519Sign privateKey (signingInput base64url header jwtClaims)) by
          simp [jwtWire, compact, signingInput]))
    subst samePayload
    exact decode64_functional decodedPayload (decode64_base64url jwtClaims)
  subst sameMessage
  have sameClaims := joseObject_functional object claims_object
  subst sameClaims
  have unique : (claimsMembers.map Prod.fst).Nodup := by decide
  simp only [resolveMembers, unique, ite_true, Option.some.injEq] at resolved
  subst resolved
  obtain ⟨_, _, _, _, expiration, _⟩ := grammar
  rw [show lookup (utf8 "exp") claimsMembers = some (.number 1300819380) by decide] at expiration
  obtain ⟨exp, readExp, isExp⟩ := expiration
  simp only [NumberValue, Option.some.injEq] at readExp
  subst readExp
  have := valid.2.2.2.2.2.1 _ isExp
  norm_num at this

/-- RFC 7517 §4 and RFC 8037 §2: the A.2 key, with `encode64` the RFC 7515
§2 base64url, is a public Ed25519 key whose `x` is the A.1 public key. -/
theorem rfc8037_jwk : RfcJwkValidation .reject jwkMembers publicKey none := by
  refine ⟨jwkMembers, ?_, by unfold NamesUnique; decide, by decide, by decide, Or.inl (by decide),
    by decide, by decide +kernel, ?_, by decide⟩
  · have unique : (jwkMembers.map Prod.fst).Nodup := by decide
    simp [resolveMembers, unique]
  · unfold UseKeyOpsConsistent
    rw [show lookup (utf8 "use") jwkMembers = none by decide]
    trivial

/- RFC text (verbatim):
RFC 8037 A.3:
     The JWK Thumbprint canonicalization of the two examples above (with a
     linebreak inserted for formatting reasons) is:

     {"crv":"Ed25519","kty":"OKP","x":"11qYAYKxCrfVS_7TyWQHOg7hcvPapiMlrwI
     aaPcHURo"}

     Which has the SHA-256 hash (in hexadecimal) of
     90facafea9b1556698540f70c0117a22ea37bd5cf3ed3c47093c1707282b4b89,
     which results in the base64url encoded JWK Thumbprint representation
     of "kPrK_qmxVWaYVA9wwBF6Iuo3vVzz7TxHCTwXBygrS4k".
-/
/-- RFC 7638 §3 with SHA-256 gives the thumbprint RFC 8037 A.3 prints, and
its base64url form. -/
theorem rfc8037_thumbprint :
    thumbprintInput base64url publicKey =
        utf8 "{\"crv\":\"Ed25519\",\"kty\":\"OKP\",\"x\":\"11qYAYKxCrfVS_7TyWQHOg7hcvPapiMlrwIaaPcHURo\"}" ∧
      thumbprintDigest CryptoSpec.sha256Digest base64url publicKey =
        CryptoSpec.hex "90facafea9b1556698540f70c0117a22ea37bd5cf3ed3c47093c1707282b4b89" ∧
      base64url (thumbprintDigest CryptoSpec.sha256Digest base64url publicKey) =
        utf8 "kPrK_qmxVWaYVA9wwBF6Iuo3vVzz7TxHCTwXBygrS4k" := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## The do-nothing behaviours -/

/-- A producer that sends nothing has not created a JWS. -/
theorem emptyWire_fails (reserved : Bytes → Prop) (key header payload : Bytes) :
    ¬ CompactCreation reserved key header payload [] := by
  intro creation
  have := congrArg List.length creation.serialized
  simp [compact, signingInput] at this

/-- With `validate` open, as `CompactValidation` allows, `True` accepts the
forgery: the open parameter is a hole, closed by `ed25519Validate`. -/
theorem openValidate_accepts_forgery :
    CompactValidation (decode64 .reject) JoseObject .reject (fun alg => alg = utf8 "EdDSA")
      (fun _ => False) .acceptViolations (fun _ _ _ => True) forged payload := by
  refine ⟨encodedHeader, encodedPayload, forgedSegment, header, forgedOctets.map byte,
    members, members, by decide, by decide, by decide, rfl, ?_, header_object, ?_, ?_, trivial, ?_,
    ⟨forgedOctets, forged_decodes _, rfl⟩, trivial⟩
  · exact ⟨header.map UScalar.val, by decide +kernel, by decide +kernel⟩
  · simp [resolveMembers, members]
  · have : lookup (utf8 "crit") members = none := by decide
    refine ⟨by unfold NamesUnique; decide, ⟨utf8 "EdDSA", by decide, rfl⟩, ?_⟩
    unfold CriticalRecipient
    rw [this]
    trivial
  · exact ⟨payload.map UScalar.val, by decide +kernel, by decide +kernel⟩

/-- With the RFC's check fixed, the forgery is refused, for every recipient
choice. -/
theorem forgery_refused (pad : JsonProtoSpec.Base64.PadBits) (policy : DuplicatePolicy)
    (supports : Bytes → Prop) (critical : CriticalChoice) (equation : Equation) (claimed : Bytes) :
    ¬ RfcCompactValidation pad policy supports critical equation publicKey forged claimed := by
  rintro ⟨h, p, s, _, sig, _, _, dh, dp, ds, split, _, _, _, _, _, _, decodedSignature, _, check⟩
  obtain ⟨sameHeader, samePayload, sameSignature⟩ :=
    compact_split_unique (by decide) (by decide) dh dp split
  subst sameHeader samePayload sameSignature
  obtain ⟨octets, decoded, rfl⟩ := decodedSignature
  rw [forged_decodes] at decoded
  cases decoded
  revert check
  cases equation <;> decide +kernel

end JoseProtoSpec.Satisfiable

end
