module

public import JoseClaimsCodec
public import JoseAsciiAgreement
public import FictionetProtoJose.Groups.jwt_verify_jwt

public section

open Aeneas Aeneas.Std Result Wire fictionet_proto_jose JoseProtoSpec
open JoseAsciiAgreement (IsAscii)

namespace JoseCodec

private def claimName (a b c : U8) : Slice U8 :=
  Array.to_slice (Array.make 3#usize [a, b, c])

private theorem all_claims_iff (members : Object) (unique : NamesUnique members) :
    (∃ claims, ClaimsGrammar members claims) ↔
      (∃ claim, OptionalClaim TextValue (lookup (utf8 "iss") members) claim) ∧
      (∃ claim, OptionalClaim TextValue (lookup (utf8 "sub") members) claim) ∧
      (∃ claim, OptionalClaim AudienceValue (lookup (utf8 "aud") members) claim) ∧
      (∃ claim, OptionalClaim NumberValue (lookup (utf8 "exp") members) claim) ∧
      (∃ claim, OptionalClaim NumberValue (lookup (utf8 "nbf") members) claim) ∧
      (∃ claim, OptionalClaim NumberValue (lookup (utf8 "iat") members) claim) ∧
      (∃ claim, OptionalClaim TextValue (lookup (utf8 "jti") members) claim) := by
  constructor
  · rintro ⟨claims, _, iss, sub, aud, exp, nbf, iat, jti⟩
    exact ⟨⟨claims.iss, iss⟩, ⟨claims.sub, sub⟩, ⟨claims.aud, aud⟩, ⟨claims.exp, exp⟩,
      ⟨claims.nbf, nbf⟩, ⟨claims.iat, iat⟩, ⟨claims.jti, jti⟩⟩
  · rintro ⟨⟨iss, issuer⟩, ⟨sub, subject⟩, ⟨aud, audience⟩, ⟨exp, expires⟩,
      ⟨nbf, notBefore⟩, ⟨iat, issued⟩, ⟨jti, identifier⟩⟩
    exact ⟨⟨iss, sub, aud, exp, nbf, iat, jti⟩, unique, issuer, subject, audience, expires,
      notBefore, issued, identifier⟩

/-- The entire translated registered-claim reader succeeds exactly when
each present registered claim has its RFC 7519 shape. Only ASCII names
are looked up. -/
theorem translated_parse_claims_result {J : Type} (impl : json.JsonObject J) (doc : J)
    (source : Slice U8) (members : Object) (value : Usize → Value)
    (range : Usize → json.Span) (unique : NamesUnique members)
    (member : ∀ fieldName : Slice U8, IsAscii fieldName.val → ∃ found : Option Usize,
      impl.member doc source fieldName = ok found ∧ found.map value = lookup fieldName.val members)
    (agrees : ClaimShapeAgreement impl doc value range) :
    (∃ outcome, jwt.parse_claims impl doc source = ok outcome) ∧
      ((∃ spans, jwt.parse_claims impl doc source = ok (.Ok spans)) ↔
        ∃ claims, ClaimsGrammar members claims) := by
  let issName := claimName 105#u8 115#u8 115#u8
  let subName := claimName 115#u8 117#u8 98#u8
  let expName := claimName 101#u8 120#u8 112#u8
  let nbfName := claimName 110#u8 98#u8 102#u8
  let iatName := claimName 105#u8 97#u8 116#u8
  let jtiName := claimName 106#u8 116#u8 105#u8
  obtain ⟨iss, findIss, meaningIss⟩ := member issName (IsAscii.of_all (by decide))
  obtain ⟨sub, findSub, meaningSub⟩ := member subName (IsAscii.of_all (by decide))
  obtain ⟨aud, findAud, meaningAud⟩ := member audienceName (IsAscii.of_all (by decide))
  obtain ⟨exp, findExp, meaningExp⟩ := member expName (IsAscii.of_all (by decide))
  obtain ⟨nbf, findNbf, meaningNbf⟩ := member nbfName (IsAscii.of_all (by decide))
  obtain ⟨iat, findIat, meaningIat⟩ := member iatName (IsAscii.of_all (by decide))
  obtain ⟨jti, findJti, meaningJti⟩ := member jtiName (IsAscii.of_all (by decide))
  have readIss := translated_text_claim_of_shape impl doc source issName value range agrees iss findIss
  have readSub := translated_text_claim_of_shape impl doc source subName value range agrees sub findSub
  have readAud := translated_audience_of_shape impl doc source value range agrees aud findAud
  have readExp := translated_numeric_date_of_shape impl doc source expName value range agrees exp findExp
  have readNbf := translated_numeric_date_of_shape impl doc source nbfName value range agrees nbf findNbf
  have readIat := translated_numeric_date_of_shape impl doc source iatName value range agrees iat findIat
  have readJti := translated_text_claim_of_shape impl doc source jtiName value range agrees jti findJti
  rw [show issName.val = utf8 "iss" by decide] at meaningIss
  rw [show subName.val = utf8 "sub" by decide] at meaningSub
  rw [show audienceName.val = utf8 "aud" by decide] at meaningAud
  rw [show expName.val = utf8 "exp" by decide] at meaningExp
  rw [show nbfName.val = utf8 "nbf" by decide] at meaningNbf
  rw [show iatName.val = utf8 "iat" by decide] at meaningIat
  rw [show jtiName.val = utf8 "jti" by decide] at meaningJti
  rw [all_claims_iff members unique, ← meaningIss, ← meaningSub, ← meaningAud,
    ← meaningExp, ← meaningNbf, ← meaningIat, ← meaningJti]
  simp only [← projection_acceptance _ value range]
  dsimp only [issName, subName, expName, claimName] at readIss readSub readExp
  dsimp only [nbfName, iatName, jtiName, claimName] at readNbf readIat readJti
  simp only [jwt.parse_claims, lift, bind_ok, readIss, readSub, readAud, readExp, readNbf, readIat, readJti]
  generalize projectSpan TextValue value range iss = readIssuer
  generalize projectSpan TextValue value range sub = readSubject
  generalize projectSpan AudienceValue value range aud = readAudience
  generalize projectSpan NumberValue value range exp = readExpiration
  generalize projectSpan NumberValue value range nbf = readNotBefore
  generalize projectSpan NumberValue value range iat = readIssued
  generalize projectSpan TextValue value range jti = readIdentifier
  simp only [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  cases readIssuer <;> simp
  cases readSubject <;> simp
  cases readAudience <;> simp
  cases readExpiration <;> simp
  cases readNotBefore <;> simp
  cases readIssued <;> simp
  cases readIdentifier <;> simp

theorem translated_parse_claims_of_ascii_names {J : Type} (impl : json.JsonObject J) (doc : J)
    (source : Slice U8) (members : Object) (value : Usize → Value)
    (range : Usize → json.Span) (unique : NamesUnique members)
    (member : ∀ fieldName : Slice U8, IsAscii fieldName.val → ∃ found : Option Usize,
      impl.member doc source fieldName = ok found ∧ found.map value = lookup fieldName.val members)
    (agrees : ClaimShapeAgreement impl doc value range) :
    (∃ spans, jwt.parse_claims impl doc source = ok (.Ok spans)) ↔
      ∃ claims, ClaimsGrammar members claims :=
  (translated_parse_claims_result impl doc source members value range unique member agrees).2

theorem translated_parse_claims_iff {J : Type} (impl : json.JsonObject J) (doc : J)
    (source : Slice U8) (members : Object) (value : Usize → Value)
    (range : Usize → json.Span) (agrees : ClaimAgreement impl doc source members value range) :
    (∃ spans, jwt.parse_claims impl doc source = ok (.Ok spans)) ↔
      ∃ claims, ClaimsGrammar members claims :=
  translated_parse_claims_of_ascii_names impl doc source members value range agrees.unique
    (fun fieldName _ => agrees.member fieldName) agrees.toClaimShapeAgreement

/-- After JWS verification and a successful object read, the JWT entry point
accepts exactly the registered claim shapes allowed by RFC 7519. -/
theorem translated_verify_jwt_claims_of_projection {V : Type} (verifier : jwt.VerifyEd25519 V)
    (capacity : Usize) (wire expected : Slice U8) (key : Array U8 32#usize)
    (workspace decoded : jwt.Workspace) (restore : jwt.Workspace → jwt.Workspace)
    (payloadBytes : Usize) (payload : Slice U8) (doc : indexed.IndexedObject capacity)
    (members : Object)
    (verified : jwt.verify_jws capacity verifier wire expected key workspace =
      ok (.Ok payloadBytes, decoded, restore))
    (prefixRead : core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨payloadBytes⟩ decoded.payload =
      ok payload)
    (readObject : indexed.object capacity payload decoded.json_limits = ok (.Ok doc))
    (projection : (∃ spans, jwt.parse_claims
      (indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject capacity) doc payload = ok (.Ok spans)) ↔
      ∃ claims, ClaimsGrammar members claims) :
    (∃ claims final back, jwt.verify_jwt capacity verifier wire expected key workspace =
      ok (.Ok ⟨payloadBytes, claims⟩, final, back)) ↔ ∃ claims, ClaimsGrammar members claims := by
  rw [← projection]
  simp [jwt.verify_jwt, verified, prefixRead, readObject, core.result.Result.Insts.CoreOpsTry.branch]
  generalize jwt.parse_claims (indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject capacity)
    doc payload = projected
  cases projected with
  | ret result =>
    cases result <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | vis => simp
  | div => simp

theorem translated_verify_jwt_claims {V : Type} (verifier : jwt.VerifyEd25519 V)
    (capacity : Usize) (wire expected : Slice U8) (key : Array U8 32#usize)
    (workspace decoded : jwt.Workspace) (restore : jwt.Workspace → jwt.Workspace)
    (payloadBytes : Usize) (payload : Slice U8) (doc : indexed.IndexedObject capacity)
    (members : Object) (value : Usize → Value) (range : Usize → json.Span)
    (verified : jwt.verify_jws capacity verifier wire expected key workspace =
      ok (.Ok payloadBytes, decoded, restore))
    (prefixRead : core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨payloadBytes⟩ decoded.payload =
      ok payload)
    (readObject : indexed.object capacity payload decoded.json_limits = ok (.Ok doc))
    (agrees : ClaimAgreement (indexed.IndexedObject.Insts.Fictionet_proto_joseJsonJsonObject capacity)
      doc payload members value range) :
    (∃ claims final back, jwt.verify_jwt capacity verifier wire expected key workspace =
      ok (.Ok ⟨payloadBytes, claims⟩, final, back)) ↔ ∃ claims, ClaimsGrammar members claims :=
  translated_verify_jwt_claims_of_projection verifier capacity wire expected key workspace decoded restore
    payloadBytes payload doc members verified prefixRead readObject
    (translated_parse_claims_iff _ doc payload members value range agrees)

end JoseCodec
