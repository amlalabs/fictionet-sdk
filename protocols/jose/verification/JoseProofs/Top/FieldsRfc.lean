module

public import JoseProofs.Lemmas.ThumbprintCodec
public import JoseProofs.Lemmas.ClaimsCodec

/-!
# The translated header, claims and thumbprint codecs meet the JOSE RFCs

Stated over the RFC spec alone (`rfc/jose`, `JoseProtoSpec`). The JSON
object the Rust reads through its `JsonObject` trait is described in each
statement by the RFC's own `Object` (its members in order, after escape
processing) and a map from the trait's handles to RFC `Value`s.

* `thumbprint_input_rfc`: `thumbprint_input` writes the RFC 7638 §3.2
  hash input `JoseProtoSpec.thumbprintInput` of the public key.
* `check_header_rfc`: `check_header` accepts a protected header exactly
  when it meets RFC 7515 §§4.1.1 and 5.2 (`CompactHeader`) for the
  fully specified `Ed25519` algorithm with no supported extension, names
  the caller's type, and has no `crit`, `b64` or `cty`, so its content is
  the direct JWT RFC 7519 §7.2 reads (`DirectJwtContent`).
* `parse_claims_rfc`: `parse_claims` succeeds exactly when the claims meet
  the RFC 7519 §4.1 grammar (`ClaimsGrammar`), and returns the source span
  of each registered claim that is present.
-/

@[expose] public section

open Aeneas Aeneas.Std Result Wire fictionet_proto_jose

namespace JoseFieldsRfc

open JoseCodec JoseProtoSpec

/-- RFC 7638 §3.2, RFC 8037 §2. With an `encode` that writes
`JoseProtoSpec.base64url`, the translated `thumbprint_input` writes the
three required public members of the Ed25519 key in lexicographic order,
with no whitespace, across the whole 79-octet output. -/
theorem thumbprint_input_rfc {B : Type} (impl : compact.Base64Url B)
    (encodes : ∀ raw output : Slice U8,
      (JoseProtoSpec.base64url raw.val).length ≤ output.length →
      ∃ n output', impl.encode raw output = ok (.Ok n, output') ∧
        n.val = (JoseProtoSpec.base64url raw.val).length ∧
        output'.val = JoseProtoSpec.base64url raw.val ++ output.val.drop n.val)
    (key : jwk.PublicJwk) (output : Array U8 79#usize) :
    ∃ final, jwk.thumbprint_input impl key output = ok (.Ok (), final) ∧
      final.val = JoseProtoSpec.thumbprintInput JoseProtoSpec.base64url key.x.val :=
  translated_thumbprint_input impl JoseProtoSpec.base64url encodes key output
    (JoseProtoSpec.base64url_key_length _ (by simp))

/-- RFC 7515 §§4.1.1, 4.1.11 and 5.2 steps 4 and 5; RFC 7797 §§3 and 7.
For a JSON object view whose member lookups and string comparisons are
those of the RFC object `members`, which has unique names, the translated
`check_header` accepts exactly the headers that meet `CompactHeader` for
the `Ed25519` algorithm with no supported critical extension, under every
`crit` choice, with the encoded payload and direct (not nested) JWT
content (RFC 7519 §§5.2 and 7.2), that name the caller's nonempty type in
`typ`, and that have no `crit`, `b64` or `cty`. -/
theorem check_header_rfc {J : Type} (jsonImpl : json.JsonObject J) (doc : J)
    (source expected : Slice U8) (members : JoseProtoSpec.Object)
    (value : Usize → JoseProtoSpec.Value)
    (unique : JoseProtoSpec.NamesUnique members)
    (member : ∀ fieldName : Slice U8, ∃ found : Option Usize,
      jsonImpl.member doc source fieldName = ok found ∧
        found.map value = JoseProtoSpec.lookup fieldName.val members)
    (string : ∀ (handle : Usize) (query : Slice U8),
      jsonImpl.string_eq doc source handle query = ok (decide (value handle = .text query.val))) :
    jwt.check_header jsonImpl doc source expected = ok (.Ok ()) ↔
      JoseProtoSpec.CompactHeader (· = JoseProtoSpec.utf8 "Ed25519") (fun _ => False) members ∧
      (∀ critical : JoseProtoSpec.CriticalChoice, critical.Holds members) ∧
      JoseProtoSpec.JwtEncodedPayload members ∧ expected.val ≠ [] ∧
      JoseProtoSpec.lookup (JoseProtoSpec.utf8 "typ") members = some (.text expected.val) ∧
      JoseProtoSpec.lookup (JoseProtoSpec.utf8 "crit") members = none ∧
      JoseProtoSpec.lookup (JoseProtoSpec.utf8 "b64") members = none ∧
      JoseProtoSpec.DirectJwtContent members ∧
      JoseProtoSpec.lookup (JoseProtoSpec.utf8 "cty") members = none := by
  rw [translated_check_header_of_queries jsonImpl doc source expected members value unique
    (fun fieldName _ => member fieldName) (fun handle query _ => string handle query)]
  unfold HeaderGrammar EncodedPayload
  constructor
  · rintro ⟨u, ne, alg, typ, crit, b64, cty⟩
    refine ⟨⟨u, ⟨_, alg, rfl⟩, by simp [CriticalRecipient, crit]⟩, fun critical => ?_,
      Or.inl b64, ne, typ, crit, b64, by simp [DirectJwtContent, cty], cty⟩
    cases critical <;> simp [CriticalChoice.Holds, CriticalProducer, crit]
  · rintro ⟨⟨u, ⟨alg, hl, rfl⟩, _⟩, _, _, ne, typ, crit, b64, _, cty⟩
    exact ⟨u, ne, hl, typ, crit, b64, cty⟩

/-- RFC 7519 §5.1: with the caller's type `JWT`, every header that
`check_header` accepts meets `TypRecommendation`. It names `JWT` in `typ`,
which the recommendation allows. -/
theorem check_header_typ_rfc {J : Type} (jsonImpl : json.JsonObject J) (doc : J)
    (source expected : Slice U8) (members : JoseProtoSpec.Object)
    (value : Usize → JoseProtoSpec.Value)
    (unique : JoseProtoSpec.NamesUnique members)
    (member : ∀ fieldName : Slice U8, ∃ found : Option Usize,
      jsonImpl.member doc source fieldName = ok found ∧
        found.map value = JoseProtoSpec.lookup fieldName.val members)
    (string : ∀ (handle : Usize) (query : Slice U8),
      jsonImpl.string_eq doc source handle query = ok (decide (value handle = .text query.val)))
    (typJwt : expected.val = JoseProtoSpec.utf8 "JWT") :
    jwt.check_header jsonImpl doc source expected = ok (.Ok ()) →
      JoseProtoSpec.TypRecommendation members := by
  intro h
  obtain ⟨_, _, _, _, typ, _⟩ :=
    (check_header_rfc jsonImpl doc source expected members value unique member string).mp h
  unfold JoseProtoSpec.TypRecommendation
  right
  rw [typ, typJwt]

/-- Each projected claim either succeeds with the span of its handle, and
the claim has the shape RFC 7519 §4.1 asks for, or fails, and it does not. -/
theorem projectSpan_cases {α : Type} (get : Value → Option α) (value : Usize → Value)
    (range : Usize → json.Span) (found : Option Usize) :
    (projectSpan get value range found = .Ok (found.map range) ∧
        ∃ claim, OptionalClaim get (found.map value) claim) ∨
      (projectSpan get value range found = .Err .Json ∧
        ¬ ∃ claim, OptionalClaim get (found.map value) claim) := by
  cases found with
  | none => exact Or.inl ⟨rfl, none, rfl⟩
  | some i =>
    cases shape : get (value i) with
    | none =>
      refine Or.inr ⟨by simp [projectSpan, shape], ?_⟩
      rintro ⟨claim, a, ha, _⟩
      simp [shape] at ha
    | some a => exact Or.inl ⟨by simp [projectSpan, shape], some a, a, shape, rfl⟩

theorem claimsGrammar_exists (members : Object) :
    (∃ claims, ClaimsGrammar members claims) ↔ NamesUnique members ∧
      (∃ c, OptionalClaim TextValue (lookup (utf8 "iss") members) c) ∧
      (∃ c, OptionalClaim TextValue (lookup (utf8 "sub") members) c) ∧
      (∃ c, OptionalClaim AudienceValue (lookup (utf8 "aud") members) c) ∧
      (∃ c, OptionalClaim NumberValue (lookup (utf8 "exp") members) c) ∧
      (∃ c, OptionalClaim NumberValue (lookup (utf8 "nbf") members) c) ∧
      (∃ c, OptionalClaim NumberValue (lookup (utf8 "iat") members) c) ∧
      (∃ c, OptionalClaim TextValue (lookup (utf8 "jti") members) c) := by
  constructor
  · rintro ⟨_, u, a1, a2, a3, a4, a5, a6, a7⟩
    exact ⟨u, ⟨_, a1⟩, ⟨_, a2⟩, ⟨_, a3⟩, ⟨_, a4⟩, ⟨_, a5⟩, ⟨_, a6⟩, ⟨_, a7⟩⟩
  · rintro ⟨u, ⟨c1, a1⟩, ⟨c2, a2⟩, ⟨c3, a3⟩, ⟨c4, a4⟩, ⟨c5, a5⟩, ⟨c6, a6⟩, ⟨c7, a7⟩⟩
    exact ⟨⟨c1, c2, c3, c4, c5, c6, c7⟩, u, a1, a2, a3, a4, a5, a6, a7⟩

private theorem literal_iss :
    (Array.to_slice (Array.make 3#usize [105#u8, 115#u8, 115#u8])).val = utf8 "iss" := by decide
private theorem literal_sub :
    (Array.to_slice (Array.make 3#usize [115#u8, 117#u8, 98#u8])).val = utf8 "sub" := by decide
private theorem literal_aud : audienceName.val = utf8 "aud" := by decide
private theorem literal_exp :
    (Array.to_slice (Array.make 3#usize [101#u8, 120#u8, 112#u8])).val = utf8 "exp" := by decide
private theorem literal_nbf :
    (Array.to_slice (Array.make 3#usize [110#u8, 98#u8, 102#u8])).val = utf8 "nbf" := by decide
private theorem literal_iat :
    (Array.to_slice (Array.make 3#usize [105#u8, 97#u8, 116#u8])).val = utf8 "iat" := by decide
private theorem literal_jti :
    (Array.to_slice (Array.make 3#usize [106#u8, 116#u8, 105#u8])).val = utf8 "jti" := by decide

-- Each claim step below runs on both outcomes of its projection, and each
-- outcome uses a different half of the simp set.
set_option linter.unusedSimpArgs false in
/-- RFC 7519 §§4 and 4.1.1–4.1.7. For a JSON object view whose member
lookups, kinds and spans are those of the RFC object `members`, which has
unique names, the translated `parse_claims` returns `r` exactly when `r`
holds the span of each registered claim present and the claims meet the
RFC 7519 grammar: `iss`, `sub` and `jti` are strings, `aud` is a string or
an array of strings, and `exp`, `nbf` and `iat` are numbers. -/
theorem parse_claims_rfc {J : Type} (jsonImpl : json.JsonObject J) (doc : J)
    (source : Slice U8) (members : JoseProtoSpec.Object) (value : Usize → JoseProtoSpec.Value)
    (handle : Bytes → Option Usize) (range : Usize → json.Span)
    (unique : JoseProtoSpec.NamesUnique members)
    (member : ∀ fieldName : Slice U8, jsonImpl.member doc source fieldName = ok (handle fieldName.val))
    (found : ∀ fieldName : Bytes, (handle fieldName).map value = JoseProtoSpec.lookup fieldName members)
    (kind : ∀ i, ∃ k : json.Kind, jsonImpl.kind doc i = ok k ∧
      match value i with
      | .text _ => k = .String
      | .number _ => k = .Number
      | .texts _ => k = .Array
      | .bool _ => k ≠ .String ∧ k ≠ .Number
      | .other => k ≠ .String ∧ k ≠ .Number)
    (strings : ∀ i, jsonImpl.kind doc i = ok .Array →
      jsonImpl.strings doc i = ok (match value i with | .texts _ => true | _ => false))
    (span : ∀ i, jsonImpl.span doc i = ok (range i)) (r : jwt.RegisteredClaims) :
    jwt.parse_claims jsonImpl doc source = ok (.Ok r) ↔
      r = ⟨(handle (JoseProtoSpec.utf8 "iss")).map range, (handle (JoseProtoSpec.utf8 "sub")).map range,
        (handle (JoseProtoSpec.utf8 "aud")).map range, (handle (JoseProtoSpec.utf8 "exp")).map range,
        (handle (JoseProtoSpec.utf8 "nbf")).map range, (handle (JoseProtoSpec.utf8 "iat")).map range,
        (handle (JoseProtoSpec.utf8 "jti")).map range⟩ ∧
      ∃ claims, JoseProtoSpec.ClaimsGrammar members claims := by
  have shape : ClaimShapeAgreement jsonImpl doc value range :=
    ⟨fun i => by
      obtain ⟨k, runs, meaning⟩ := kind i
      refine ⟨k, runs, ?_⟩
      cases hv : value i <;> simp only [hv] at meaning <;> simpa [ClaimKind] using meaning,
     strings, span⟩
  have memberRuns : ∀ (fieldName : Slice U8) (spelled : Bytes), fieldName.val = spelled →
      jsonImpl.member doc source fieldName = ok (handle spelled) := by
    intro fieldName spelled h
    rw [member, h]
  have iss := translated_text_claim_of_shape jsonImpl doc source _ value range shape _
    (memberRuns _ _ literal_iss)
  have sub := translated_text_claim_of_shape jsonImpl doc source _ value range shape _
    (memberRuns _ _ literal_sub)
  have aud := translated_audience_of_shape jsonImpl doc source value range shape _
    (memberRuns _ _ literal_aud)
  have exp := translated_numeric_date_of_shape jsonImpl doc source _ value range shape _
    (memberRuns _ _ literal_exp)
  have nbf := translated_numeric_date_of_shape jsonImpl doc source _ value range shape _
    (memberRuns _ _ literal_nbf)
  have iat := translated_numeric_date_of_shape jsonImpl doc source _ value range shape _
    (memberRuns _ _ literal_iat)
  have jti := translated_text_claim_of_shape jsonImpl doc source _ value range shape _
    (memberRuns _ _ literal_jti)
  rw [claimsGrammar_exists]
  simp only [← found]
  unfold jwt.parse_claims
  simp only [lift, bind_ok, iss, sub, aud, exp, nbf, iat, jti]
  rcases projectSpan_cases TextValue value range (handle (utf8 "iss")) with ⟨e1, c1⟩ | ⟨e1, c1⟩ <;>
    rw [e1] <;>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] <;>
    [skip; simp [c1]]
  rcases projectSpan_cases TextValue value range (handle (utf8 "sub")) with ⟨e2, c2⟩ | ⟨e2, c2⟩ <;>
    rw [e2] <;>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] <;>
    [skip; simp [c2]]
  rcases projectSpan_cases AudienceValue value range (handle (utf8 "aud")) with ⟨e3, c3⟩ | ⟨e3, c3⟩ <;>
    rw [e3] <;>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] <;>
    [skip; simp [c3]]
  rcases projectSpan_cases NumberValue value range (handle (utf8 "exp")) with ⟨e4, c4⟩ | ⟨e4, c4⟩ <;>
    rw [e4] <;>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] <;>
    [skip; simp [c4]]
  rcases projectSpan_cases NumberValue value range (handle (utf8 "nbf")) with ⟨e5, c5⟩ | ⟨e5, c5⟩ <;>
    rw [e5] <;>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] <;>
    [skip; simp [c5]]
  rcases projectSpan_cases NumberValue value range (handle (utf8 "iat")) with ⟨e6, c6⟩ | ⟨e6, c6⟩ <;>
    rw [e6] <;>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] <;>
    [skip; simp [c6]]
  rcases projectSpan_cases TextValue value range (handle (utf8 "jti")) with ⟨e7, c7⟩ | ⟨e7, c7⟩ <;>
    rw [e7] <;>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] <;>
    [skip; simp [c7]]
  simp only [ok.injEq, core.result.Result.Ok.injEq]
  constructor
  · intro h
    exact ⟨h.symm, unique, c1, c2, c3, c4, c5, c6, c7⟩
  · rintro ⟨h, _⟩
    exact h.symm

end JoseFieldsRfc
