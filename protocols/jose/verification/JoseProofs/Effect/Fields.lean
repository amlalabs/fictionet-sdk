module

public import JoseProofs.Effect.ThumbprintCodec
public import JoseProofs.Effect.ClaimsCodec

/-!
# Effect lemma for `jwt.parse_claims`
-/

@[expose] public section

open Aeneas Aeneas.Std Result Wire fictionet_proto_jose

namespace JoseFieldsEffect

open JoseCodec JoseProtoSpec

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
    | some a =>
      refine Or.inl ⟨by simp [projectSpan, shape], ?_⟩
      exact ⟨some a, a, shape, rfl⟩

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
  · rintro ⟨claims, hg⟩
    unfold ClaimsGrammar at hg
    casesm* _ ∧ _
    refine ⟨by assumption, ⟨claims.iss, by assumption⟩, ⟨claims.sub, by assumption⟩, ?_⟩
    refine ⟨⟨claims.aud, by assumption⟩, ⟨claims.exp, by assumption⟩, ⟨claims.nbf, by assumption⟩, ?_⟩
    exact ⟨⟨claims.iat, by assumption⟩, ⟨claims.jti, by assumption⟩⟩
  · intro h
    casesm* _ ∧ _
    obtain ⟨c1, a1⟩ : ∃ c, OptionalClaim TextValue (lookup (utf8 "iss") members) c := by assumption
    obtain ⟨c2, a2⟩ : ∃ c, OptionalClaim TextValue (lookup (utf8 "sub") members) c := by assumption
    obtain ⟨c3, a3⟩ : ∃ c, OptionalClaim AudienceValue (lookup (utf8 "aud") members) c := by assumption
    obtain ⟨c4, a4⟩ : ∃ c, OptionalClaim NumberValue (lookup (utf8 "exp") members) c := by assumption
    obtain ⟨c5, a5⟩ : ∃ c, OptionalClaim NumberValue (lookup (utf8 "nbf") members) c := by assumption
    obtain ⟨c6, a6⟩ : ∃ c, OptionalClaim NumberValue (lookup (utf8 "iat") members) c := by assumption
    obtain ⟨c7, a7⟩ : ∃ c, OptionalClaim TextValue (lookup (utf8 "jti") members) c := by assumption
    refine ⟨{ iss := c1, sub := c2, aud := c3, exp := c4, nbf := c5, iat := c6, jti := c7 },
      by assumption, a1, ?_⟩
    refine ⟨a2, a3, a4, ?_⟩
    exact ⟨a5, a6, a7⟩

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
theorem parse_claims_effect {J : Type} (jsonImpl : json.JsonObject J) (doc : J)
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
      r = jwt.RegisteredClaims.mk ((handle (JoseProtoSpec.utf8 "iss")).map range)
        ((handle (JoseProtoSpec.utf8 "sub")).map range)
        ((handle (JoseProtoSpec.utf8 "aud")).map range)
        ((handle (JoseProtoSpec.utf8 "exp")).map range)
        ((handle (JoseProtoSpec.utf8 "nbf")).map range)
        ((handle (JoseProtoSpec.utf8 "iat")).map range)
        ((handle (JoseProtoSpec.utf8 "jti")).map range) ∧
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
    refine ⟨h.symm, unique, c1, ?_⟩
    refine ⟨c2, c3, c4, ?_⟩
    exact ⟨c5, c6, c7⟩
  · rintro ⟨h, _⟩
    exact h.symm

/-- When no member is present, `parse_claims` returns the empty claims record. -/
theorem parse_claims_none {J : Type} (jsonImpl : json.JsonObject J) (doc : J) (source : Slice U8)
    (member : ∀ fieldName : Slice U8, jsonImpl.member doc source fieldName = ok none) :
    jwt.parse_claims jsonImpl doc source =
      ok (.Ok (jwt.RegisteredClaims.mk none none none none none none none)) := by
  have hstr : ∀ fn : Slice U8, jwt.optional_string jsonImpl doc source fn = ok (.Ok none) :=
    fun fn => optional_string_none jsonImpl doc source fn (member fn)
  have hdt : ∀ fn : Slice U8, jwt.optional_date jsonImpl doc source fn = ok (.Ok none) :=
    fun fn => optional_date_none jsonImpl doc source fn (member fn)
  have haud := audience_none jsonImpl doc source (member audienceName)
  unfold jwt.parse_claims
  simp [lift, hstr, hdt, haud, core.result.Result.Insts.CoreOpsTry.branch]

end JoseFieldsEffect
