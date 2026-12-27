module

public import FictionetProtoJose.Groups.jwt_audience
public import FictionetProtoJose.Groups.indexed_IndexedObject
public import JoseProofs.Effect.HeaderCodec
import all FictionetProtoJose.Groups.jwt_audience
import all FictionetProtoJose.Groups.jwt_optional_date
import all FictionetProtoJose.Groups.jwt_optional_string
public import FictionetProtoJose.Groups.jwt_optional_date
public import FictionetProtoJose.Groups.jwt_optional_string

@[expose] public section

open Aeneas Aeneas.Std Result Wire fictionet_proto_jose JoseProtoSpec

namespace JoseCodec

def ClaimKind (value : Value) (kind : json.Kind) : Prop :=
  match value with
  | .text _ => kind = .String
  | .number _ => kind = .Number
  | .texts _ => kind = .Array
  | .bool _ => kind ≠ .String ∧ kind ≠ .Number
  | .other => kind ≠ .String ∧ kind ≠ .Number

/-- The claim reader classifies each selected handle and returns its source
span. A mixed array projects to `.other`. -/
structure ClaimShapeAgreement {J : Type} (impl : json.JsonObject J) (doc : J)
    (value : Usize → Value) (range : Usize → json.Span) : Prop where
  kind : ∀ i, ∃ k : json.Kind, impl.kind doc i = ok k ∧ ClaimKind (value i) k
  strings : ∀ i, impl.kind doc i = ok .Array →
    impl.strings doc i = ok (match value i with | .texts _ => true | _ => false)
  span : ∀ i, impl.span doc i = ok (range i)

/-- The original agreement includes full member and string comparison. -/
structure ClaimAgreement {J : Type} (impl : json.JsonObject J) (doc : J)
    (source : Slice U8) (members : Object) (value : Usize → Value)
    (range : Usize → json.Span) : Prop extends JsonAgreement impl doc source members value,
      ClaimShapeAgreement impl doc value range

abbrev SpanResult := core.result.Result (Option json.Span) fictionet_proto_jose.Error

def projectSpan {α : Type} (get : Value → Option α) (value : Usize → Value)
    (range : Usize → json.Span) (found : Option Usize) : SpanResult :=
  match found with
  | none => .Ok none
  | some i =>
    match get (value i) with
    | none => .Err .Json
    | some _ => .Ok (some (range i))

theorem translated_text_claim_of_shape {J : Type} (impl : json.JsonObject J) (doc : J)
    (source fieldName : Slice U8) (value : Usize → Value)
    (range : Usize → json.Span) (agrees : ClaimShapeAgreement impl doc value range)
    (found : Option Usize) (memberRun : impl.member doc source fieldName = ok found) :
    jwt.optional_string impl doc source fieldName = ok (projectSpan TextValue value range found) := by
  cases found with
  | none => simp [jwt.optional_string, memberRun, projectSpan]
  | some i =>
    obtain ⟨k, kindRun, kindShape⟩ := agrees.kind i
    cases meaning : value i
    all_goals simp only [meaning, ClaimKind] at kindShape
    all_goals cases k <;> simp_all [jwt.optional_string, projectSpan, TextValue, agrees.span]

theorem translated_numeric_date_of_shape {J : Type} (impl : json.JsonObject J) (doc : J)
    (source fieldName : Slice U8) (value : Usize → Value)
    (range : Usize → json.Span) (agrees : ClaimShapeAgreement impl doc value range)
    (found : Option Usize) (memberRun : impl.member doc source fieldName = ok found) :
    jwt.optional_date impl doc source fieldName = ok (projectSpan NumberValue value range found) := by
  cases found with
  | none => simp [jwt.optional_date, memberRun, projectSpan]
  | some i =>
    obtain ⟨k, kindRun, kindShape⟩ := agrees.kind i
    cases meaning : value i
    all_goals simp only [meaning, ClaimKind] at kindShape
    all_goals cases k <;> simp_all [jwt.optional_date, projectSpan, NumberValue, agrees.span]

def audienceName : Slice U8 := Array.to_slice (Array.make 3#usize [97#u8, 117#u8, 100#u8])

theorem translated_audience_of_shape {J : Type} (impl : json.JsonObject J) (doc : J)
    (source : Slice U8) (value : Usize → Value)
    (range : Usize → json.Span) (agrees : ClaimShapeAgreement impl doc value range)
    (found : Option Usize) (memberRun : impl.member doc source audienceName = ok found) :
    jwt.audience impl doc source = ok (projectSpan AudienceValue value range found) := by
  unfold audienceName at memberRun
  cases found with
  | none => simp [jwt.audience, lift, memberRun, projectSpan]
  | some i =>
    obtain ⟨k, kindRun, kindShape⟩ := agrees.kind i
    have strings := agrees.strings i
    cases meaning : value i
    all_goals simp only [meaning, ClaimKind] at kindShape strings
    all_goals cases k <;>
      simp_all [jwt.audience, lift, projectSpan, AudienceValue, agrees.span]

theorem translated_text_claim {J : Type} (impl : json.JsonObject J) (doc : J)
    (source fieldName : Slice U8) (members : Object) (value : Usize → Value)
    (range : Usize → json.Span) (agrees : ClaimAgreement impl doc source members value range)
    (found : Option Usize) (memberRun : impl.member doc source fieldName = ok found) :
    jwt.optional_string impl doc source fieldName = ok (projectSpan TextValue value range found) :=
  translated_text_claim_of_shape impl doc source fieldName value range agrees.toClaimShapeAgreement found memberRun

theorem translated_numeric_date {J : Type} (impl : json.JsonObject J) (doc : J)
    (source fieldName : Slice U8) (members : Object) (value : Usize → Value)
    (range : Usize → json.Span) (agrees : ClaimAgreement impl doc source members value range)
    (found : Option Usize) (memberRun : impl.member doc source fieldName = ok found) :
    jwt.optional_date impl doc source fieldName = ok (projectSpan NumberValue value range found) :=
  translated_numeric_date_of_shape impl doc source fieldName value range agrees.toClaimShapeAgreement found memberRun

theorem translated_audience {J : Type} (impl : json.JsonObject J) (doc : J)
    (source : Slice U8) (members : Object) (value : Usize → Value)
    (range : Usize → json.Span) (agrees : ClaimAgreement impl doc source members value range)
    (found : Option Usize) (memberRun : impl.member doc source audienceName = ok found) :
    jwt.audience impl doc source = ok (projectSpan AudienceValue value range found) :=
  translated_audience_of_shape impl doc source value range agrees.toClaimShapeAgreement found memberRun

theorem projection_acceptance {α : Type} (get : Value → Option α) (value : Usize → Value)
    (range : Usize → json.Span) (found : Option Usize) :
    (∃ span, projectSpan get value range found = .Ok span) ↔
      ∃ claim, OptionalClaim get (found.map value) claim := by
  cases found with
  | none => exact ⟨fun _ => ⟨none, rfl⟩, fun _ => ⟨none, rfl⟩⟩
  | some i =>
    unfold projectSpan OptionalClaim
    cases shape : get (value i) <;> simp [shape]

/-- The translated JSON projection has exactly its configured node capacity. -/
theorem indexed_storage_length (capacity : Usize) (doc : indexed.IndexedObject capacity) :
    doc.nodes.val.length = capacity.val := by simp

theorem optional_string_none {J : Type} (impl : json.JsonObject J) (doc : J)
    (source fieldName : Slice U8) (h : impl.member doc source fieldName = ok none) :
    jwt.optional_string impl doc source fieldName = ok (.Ok none) := by
  simp [jwt.optional_string, h]

theorem optional_date_none {J : Type} (impl : json.JsonObject J) (doc : J)
    (source fieldName : Slice U8) (h : impl.member doc source fieldName = ok none) :
    jwt.optional_date impl doc source fieldName = ok (.Ok none) := by
  simp [jwt.optional_date, h]

theorem audience_none {J : Type} (impl : json.JsonObject J) (doc : J) (source : Slice U8)
    (h : impl.member doc source audienceName = ok none) :
    jwt.audience impl doc source = ok (.Ok none) := by
  unfold audienceName at h
  simp [jwt.audience, lift, h]

end JoseCodec
