module

public import FictionetProtoJose.Groups.jwt_check_header
public import JoseProofs.Lemmas.ProtoFacts
import all FictionetProtoJose.Groups.json_member_eq
import all FictionetProtoJose.Groups.jwt_check_header

@[expose] public section

open Aeneas Aeneas.Std Result Wire fictionet_proto_jose JoseProtoSpec

namespace JoseCodec

/-- Agreement at the boundary where a bounded JSON parser hands JOSE an
object. Member names and string values are already unescaped. -/
structure JsonAgreement {J : Type} (jsonImpl : json.JsonObject J) (doc : J)
    (source : Slice U8) (members : Object) (value : Usize → Value) : Prop where
  unique : NamesUnique members
  member : ∀ fieldName : Slice U8, ∃ found : Option Usize,
    jsonImpl.member doc source fieldName = ok found ∧ found.map value = lookup fieldName.val members
  string : ∀ handle expected,
    jsonImpl.string_eq doc source handle expected = ok (decide (value handle = .text expected.val))

theorem member_eq_spec {J : Type} (jsonImpl : json.JsonObject J) (doc : J)
    (source : Slice U8) (members : Object) (value : Usize → Value)
    (agrees : JsonAgreement jsonImpl doc source members value) (fieldName expected : Slice U8) :
    json.member_eq jsonImpl doc source fieldName expected =
      ok (decide (lookup fieldName.val members = some (.text expected.val))) := by
  obtain ⟨found, runs, meaning⟩ := agrees.member fieldName
  rw [← meaning]
  cases found with
  | none => simp [json.member_eq, runs]
  | some handle => simp [json.member_eq, runs, agrees.string]

theorem member_eq_of_found {J : Type} (jsonImpl : json.JsonObject J) (doc : J)
    (source fieldName expected : Slice U8) (i : Usize)
    (hm : jsonImpl.member doc source fieldName = ok (some i))
    (hs : jsonImpl.string_eq doc source i expected = ok true) :
    json.member_eq jsonImpl doc source fieldName expected = ok true := by
  simp [json.member_eq, hm, hs]

/-- The translated checker only needs agreement on its four member names
and the two strings it compares. -/
theorem translated_check_header_of_queries {J : Type} (jsonImpl : json.JsonObject J) (doc : J)
    (source expected : Slice U8) (members : Object) (value : Usize → Value)
    (unique : NamesUnique members)
    (member : ∀ fieldName : Slice U8, fieldName.val ∈ [utf8 "alg", utf8 "typ", utf8 "crit", utf8 "b64", utf8 "cty"] →
      ∃ found : Option Usize, jsonImpl.member doc source fieldName = ok found ∧
        found.map value = lookup fieldName.val members)
    (string : ∀ handle (query : Slice U8), query.val = utf8 "Ed25519" ∨ query = expected →
      jsonImpl.string_eq doc source handle query = ok (decide (value handle = .text query.val))) :
    jwt.check_header jsonImpl doc source expected = ok (core.result.Result.Ok ()) ↔ HeaderGrammar expected.val members := by
  have a : (Array.to_slice (Array.make 3#usize [97#u8, 108#u8, 103#u8])).val = utf8 "alg" := by decide
  have e : (Array.to_slice (Array.make 7#usize [69#u8, 100#u8, 50#u8, 53#u8, 53#u8, 49#u8, 57#u8])).val =
      utf8 "Ed25519" := by decide
  have t : (Array.to_slice (Array.make 3#usize [116#u8, 121#u8, 112#u8])).val = utf8 "typ" := by decide
  let crit := Array.to_slice (Array.make 4#usize [99#u8, 114#u8, 105#u8, 116#u8])
  let b64 := Array.to_slice (Array.make 3#usize [98#u8, 54#u8, 52#u8])
  have c : crit.val = utf8 "crit" := by decide
  have b : b64.val = utf8 "b64" := by decide
  let cty := Array.to_slice (Array.make 3#usize [99#u8, 116#u8, 121#u8])
  have y : cty.val = utf8 "cty" := by decide
  have memberEq (fieldName query : Slice U8)
      (nameUsed : fieldName.val ∈ [utf8 "alg", utf8 "typ", utf8 "crit", utf8 "b64", utf8 "cty"])
      (queryUsed : query.val = utf8 "Ed25519" ∨ query = expected) :
      json.member_eq jsonImpl doc source fieldName query =
        ok (decide (lookup fieldName.val members = some (.text query.val))) := by
    obtain ⟨found, runs, meaning⟩ := member fieldName nameUsed
    rw [← meaning]
    cases found with
    | none => simp [json.member_eq, runs]
    | some handle => simp [json.member_eq, runs, string handle query queryUsed]
  have algRun := memberEq (Array.to_slice (Array.make 3#usize [97#u8, 108#u8, 103#u8]))
    (Array.to_slice (Array.make 7#usize [69#u8, 100#u8, 50#u8, 53#u8, 53#u8, 49#u8, 57#u8]))
    (by rw [a]; simp) (Or.inl e)
  have typRun := memberEq (Array.to_slice (Array.make 3#usize [116#u8, 121#u8, 112#u8])) expected
    (by rw [t]; simp) (Or.inr rfl)
  obtain ⟨critical, runsC, mapsC⟩ := member crit (by rw [c]; simp)
  obtain ⟨extension, runsB, mapsB⟩ := member b64 (by rw [b]; simp)
  obtain ⟨content, runsY, mapsY⟩ := member cty (by rw [y]; simp)
  rw [c] at mapsC
  rw [b] at mapsB
  rw [y] at mapsY
  unfold jwt.check_header
  simp only [lift, bind_ok, algRun, typRun, a, e, t,
    core.slice.Slice.is_empty, Slice.length, decide_eq_true_eq]
  dsimp only [crit] at runsC
  dsimp only [b64] at runsB
  dsimp only [cty] at runsY
  have hiff : (lookup (utf8 "alg") members = some (.text (utf8 "Ed25519")) ∧ expected.val ≠ [] ∧
      lookup (utf8 "typ") members = some (.text expected.val) ∧
      critical.map value = none ∧ extension.map value = none ∧ content.map value = none) ↔
      HeaderGrammar expected.val members := by
    rw [mapsC, mapsB, mapsY]
    constructor
    · intro h
      have h1 := h.1
      have h2 := h.2.1
      have h3 := h.2.2.1
      have hr := h.2.2.2
      exact {
        unique := unique, nonempty := h2, alg := h1, typ := h3, crit := hr.1,
        encoded := hr.2.1, cty := hr.2.2 }
    · intro hg
      refine ⟨hg.alg, hg.nonempty, hg.typ, ?_⟩
      exact ⟨hg.crit, hg.encoded, hg.cty⟩
  rw [← hiff]
  by_cases alg : lookup (utf8 "alg") members = some (.text (utf8 "Ed25519")) <;>
    by_cases empty : expected.val = [] <;>
    by_cases typ : lookup (utf8 "typ") members = some (.text expected.val) <;>
    cases critical <;> cases extension <;> cases content <;>
    simp [alg, empty, typ, runsC, runsB, runsY]

theorem translated_check_header {J : Type} (jsonImpl : json.JsonObject J) (doc : J)
    (source expected : Slice U8) (members : Object) (value : Usize → Value)
    (agrees : JsonAgreement jsonImpl doc source members value) :
    jwt.check_header jsonImpl doc source expected = ok (core.result.Result.Ok ()) ↔ HeaderGrammar expected.val members :=
  translated_check_header_of_queries jsonImpl doc source expected members value agrees.unique
    (fun fieldName _ => agrees.member fieldName) (fun handle query _ => agrees.string handle query)

theorem translated_header_checks_typ {J : Type} (jsonImpl : json.JsonObject J) (doc : J)
    (source expected : Slice U8) (members : Object) (value : Usize → Value)
    (agrees : JsonAgreement jsonImpl doc source members value)
    (h : jwt.check_header jsonImpl doc source expected = ok (core.result.Result.Ok ())) :
    lookup (utf8 "typ") members = some (.text expected.val) :=
  (translated_check_header jsonImpl doc source expected members value agrees |>.mp h).typ

end JoseCodec
