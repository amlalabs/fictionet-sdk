import Http2EngineSection

/-! # `fields::classify` against the spec's `classify`, by site

The spec's `Interface.classify` (RFC 9113 sections 8.1.1, 8.2 and 8.3)
classifies a field list at the site `sectionSite` gives. The engine's
`fields::classify` takes that site as a `Site`. `ClassifiedIs` says when an
engine answer is the spec's: the same constructor, the same status, and a
content-length related by `DeclaredIs`.

Proved here for the response and trailers sites (`classify_response_spec`,
`classify_trailers_spec`). The request site waits for `request_pseudo`
(the URI grammar) and `authority_differs` (`originKey`).
-/

open Aeneas Aeneas.Std Result
open Http2EngineView Http2EngineArena Http2EngineClassify Http2EngineLength Http2EngineSection

namespace Http2EngineClassifySpec

/-- An engine classification is the spec's. -/
def ClassifiedIs : fictionet_engine_http2.fields.Classified → Http2Spec.Fields → Prop
  | .Malformed, .malformed => True
  | .Trailers, .trailers false => True
  | .Request head connect length, .request head' connect' length' =>
      head = head' ∧ connect = connect' ∧ DeclaredIs length length'
  | .Response status length, .response status' length' =>
      status.val = status' ∧ DeclaredIs length length'
  | _, _ => False

theorem classify_malformed_fields (c : Http2Spec.Connection) (sending : Bool) (id : Nat)
    (promise : Bool) (fs : List Http2Spec.Interface.Field)
    (hv : fs.all Http2Spec.Interface.fieldValid = false) :
    Http2Spec.Interface.classify c sending id promise fs = .malformed := by
  unfold Http2Spec.Interface.classify
  simp [hv, Id.run]
  rfl

theorem classify_malformed_section (c : Http2Spec.Connection) (sending : Bool) (id : Nat)
    (promise : Bool) (fs : List Http2Spec.Interface.Field)
    (hs : HttpSemantics.sectionValid .http2 (Http2Spec.Interface.sectionSite c sending id promise)
      (fun _ => false) (fun _ => false) (fs.map Http2Spec.Interface.semanticField) = false) :
    Http2Spec.Interface.classify c sending id promise fs = .malformed := by
  unfold Http2Spec.Interface.classify
  simp [hs, Id.run]
  rfl

/-- RFC 9113 sections 8.1.1, 8.2 and 8.3.2: on a response site the engine
classifies a field list exactly as the spec's `classify`. `hmax`: the
octets are shorter than the largest `usize`, as every Rust slice of octets
is. -/
theorem classify_response_spec (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths)
    (scratch : Slice U8) (c : Http2Spec.Connection) (sending : Bool) (id : Nat) (promise : Bool)
    (hsite : Http2Spec.Interface.sectionSite c sending id promise = .response)
    (hmax : o.val.length < Usize.max) :
    ∃ r, fictionet_engine_http2.fields.classify o l .Response scratch = ok (r, scratch) ∧
      ClassifiedIs r (Http2Spec.Interface.classify c sending id promise
        (Http2EngineClassify.fieldsOf o l)) := by
  unfold fictionet_engine_http2.fields.classify
  rw [all_valid_spec, bind_ok]
  by_cases hv : (Http2EngineClassify.fieldsOf o l).all Http2Spec.Interface.fieldValid = true
  · simp only [hv, ↓reduceIte]
    rw [section_valid_response o l hmax hv, bind_ok]
    by_cases hs : HttpSemantics.sectionValid .http2 .response (fun _ => false) (fun _ => false)
        (sems o l) = true
    · simp only [hs, ↓reduceIte]
      obtain ⟨r0, hr0, hri⟩ := content_length_spec o l
      rw [hr0, bind_ok]
      cases r0 with
      | none =>
        have hcl : Http2Spec.Interface.contentLength (Http2EngineClassify.fieldsOf o l) = none := by
          revert hri
          cases Http2Spec.Interface.contentLength (Http2EngineClassify.fieldsOf o l) <;>
            simp [LengthIs]
        refine ⟨_, rfl, ?_⟩
        unfold Http2Spec.Interface.classify
        have ht : (HttpSemantics.Section.response == HttpSemantics.Section.trailers) = false := by
          decide
        simp only [hv, hsite, Id.run, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ht, hcl]
        simp only [sems] at hs
        simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        trivial
      | some d =>
        obtain ⟨n, hcl, hdn⟩ : ∃ n, Http2Spec.Interface.contentLength
            (Http2EngineClassify.fieldsOf o l) = some n ∧ DeclaredIs d n := by
          revert hri
          cases Http2Spec.Interface.contentLength (Http2EngineClassify.fieldsOf o l) with
          | none => simp [LengthIs]
          | some n => intro h; exact ⟨n, rfl, h⟩
        obtain ⟨r, hr, hri'⟩ := response_spec o l d
        simp only [hr, bind_ok]
        refine ⟨r, rfl, ?_⟩
        rw [classify_response c sending id promise _ n hv hsite (by simpa [sems] using hs) hcl]
        by_cases h0 : responseStatus (Http2EngineClassify.fieldsOf o l) = 0
        · simp only [h0, ↓reduceIte] at hri' ⊢
          rw [hri']; trivial
        · simp only [h0, ↓reduceIte] at hri' ⊢
          obtain ⟨v, hv', hvv⟩ := hri'
          rw [hv']
          exact ⟨hvv, hdn⟩
    · simp only [Bool.not_eq_true] at hs
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, rfl, ?_⟩
      rw [classify_malformed_section c sending id promise _ (by rw [hsite]; simpa [sems] using hs)]
      trivial
  · simp only [Bool.not_eq_true] at hv
    simp only [hv, Bool.false_eq_true, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    rw [classify_malformed_fields c sending id promise _ hv]
    trivial

/-- RFC 9113 sections 8.1 and 8.3: on a trailers site the engine
classifies a field list exactly as the spec's `classify`. -/
theorem classify_trailers_spec (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths)
    (scratch : Slice U8) (c : Http2Spec.Connection) (sending : Bool) (id : Nat) (promise : Bool)
    (hsite : Http2Spec.Interface.sectionSite c sending id promise = .trailers)
    (hmax : o.val.length < Usize.max) :
    ∃ r, fictionet_engine_http2.fields.classify o l .Trailers scratch = ok (r, scratch) ∧
      ClassifiedIs r (Http2Spec.Interface.classify c sending id promise
        (Http2EngineClassify.fieldsOf o l)) := by
  unfold fictionet_engine_http2.fields.classify
  rw [all_valid_spec, bind_ok]
  by_cases hv : (Http2EngineClassify.fieldsOf o l).all Http2Spec.Interface.fieldValid = true
  · simp only [hv, ↓reduceIte]
    rw [section_valid_trailers o l hmax hv, bind_ok]
    by_cases hs : HttpSemantics.sectionValid .http2 .trailers (fun _ => false) (fun _ => false)
        (sems o l) = true
    · simp only [hs, ↓reduceIte]
      refine ⟨_, rfl, ?_⟩
      unfold Http2Spec.Interface.classify
      simp only [sems] at hs
      simp only [hv, hsite, hs, Id.run, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        beq_self_eq_true]
      trivial
    · simp only [Bool.not_eq_true] at hs
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, rfl, ?_⟩
      rw [classify_malformed_section c sending id promise _ (by rw [hsite]; simpa [sems] using hs)]
      trivial
  · simp only [Bool.not_eq_true] at hv
    simp only [hv, Bool.false_eq_true, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    rw [classify_malformed_fields c sending id promise _ hv]
    trivial

#print axioms classify_response_spec
#print axioms classify_trailers_spec

end Http2EngineClassifySpec
