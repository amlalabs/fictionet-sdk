import Http2EngineKey

/-! # `fields::classify` against the spec's `classify`, by site

The spec's `Interface.classify` (RFC 9113 sections 8.1.1, 8.2 and 8.3)
classifies a field list at the site `sectionSite` gives. The engine's
`fields::classify` takes that site as a `Site`. `ClassifiedIs` says when an
engine answer is the spec's: the same constructor, the same status, and a
content-length related by `DeclaredIs`.

Proved here for all three sites: `classify_response_spec`,
`classify_trailers_spec` and `classify_request_spec`. On a request site the
engine compares origin keys in caller scratch (`authority_differs_spec`);
`classify_request_spec` takes the scratch that needs as `RequestRoom`, in
spec terms (`keyRoom` of ":authority" and of each Host value under the
scheme). The step that calls `classify` discharges it from the scratch it
allocates at `new`.
-/

open Aeneas Aeneas.Std Result
open Http2EngineView Http2EngineArena Http2EngineClassify Http2EngineLength Http2EngineSection
open Http2EngineOriginSpec Http2EngineKey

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

/-- The spec's `classify` on a request site past its field, section and
content-length tests, with `originKey` compared by its `keyB` half (the
scheme half is the same for both keys). -/
def requestArm (fs : List Http2Spec.Interface.Field) (length : Option Nat) : Http2Spec.Fields :=
  match Http2Spec.Interface.one fs ":method" with
  | none => .malformed
  | some method =>
    if method == Http2Spec.Interface.ascii "CONNECT" then
      .request (method == Http2Spec.Interface.ascii "HEAD") true length
    else match Http2Spec.Interface.one fs ":scheme" with
      | none => .malformed
      | some scheme =>
        if (Http2Spec.Interface.one fs ":authority").any (fun a =>
            (Http2Spec.Interface.values fs "host").any (fun h => keyB scheme a != keyB scheme h)) then
          .malformed
        else .request (method == Http2Spec.Interface.ascii "HEAD") false length

theorem originKey_ne (scheme a h : List UInt8) :
    (Http2Spec.Interface.originKey scheme a != Http2Spec.Interface.originKey scheme h) =
      (keyB scheme a != keyB scheme h) := by
  rw [originKey_eq, originKey_eq]
  simp [bne]

/-- RFC 9113 sections 8.3.1: `classify` on a request site, past the field,
section and content-length tests, is `requestArm`. -/
theorem classify_request (c : Http2Spec.Connection) (sending : Bool) (id : Nat)
    (promise : Bool) (fs : List Http2Spec.Interface.Field) (length : Option Nat)
    (hv : fs.all Http2Spec.Interface.fieldValid = true)
    (hsite : Http2Spec.Interface.sectionSite c sending id promise = .request)
    (hs : HttpSemantics.sectionValid .http2 .request (fun _ => false) (fun _ => false)
        (fs.map Http2Spec.Interface.semanticField) = true)
    (hl : Http2Spec.Interface.contentLength fs = some length) :
    Http2Spec.Interface.classify c sending id promise fs = requestArm fs length := by
  have ht : (HttpSemantics.Section.request == HttpSemantics.Section.trailers) = false := by
    decide
  unfold Http2Spec.Interface.classify requestArm
  simp only [hv, hsite, hs, hl, ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Id.run,
    beq_self_eq_true, originKey_ne]
  cases hm : Http2Spec.Interface.one fs ":method" with
  | none => rfl
  | some m =>
    by_cases hc : (m == Http2Spec.Interface.ascii "CONNECT") = true
    · simp [hc]; rfl
    · cases hsc : Http2Spec.Interface.one fs ":scheme" with
      | none => simp [hc]; rfl
      | some sc =>
        by_cases ha : ((Http2Spec.Interface.one fs ":authority").any (fun a =>
            (Http2Spec.Interface.values fs "host").any (fun h => keyB sc a != keyB sc h))) = true
        · simp [hc, ha]; rfl
        · simp [hc, ha]; rfl

/-- The scratch the request arm needs (`authority_differs`): an origin key
of ":authority" and, after it, one of any Host value, under the scheme. -/
def RequestRoom (fs : List Http2Spec.Interface.Field) (n : Nat) : Prop :=
  ∀ sc a, Http2Spec.Interface.one fs ":scheme" = some sc →
    Http2Spec.Interface.one fs ":authority" = some a →
    keyRoom sc a ≤ n ∧ ∀ h ∈ Http2Spec.Interface.values fs "host", keyRoom sc a + keyRoom sc h ≤ n

theorem requestArm_none (fs : List Http2Spec.Interface.Field) (n : Option Nat)
    (h : Http2Spec.Interface.one fs ":method" = none) : requestArm fs n = .malformed := by
  unfold requestArm; rw [h]

theorem requestArm_connect (fs : List Http2Spec.Interface.Field) (n : Option Nat) (m : List UInt8)
    (h : Http2Spec.Interface.one fs ":method" = some m)
    (hc : (m == Http2Spec.Interface.ascii "CONNECT") = true) :
    requestArm fs n = .request (m == Http2Spec.Interface.ascii "HEAD") true n := by
  unfold requestArm; rw [h]; simp [hc]

theorem requestArm_noscheme (fs : List Http2Spec.Interface.Field) (n : Option Nat) (m : List UInt8)
    (h : Http2Spec.Interface.one fs ":method" = some m)
    (hc : (m == Http2Spec.Interface.ascii "CONNECT") = false)
    (hs : Http2Spec.Interface.one fs ":scheme" = none) : requestArm fs n = .malformed := by
  unfold requestArm; rw [h, hs]; simp [hc]

theorem requestArm_scheme (fs : List Http2Spec.Interface.Field) (n : Option Nat) (m sc : List UInt8)
    (h : Http2Spec.Interface.one fs ":method" = some m)
    (hc : (m == Http2Spec.Interface.ascii "CONNECT") = false)
    (hs : Http2Spec.Interface.one fs ":scheme" = some sc) :
    requestArm fs n =
      if (Http2Spec.Interface.one fs ":authority").any (fun a =>
          (Http2Spec.Interface.values fs "host").any (fun h => keyB sc a != keyB sc h)) then
        .malformed
      else .request (m == Http2Spec.Interface.ascii "HEAD") false n := by
  unfold requestArm; rw [h, hs]; simp [hc]

/-- The engine's request arm (`fields::request`) is `requestArm`. -/
theorem request_spec (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths)
    (d : fictionet_engine_http2.fields.Declared) (n : Option Nat) (hdn : DeclaredIs d n)
    (scratch : Slice U8) (hsmax : scratch.val.length + 2 ≤ Usize.max)
    (hroom : RequestRoom (Http2EngineClassify.fieldsOf o l) scratch.val.length) :
    ∃ r s', fictionet_engine_http2.fields.request o l d scratch = ok (r, s') ∧
      ClassifiedIs r (requestArm (Http2EngineClassify.fieldsOf o l) n) ∧
      s'.val.length = scratch.val.length := by
  unfold fictionet_engine_http2.fields.request
  obtain ⟨r1, hr1, hf1⟩ := one_spec o l .Method
  have hm := one_some o _ _ r1 hf1
  rw [show wordText .Method = ":method" from rfl] at hm
  simp only [hr1, bind_ok]
  cases r1 with
  | Absent => exact ⟨_, _, rfl, (by rw [requestArm_none _ _ hm]; trivial), rfl⟩
  | Many => exact ⟨_, _, rfl, (by rw [requestArm_none _ _ hm]; trivial), rfl⟩
  | One m0 m1 =>
    obtain ⟨hm01, hm1, _⟩ := hf1
    simp only [foundValue] at hm
    simp only [is_spec o m0 m1 _ hm01 hm1, bind_ok, show wordText .Connect = "CONNECT" from rfl,
      show wordText .Head = "HEAD" from rfl]
    by_cases hc : ((seg o m0.val m1.val).map octet == Http2Spec.Interface.ascii "CONNECT") = true
    · simp only [hc, ↓reduceIte]
      rw [requestArm_connect _ _ _ hm hc]
      exact ⟨_, _, rfl, ⟨rfl, rfl, hdn⟩, rfl⟩
    · simp only [Bool.not_eq_true] at hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨r2, hr2, hf2⟩ := one_spec o l .Scheme
      have hsc := one_some o _ _ r2 hf2
      rw [show wordText .Scheme = ":scheme" from rfl] at hsc
      simp only [hr2, bind_ok]
      cases r2 with
      | Absent => exact ⟨_, _, rfl, (by rw [requestArm_noscheme _ _ _ hm hc hsc]; trivial), rfl⟩
      | Many => exact ⟨_, _, rfl, (by rw [requestArm_noscheme _ _ _ hm hc hsc]; trivial), rfl⟩
      | One s0 s1 =>
        obtain ⟨hs01, hs1, _⟩ := hf2
        simp only [foundValue] at hsc
        rw [requestArm_scheme _ _ _ _ hm hc hsc]
        obtain ⟨b, s', hd, hb, hl⟩ := authority_differs_spec o l s0 s1 hs01 hs1 scratch hsmax
          (fun a ha => hroom _ a hsc ha)
        rw [← hb]
        cases b with
        | true => exact ⟨.Malformed, s', by simp [hd], trivial, hl⟩
        | false =>
          exact ⟨.Request ((seg o m0.val m1.val).map octet == Http2Spec.Interface.ascii "HEAD")
            false d, s', by simp [hd], ⟨rfl, rfl, hdn⟩, hl⟩

/-- RFC 9113 sections 8.1.1, 8.2, 8.3.1 and 8.3.2 with RFC 3986: on a
request site the engine classifies a field list exactly as the spec's
`classify`, given the scratch its origin-key comparison needs
(`RequestRoom`). `hmax`: the octets are under half the largest `usize`
(the IPv6 piece sum of `section_valid`); `hsmax`: so is scratch. -/
theorem classify_request_spec (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths)
    (scratch : Slice U8) (c : Http2Spec.Connection) (sending : Bool) (id : Nat) (promise : Bool)
    (hsite : Http2Spec.Interface.sectionSite c sending id promise = .request)
    (hmax : 2 * o.val.length + 2 ≤ Usize.max) (hsmax : scratch.val.length + 2 ≤ Usize.max)
    (hroom : RequestRoom (Http2EngineClassify.fieldsOf o l) scratch.val.length) :
    ∃ r s', fictionet_engine_http2.fields.classify o l .Request scratch = ok (r, s') ∧
      ClassifiedIs r (Http2Spec.Interface.classify c sending id promise
        (Http2EngineClassify.fieldsOf o l)) ∧ s'.val.length = scratch.val.length := by
  unfold fictionet_engine_http2.fields.classify
  rw [all_valid_spec, bind_ok]
  by_cases hv : (Http2EngineClassify.fieldsOf o l).all Http2Spec.Interface.fieldValid = true
  · simp only [hv, ↓reduceIte]
    rw [Http2EngineUri.section_valid_request_spec o l hmax hv, bind_ok]
    by_cases hs : HttpSemantics.sectionValid .http2 .request (fun _ => false) (fun _ => false)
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
        refine ⟨_, _, rfl, ?_, rfl⟩
        unfold Http2Spec.Interface.classify
        have ht : (HttpSemantics.Section.request == HttpSemantics.Section.trailers) = false := by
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
        obtain ⟨r, s', hr, hri', hl⟩ := request_spec o l d n hdn scratch hsmax hroom
        simp only [hr]
        refine ⟨r, s', rfl, ?_, hl⟩
        rw [classify_request c sending id promise _ n hv hsite (by simpa [sems] using hs) hcl]
        exact hri'
    · simp only [Bool.not_eq_true] at hs
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, _, rfl, ?_, rfl⟩
      rw [classify_malformed_section c sending id promise _ (by rw [hsite]; simpa [sems] using hs)]
      trivial
  · simp only [Bool.not_eq_true] at hv
    simp only [hv, Bool.false_eq_true, ↓reduceIte]
    refine ⟨_, _, rfl, ?_, rfl⟩
    rw [classify_malformed_fields c sending id promise _ hv]
    trivial

#print axioms classify_response_spec
#print axioms classify_trailers_spec
#print axioms classify_request_spec

end Http2EngineClassifySpec
