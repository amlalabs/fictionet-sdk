import Http2EngineSend
import Http2EngineRoom

/-! # Local HEADERS: the stream read and the list classified

The part of `send::Http2::send_headers` after its budget test, up to
`plan`: the field octets cut to what the lengths cover (`&octets[..end]`),
the stream's record (`lookup_at`, the spec's `Lookup`), the section site
(`send_site`, the spec's `sectionSite c true id false`), and
`fields::classify` into the engine's scratch, which is the spec's
`classify c true id false` of the input's list at every site. The
scratch room, the octet bounds and the scratch bounds `classify` asks for
come from the relation (`scratchRoom`, `outputBytesRoom`) and the budget
test, never from free hypotheses.
-/

open Aeneas Aeneas.Std Result
open Http2EngineView Http2EngineSteps Http2EngineArena Http2EngineStarts Http2EngineSendFields
open Http2EngineFind Http2EngineEdit Http2EngineFail Http2EngineSweep Http2EngineClassifySpec
open Http2EngineTable
open Http2EngineClassify (decode)
open Http2Spec Http2Spec.Interface

namespace Http2EngineSendSite

variable {B : Type} {x : Conn B} {a : Interface.State}

/-! ## The list's octets: what the lengths cover -/

theorem take_min_eq (L : List UInt8) (i j : Nat) (h : min i L.length ≤ j) :
    L.take (min i j) = L.take i := by
  by_cases hij : i ≤ j
  · rw [Nat.min_eq_left hij]
  · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]

/-- `stopOf` from `s` is `s` plus `stopOf` of what is left. -/
theorem stopOf_shift (len : Nat) : ∀ (ls : List (Nat × Nat)) (s : Nat), s ≤ len →
    stopOf len s ls = s + stopOf (len - s) 0 ls
  | [], _, _ => by simp [stopOf]
  | (n, v) :: rest, s, hs => by
    simp only [stopOf, Nat.sub_zero, Nat.zero_add]
    rw [stopOf_shift len rest _ (by omega),
      stopOf_shift (len - s) rest (min n (len - s) + min v (len - s - min n (len - s))) (by omega)]
    have e : len - (s + min n (len - s)) = len - s - min n (len - s) := by omega
    rw [e]
    have e2 : len - (s + min n (len - s) + min v (len - s - min n (len - s))) =
        len - s - (min n (len - s) + min v (len - s - min n (len - s))) := by omega
    rw [e2]
    omega

/-- `decode` reads no octet past where the list stops. -/
theorem decode_take : ∀ (ls : List (Nat × Nat)) (L : List UInt8) (k : Nat),
    stopOf L.length 0 ls ≤ k → decode (L.take k) ls = decode L ls
  | [], _, _, _ => rfl
  | (n, v) :: rest, L, k, hk => by
    simp only [stopOf, Nat.sub_zero, Nat.zero_add] at hk
    have hs := stopOf_shift L.length rest (min n L.length + min v (L.length - min n L.length))
      (by omega)
    rw [hs] at hk
    simp only [decode]
    have h1 : (L.take k).take n = L.take n := by
      rw [List.take_take]; exact take_min_eq L n k (by omega)
    have h2 : ((L.take k).drop n).take v = (L.drop n).take v := by
      rw [List.drop_take, List.take_take]
      exact take_min_eq (L.drop n) v (k - n) (by simp; omega)
    have h3 : ((L.take k).drop n).drop v = ((L.drop n).drop v).take (k - (n + v)) := by
      rw [List.drop_drop, List.drop_take, List.drop_drop]
    rw [h1, h2, h3, decode_take rest ((L.drop n).drop v) (k - (n + v)) (by
      simp only [List.length_drop]
      by_cases hn : n + v ≤ L.length
      · have e1 : min n L.length = n := by omega
        have e2 : min v (L.length - n) = v := by omega
        rw [e1, e2] at hk
        have e3 : L.length - n - v = L.length - (n + v) := by omega
        rw [e3]; omega
      · have e3 : L.length - n - v = 0 := by omega
        rw [e3]
        have := stopOf_le 0 rest 0 le_rfl
        omega)]

/-- The list of the octets cut at its end is the input's list. -/
theorem fieldsOf_cut (o o1 : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths) (e : Nat)
    (he : stopOf o.val.length 0 (l.val.map pairOf) ≤ e) (h1 : o1.val = o.val.take e) :
    Http2EngineClassify.fieldsOf o1 l = Http2EngineClassify.fieldsOf o l := by
  unfold Http2EngineClassify.fieldsOf
  rw [h1, List.map_take]
  exact decode_take _ _ _ (by rw [List.length_map]; exact he)

/-! ## The stream's record -/

theorem stream_new : ∃ r, fictionet_engine_http2.streams.Stream.new = ok r ∧ stream r = {} :=
  ⟨_, rfl, by
    have hw : fictionet_engine_http2.streams.INITIAL_WINDOW = 65535#i64 := by
      unfold fictionet_engine_http2.streams.INITIAL_WINDOW; rfl
    simp only [stream, state, phase, Http2EngineView.optional, hw]
    rfl⟩

/-- `Lookup` of a stored record (`get`), through the high-water marks. -/
theorem lookup_of_get (bytes : B → List UInt8) (h : Represents bytes x a) (id : Nat)
    (r0 : RecordOf) (hget : a.engine.streams id = stream r0) :
    Lookup a.engine id = stream (lookupR (highOf x id) id r0) := by
  rw [lookupR_stream]
  unfold Lookup highOf
  rw [hget, local_eq h, h.localHigh, h.remoteHigh]

theorem lookup_at_eq (bytes : B → List UInt8) (h : Represents bytes x a) (id : U32)
    (p : fictionet_engine_http2.streams.Place) (r0 : RecordOf)
    (hs : fictionet_engine_http2.streams.Streams.stored x.streams p = ok r0) :
    fictionet_engine_http2.Http2.lookup_at x p id = ok (lookupR (highOf x id.val) id.val r0) := by
  unfold fictionet_engine_http2.Http2.lookup_at
  obtain ⟨hi, hhi, hhiv⟩ := high_spec bytes h id
  simp only [hs, idle_spec, hhi, bind_ok]
  unfold lookupR
  by_cases c : idleS r0.state = true ∧ id.val ≤ highOf x id.val
  · have hle : id ≤ hi := (UScalar.le_equiv _ _).mpr (by rw [hhiv]; exact c.2)
    simp [c.1, hle, c]
  · have : (idleS r0.state && decide (id ≤ hi)) = false := by
      cases e : idleS r0.state
      · rfl
      · have : ¬ id ≤ hi := fun q => c ⟨e, by rw [← hhiv]; exact (UScalar.le_equiv _ _).mp q⟩
        simp [this]
    simp only [this, Bool.false_eq_true, ↓reduceIte, c]

/-- RFC 9113 section 5.1.1 (`Lookup`): at the place `find` gives, the
engine reads the spec's record of `id`. -/
theorem lookup_at_spec (bytes : B → List UInt8) (h : Represents bytes x a) (id : U32)
    (p : fictionet_engine_http2.streams.Place) (hf : Found x.streams id.val p) :
    ∃ r, fictionet_engine_http2.Http2.lookup_at x p id = ok r ∧
      stream r = Lookup a.engine id.val := by
  cases p with
  | At pos =>
    obtain ⟨s, pre, post, -, -, hm, hos, hid, hslot⟩ := split_at x.streams h.slots pos id.val hf
    have hlen := order_mem_lt x.streams h.slots s hm
    have hs : s.val < x.streams.records.val.length := by rw [h.slots.records]; exact hlen
    have hat : pos.val < x.streams.order.val.length := (List.getElem?_eq_some_iff.mp hos).1
    have hget : x.streams.order.val[pos.val] = s := (List.getElem?_eq_some_iff.mp hos).2
    have hst : fictionet_engine_http2.streams.Streams.stored x.streams (.At pos) =
        ok x.streams.records.val[s.val] := by
      unfold fictionet_engine_http2.streams.Streams.stored
      simp only [index_ok _ _ hat, bind_ok, hget]; exact index_ok _ _ hs
    refine ⟨_, lookup_at_eq bytes h id _ _ hst, ?_⟩
    rw [lookup_of_get bytes h id.val x.streams.records.val[s.val] (by
      rw [h.records.2, hslot]; simp [recordOf_at _ _ hs])]
  | Before q =>
    obtain ⟨r0, hr0, hr0s⟩ := stream_new
    have hst : fictionet_engine_http2.streams.Streams.stored x.streams (.Before q) = ok r0 := by
      unfold fictionet_engine_http2.streams.Streams.stored; exact hr0
    refine ⟨_, lookup_at_eq bytes h id _ _ hst, ?_⟩
    rw [lookup_of_get bytes h id.val r0 (by
      rw [h.records.2, before_none x.streams h.slots id.val q hf, hr0s]; rfl)]

/-! ## The section site -/

/-- The spec's section of an engine site. -/
def siteOf : fictionet_engine_http2.fields.Site → HttpSemantics.Section
  | .Request => .request
  | .Response => .response
  | .Trailers => .trailers

/-- RFC 9113 section 8.1 (`sectionSite c true id false`): a list sent on
a stream whose record is `r` is trailers past the initial phase, else a
request from a client and a response from a server. -/
theorem send_site_spec (bytes : B → List UInt8) (h : Represents bytes x a) (id : Nat)
    (r : RecordOf) (hr : stream r = Lookup a.engine id) :
    ∃ site, fictionet_engine_http2.send.Http2.send_site x r.send_phase = ok site ∧
      siteOf site = sectionSite a.engine true id false := by
  have hp : (Lookup a.engine id).sendPhase = phase r.send_phase := by rw [← hr]; rfl
  unfold fictionet_engine_http2.send.Http2.send_site sectionSite
  simp only [hp, h.role, role_server_spec]
  cases e : r.send_phase <;> cases hrole : x.role <;>
    simp [fictionet_engine_http2.streams.Phase.initial, siteOf, phase, Http2EngineView.role]

/-! ## The list classified into the engine's scratch -/

/-- RFC 9113 sections 8.1, 8.2 and 8.3: at the site of a sent list, the
engine classifies octets within the output budget exactly as the spec's
`classify c true id false`, in its own scratch, whose length it keeps.
The room the request site needs is the scratch `new` allocates
(`scratchRoom`); the octet bound is the budget test's. -/
theorem classify_send_spec (bytes : B → List UInt8) (h : Represents bytes x a) (o : Slice U8)
    (l : Slice fictionet_engine_http2.FieldLengths) (ho : o.val.length ≤ x.limits.output_bytes.val)
    (id : Nat) (site : fictionet_engine_http2.fields.Site)
    (hsite : siteOf site = sectionSite a.engine true id false) :
    ∃ cl s', fictionet_engine_http2.fields.classify o l site x.scratch.slice = ok (cl, s') ∧
      ClassifiedIs cl (classify a.engine true id false (Http2EngineClassify.fieldsOf o l)) ∧
      s'.val.length = x.scratch.val.length := by
  have hob := h.outputBytesRoom
  have hsr := h.scratchRoom
  have hmax := usize_max_ge
  have hsl : x.scratch.slice.val.length = x.scratch.val.length := rfl
  cases site with
  | Request =>
    obtain ⟨cl, s', hc, hcl, hl⟩ := Http2EngineRoom.classify_request_sized o l x.scratch.slice
      a.engine true id false hsite.symm (by omega) (by rw [hsl]; omega) (by rw [hsl]; omega)
    exact ⟨cl, s', hc, hcl, hl.trans hsl⟩
  | Response =>
    obtain ⟨cl, hc, hcl⟩ := classify_response_spec o l x.scratch.slice a.engine true id false
      hsite.symm (by omega)
    exact ⟨cl, _, hc, hcl, hsl⟩
  | Trailers =>
    obtain ⟨cl, hc, hcl⟩ := classify_trailers_spec o l x.scratch.slice a.engine true id false
      hsite.symm (by omega)
    exact ⟨cl, _, hc, hcl, hsl⟩

/-- The relation holds of the engine with its scratch replaced by one of
the same length: no other part of the relation reads scratch. -/
theorem represents_scratch (bytes : B → List UInt8) (h : Represents bytes x a)
    (v : alloc.vec.Vec U8) (hv : v.val.length = x.scratch.val.length) :
    Represents bytes { x with scratch := v } a :=
  { h with scratchRoom := hv.trans h.scratchRoom }

#print axioms decode_take
#print axioms fieldsOf_cut
#print axioms lookup_at_spec
#print axioms send_site_spec
#print axioms classify_send_spec
#print axioms represents_scratch
end Http2EngineSendSite
