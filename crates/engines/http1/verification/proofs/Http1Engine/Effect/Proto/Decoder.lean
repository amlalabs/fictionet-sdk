import Http1Engine.Effect.Proto.DecoderHead
import Http1DecoderHeadStep
import Http1DecoderRespStep
import Http1DecoderRequest
import Http1DecoderResponse

/-! # Effect lemmas for `http1.decoder.Decoder`

Metadata preservation, body-state postconditions, head-entry postconditions,
and empty-slice no-op for `Decoder`. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1 Http1Spec
open Http1EngineLengthBody (bind_eq_ok bind_tc_eq_ok itree_bind_eq_ok ok_eq_ok)

namespace Http1EngineRuns

set_option autoImplicit false

section DecoderLemmas

open fictionet_proto_http1

variable {HEAD LINES : Usize}

theorem decoder_request_meta (d d' : http1.decoder.Decoder HEAD LINES)
    (h : http1.decoder.Decoder.impl.request d = ok d') :
    DecoderMeta d d' ∧ d'.state = .Head := by
  unfold http1.decoder.Decoder.impl.request http1.decoder.Decoder.begin at h
  ok_simp h
  obtain ⟨_, -, h⟩ := h
  subst h
  exact ⟨DecoderMeta.of_rfl, rfl⟩

theorem decoder_response_meta (d d' : http1.decoder.Decoder HEAD LINES)
    (a : http1.head.Asked) (h : http1.decoder.Decoder.impl.response d a = ok d') :
    DecoderMeta d d' ∧ d'.state = .Head ∧ d'.asked = a := by
  unfold http1.decoder.Decoder.impl.response http1.decoder.Decoder.begin at h
  ok_simp h
  obtain ⟨_, -, h⟩ := h
  subst h
  exact ⟨DecoderMeta.of_rfl, rfl, rfl⟩

theorem scan_meta (d : http1.decoder.Decoder HEAD LINES) (rest : Slice U8)
    (b : http1.lines.Bounds) {x : http1.lines.Found × Usize}
    {d1 : http1.decoder.Decoder HEAD LINES}
    (h : http1.decoder.Decoder.scan d rest b = ok (x, d1)) : DecoderMeta d d1 := by
  unfold http1.decoder.Decoder.scan at h
  invert h
  all_goals
    simp only [ok_eq_ok, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    exact DecoderMeta.of_rfl

/-- Postcondition of `Decoder::response_done`. -/
structure ResponseDonePost (d d1 : http1.decoder.Decoder HEAD LINES)
    (out o1 : http1.decoder.Step) : Prop where
  dmeta : DecoderMeta d d1
  on_resp : out.event = none → out.stop = none →
    o1.event = some .ResponseHead → KindEnterPost d1.response.kind d1 o1
  rejected_resp_stops : out.event = none → out.stop = none →
    ∀ e, o1.event = some (.RejectedResponse e) → o1.stop ≠ none
  event_cases : out.event = none → out.stop = none → RespDoneEvent o1.event

theorem decoder_response_done_post (d : http1.decoder.Decoder HEAD LINES) (rest : Slice U8)
    (found : http1.lines.Found) (out : http1.decoder.Step)
    {d1 : http1.decoder.Decoder HEAD LINES} {o1 : http1.decoder.Step}
    (h : http1.decoder.Decoder.response_done d rest found out = ok (d1, o1)) :
    ResponseDonePost d d1 out o1 := by
  unfold http1.decoder.Decoder.response_done at h
  cases found with
  | End _ =>
    dsimp only at h
    ok_simp h
    obtain ⟨rest1, -, h⟩ := h
    obtain ⟨s1, -, h⟩ := h
    obtain ⟨b2, -, h⟩ := h
    obtain ⟨b3, h⟩ := h
    obtain ⟨i1, h⟩ := h
    obtain ⟨a, h⟩ := h
    obtain ⟨a1, h⟩ := h
    obtain ⟨cnt, -, h⟩ := h
    obtain ⟨bytes, -, h⟩ := h
    obtain ⟨s2, h⟩ := h
    obtain ⟨to_back, -, h⟩ := h
    obtain ⟨read, h⟩ := h
    obtain ⟨s3, h⟩ := h
    obtain ⟨rh, -, h⟩ := h
    cases read with
    | Ok _ =>
      dsimp only at h
      obtain ⟨hm, hsp⟩ := decoder_enter_raw _ rh.kind _ h
      exact {
        dmeta := {
          server := hm.server, config := hm.config,
          head_bounds := hm.head_bounds, trailer_bounds := hm.trailer_bounds
        }
        on_resp := fun _ hstop _ => by
          have he := hsp hstop
          rw [he.response_eq]; exact he.kind_post
        rejected_resp_stops := fun _ hstop _ h' => by
          have he := hsp hstop
          rw [he.event_eq] at h'; cases h'
        event_cases := fun _ hstop => .responseHead (hsp hstop).event_eq
      }
    | Err err =>
      dsimp only at h
      rw [decoder_stop_eq, ok_eq_ok, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact {
        dmeta := DecoderMeta.of_rfl
        on_resp := fun _ _ h' => by cases h'
        rejected_resp_stops := fun _ _ _ _ => by simp
        event_cases := fun _ _ => .rejectedResponse err rfl
      }
  | _ =>
    rw [decoder_stop_eq, ok_eq_ok, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact {
      dmeta := DecoderMeta.of_rfl
      on_resp := fun _ _ h' => by cases h'
      rejected_resp_stops := fun _ _ _ _ => by simp
      event_cases := fun _ _ => .rejectedResponse _ rfl
    }

theorem response_done_meta (d : http1.decoder.Decoder HEAD LINES) (rest : Slice U8)
    (found : http1.lines.Found) (out : http1.decoder.Step)
    {d1 : http1.decoder.Decoder HEAD LINES} {o1 : http1.decoder.Step}
    (h : http1.decoder.Decoder.response_done d rest found out = ok (d1, o1)) :
    DecoderMeta d d1 :=
  (decoder_response_done_post d rest found out h).dmeta

theorem head_meta (d : http1.decoder.Decoder HEAD LINES) (seg : Slice U8)
    (out : http1.decoder.Step) {g : Bool} {d1 : http1.decoder.Decoder HEAD LINES}
    {o1 : http1.decoder.Step} (h : http1.decoder.Decoder.head d seg out = ok (g, d1, o1)) :
    DecoderMeta d d1 := by
  unfold http1.decoder.Decoder.head at h
  ok_simp h
  obtain ⟨rest, -, h⟩ := h
  obtain ⟨b, -, h⟩ := h
  split at h
  · ok_simp h; obtain ⟨-, rfl, -⟩ := h; exact DecoderMeta.of_rfl
  · ok_simp h
    obtain ⟨found, h⟩ := h
    obtain ⟨taken, h⟩ := h
    obtain ⟨d2, hscan, h⟩ := h
    obtain ⟨d3, hd3, h⟩ := h
    obtain ⟨i, -, h⟩ := h
    obtain ⟨b1, -, h⟩ := h
    have m2 := scan_meta d _ _ hscan
    have m3 : DecoderMeta d d3 := by
      split at hd3 <;>
        (ok_simp hd3; subst hd3
         exact {
           server := m2.server, config := m2.config,
           head_bounds := m2.head_bounds, trailer_bounds := m2.trailer_bounds
         })
    split at h
    · ok_simp h; obtain ⟨-, rfl, -⟩ := h; exact m3
    · split at h
      · ok_simp h
        obtain ⟨d4, h⟩ := h
        obtain ⟨o4, hdone, h⟩ := h
        obtain ⟨-, rfl, -⟩ := h
        exact m3.trans (request_done_meta _ _ _ _ hdone)
      · ok_simp h
        obtain ⟨d4, h⟩ := h
        obtain ⟨o4, hdone, h⟩ := h
        obtain ⟨-, rfl, -⟩ := h
        exact m3.trans (response_done_meta _ _ _ _ hdone)

theorem content_post (d : http1.decoder.Decoder HEAD LINES) (seg : Slice U8)
    (out : http1.decoder.Step) (left : U64) {left' : U64}
    {d1 : http1.decoder.Decoder HEAD LINES} {o1 : http1.decoder.Step}
    (h : http1.decoder.Decoder.content d seg out left = ok (left', d1, o1)) :
    d1 = d ∧ (left' = 0#u64 → left ≠ 0#u64 → o1.event ≠ none) ∧ (out.event = none → out.stop = none →
      o1.event ≠ some .EndBody ∧ (∀ e, o1.event ≠ some (.BrokenBody e)) ∧ o1.stop = none) := by
  unfold http1.decoder.Decoder.content at h
  invert h
  all_goals
    simp only [ok_eq_ok, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, by grind, fun hev hstop => by simp [hev, hstop]⟩

theorem content_meta (d : http1.decoder.Decoder HEAD LINES) (seg : Slice U8)
    (out : http1.decoder.Step) (left : U64) {left' : U64}
    {d1 : http1.decoder.Decoder HEAD LINES} {o1 : http1.decoder.Step}
    (h : http1.decoder.Decoder.content d seg out left = ok (left', d1, o1)) :
    d1 = d :=
  (content_post d seg out left h).1

/-- The last octets of a body with a length come with an event: the reader
steps once more, and the decoder never waits for the stream in `Finish`. -/
def Waits (d : http1.decoder.Decoder HEAD LINES) (st : http1.decoder.Step) : Prop :=
  d.state ≠ .Length 0#u64 ∧ (d.state = .Finish → st.event ≠ none)

theorem Unfinished.waits {d : http1.decoder.Decoder HEAD LINES} (h : Unfinished d)
    (st : http1.decoder.Step) : Waits d st :=
  ⟨h.1, fun done => absurd done h.2⟩

/-- What a body move of `Decoder::advance` keeps: metadata, non-`Head` state,
body events, every `EndBody`/`BrokenBody` stops, unstopped moves stay unstopped,
and on a server an unstopped body never stops without an event. -/
structure BodyAdvOk (d d1 : http1.decoder.Decoder HEAD LINES) (g : Bool)
    (o1 : http1.decoder.Step) : Prop where
  dmeta : DecoderMeta d d1
  not_head : d1.state ≠ .Head
  going : g = true → o1.event = none ∧ o1.stop = none
  body_event : Http1DecoderBody.BodyEvent o1.event
  end_stops : o1.event = some .EndBody → o1.stop ≠ none
  broken_stops : ∀ e, o1.event = some (.BrokenBody e) → o1.stop ≠ none
  unstopped_live : (∀ a, d.state ≠ .Stopped a) → o1.stop = none → ∀ a, d1.state ≠ .Stopped a
  server_stop_event : d.server = true → (∀ a, d.state ≠ .Stopped a) →
    o1.stop ≠ none → o1.event ≠ none
  content_unstopped : ∀ sp, o1.event = some (.Content sp) → o1.stop = none
  stop_state : ∀ a, o1.stop = some a → d1.state = .Stopped a
  none_stop_close : (∀ a, d.state ≠ .Stopped a) → o1.event = none → o1.stop ≠ none →
    o1.stop = some .Close
  waits : Unfinished d → Waits d1 o1

/-- Body-step guarantees on a stopped/finished `Decoder::step` output. -/
structure BodyStepOut (server : Bool) (began : Prop) (d' : http1.decoder.Decoder HEAD LINES)
    (st : http1.decoder.Step) : Prop where
  body_event : Http1DecoderBody.BodyEvent st.event
  end_stops : st.event = some .EndBody → st.stop ≠ none
  broken_stops : ∀ e, st.event = some (.BrokenBody e) → st.stop ≠ none
  unstopped_live : st.stop = none → ∀ a, d'.state ≠ .Stopped a
  server_stop_event : server = true → st.stop ≠ none → st.event ≠ none
  content_unstopped : ∀ sp, st.event = some (.Content sp) → st.stop = none
  stop_state : ∀ a, st.stop = some a → d'.state = .Stopped a
  none_stop_close : st.event = none → st.stop ≠ none → st.stop = some .Close
  waits : began → Waits d' st

/-- Full body-step postcondition of `Decoder::step` outside `Head`. -/
structure BodyStepPost (began : Prop) (d d' : http1.decoder.Decoder HEAD LINES)
    (st : http1.decoder.Step) : Prop where
  not_head : d'.state ≠ .Head
  out : BodyStepOut d.server began d' st

theorem BodyStepOut.of_server_eq {s1 s2 : Bool} {began : Prop} {d' : http1.decoder.Decoder HEAD LINES}
    {st : http1.decoder.Step} (heq : s1 = s2) (h : BodyStepOut s1 began d' st) :
    BodyStepOut s2 began d' st where
  body_event := h.body_event
  end_stops := h.end_stops
  broken_stops := h.broken_stops
  unstopped_live := h.unstopped_live
  server_stop_event := fun hs => h.server_stop_event (heq.trans hs)
  content_unstopped := h.content_unstopped
  stop_state := h.stop_state
  none_stop_close := h.none_stop_close
  waits := h.waits

theorem chunk_size_body (d : http1.decoder.Decoder HEAD LINES) (seg : Slice U8)
    (out : http1.decoder.Step) {g : Bool} {d1 : http1.decoder.Decoder HEAD LINES}
    {o1 : http1.decoder.Step} (hev : out.event = none) (hstop : out.stop = none)
    (hns : d.state ≠ .Head)
    (h : http1.decoder.Decoder.chunk_size d seg out = ok (g, d1, o1)) :
    BodyAdvOk d d1 g o1 := by
  unfold http1.decoder.Decoder.chunk_size at h
  invert h
  all_goals
    simp only [ok_eq_ok, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine { dmeta := DecoderMeta.of_rfl, not_head := ?_, going := ?_, body_event := ?_,
             end_stops := ?_, broken_stops := ?_, unstopped_live := ?_, server_stop_event := ?_,
             content_unstopped := ?_, stop_state := ?_, none_stop_close := ?_, waits := ?_ }
    all_goals simp [Http1DecoderBody.BodyEvent, Unfinished, Waits, *]

theorem chunk_end_body (d : http1.decoder.Decoder HEAD LINES) (seg : Slice U8)
    (out : http1.decoder.Step) (after_cr : Bool) {g : Bool}
    {d1 : http1.decoder.Decoder HEAD LINES} {o1 : http1.decoder.Step}
    (hev : out.event = none) (hstop : out.stop = none) (hns : d.state ≠ .Head)
    (h : http1.decoder.Decoder.chunk_end d seg out after_cr = ok (g, d1, o1)) :
    BodyAdvOk d d1 g o1 := by
  unfold http1.decoder.Decoder.chunk_end at h
  ok_simp h
  obtain ⟨byte, -, h⟩ := h
  split at h
  · rw [ok_eq_ok, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact {
      dmeta := DecoderMeta.of_rfl, not_head := hns, going := by simp,
      body_event := Or.inl hev, end_stops := by simp [hev], broken_stops := by simp [hev],
      unstopped_live := fun hnst _ => hnst, server_stop_event := fun _ _ hs => absurd hstop hs,
      content_unstopped := by simp [hev], stop_state := by simp [hstop], none_stop_close := fun _ _ hs => absurd hstop hs,
      waits := fun fresh => fresh.waits _
    }
  · ok_simp h
    obtain ⟨want, -, h⟩ := h
    obtain ⟨i, -, h⟩ := h
    split at h
    · simp only [decoder_stop_eq, Std.bind_ok, Http1DecoderBody.uncurry_eq,
        ok_eq_ok, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact {
        dmeta := DecoderMeta.of_rfl, not_head := by simp, going := by simp,
        body_event := by simp [Http1DecoderBody.BodyEvent], end_stops := by simp,
        broken_stops := by simp, unstopped_live := by simp, server_stop_event := by simp,
        content_unstopped := by simp, stop_state := by simp, none_stop_close := by simp,
        waits := fun _ => by simp [Waits]
      }
    · ok_simp h
      obtain ⟨i1, -, h⟩ := h
      split at h
      · ok_simp h
        obtain ⟨d2, hcl, h⟩ := h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨cl, rfl⟩ := decoder_chunk_line_post d hcl
        exact {
          dmeta := DecoderMeta.of_rfl, not_head := by simp, going := fun _ => ⟨hev, hstop⟩,
          body_event := Or.inl hev, end_stops := by simp [hev], broken_stops := by simp [hev],
          unstopped_live := fun _ _ _ => by simp, server_stop_event := fun _ _ hs => absurd hstop hs,
          content_unstopped := by simp [hev], stop_state := by simp [hstop], none_stop_close := fun _ _ hs => absurd hstop hs,
          waits := fun _ => by simp [Waits]
        }
      · rw [ok_eq_ok, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact {
          dmeta := DecoderMeta.of_rfl, not_head := by simp, going := fun _ => ⟨hev, hstop⟩,
          body_event := Or.inl hev, end_stops := by simp [hev], broken_stops := by simp [hev],
          unstopped_live := fun _ _ _ => by simp, server_stop_event := fun _ _ hs => absurd hstop hs,
          content_unstopped := by simp [hev], stop_state := by simp [hstop], none_stop_close := fun _ _ hs => absurd hstop hs,
          waits := fun _ => by simp [Waits]
        }

theorem trailers_body (d : http1.decoder.Decoder HEAD LINES) (seg : Slice U8)
    (out : http1.decoder.Step) {g : Bool} {d1 : http1.decoder.Decoder HEAD LINES}
    {o1 : http1.decoder.Step} (hev : out.event = none) (hstop : out.stop = none)
    (hns : d.state ≠ .Head)
    (h : http1.decoder.Decoder.trailers d seg out = ok (g, d1, o1)) :
    BodyAdvOk d d1 g o1 := by
  unfold http1.decoder.Decoder.trailers at h
  ok_simp h
  obtain ⟨rest, -, h⟩ := h
  obtain ⟨b, -, h⟩ := h
  split at h
  · ok_simp h; obtain ⟨rfl, rfl, rfl⟩ := h
    exact {
      dmeta := DecoderMeta.of_rfl, not_head := hns, going := by simp
      body_event := Or.inl hev, end_stops := by simp [hev], broken_stops := by simp [hev]
      unstopped_live := fun hnst _ => hnst, server_stop_event := fun _ _ hs => absurd hstop hs
      content_unstopped := by simp [hev], stop_state := by simp [hstop], none_stop_close := fun _ _ hs => absurd hstop hs
      waits := fun fresh => fresh.waits _
    }
  · ok_simp h
    obtain ⟨found, h⟩ := h
    obtain ⟨taken, h⟩ := h
    obtain ⟨d2, hscan, h⟩ := h
    obtain ⟨d3, hd3, h⟩ := h
    obtain ⟨i, -, h⟩ := h
    obtain ⟨bytes, -, h⟩ := h
    obtain ⟨b1, -, h⟩ := h
    obtain ⟨b2, -, h⟩ := h
    obtain ⟨i1, -, h⟩ := h
    obtain ⟨b3, -, h⟩ := h
    obtain ⟨tc, h⟩ := h
    obtain ⟨flaw, -, h⟩ := h
    obtain ⟨flaw1, -, h⟩ := h
    have m2 := scan_meta d _ _ hscan
    have hs2 : d2.state = d.state := Http1DecoderBody.scan_state _ _ _ hscan
    have m3 : DecoderMeta d d3 ∧ d3.state = d.state := by
      split at hd3 <;>
        (ok_simp hd3; subst hd3
         exact ⟨{
           server := m2.server, config := m2.config,
           head_bounds := m2.head_bounds, trailer_bounds := m2.trailer_bounds
         }, hs2⟩)
    split at h
    · simp only [decoder_stop_eq, Std.bind_ok, Http1DecoderBody.uncurry_eq,
        ok_eq_ok, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine {
        dmeta := {
          server := m3.1.server, config := m3.1.config,
          head_bounds := m3.1.head_bounds, trailer_bounds := m3.1.trailer_bounds
        },
        not_head := ?_, going := ?_, body_event := ?_, end_stops := ?_, broken_stops := ?_,
        unstopped_live := ?_, server_stop_event := ?_, content_unstopped := ?_,
        stop_state := ?_, none_stop_close := ?_, waits := ?_
      }
      all_goals simp [Http1DecoderBody.BodyEvent, Waits]
    · cases found with
      | More =>
        simp only [ok_eq_ok, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact {
          dmeta := {
            server := m3.1.server, config := m3.1.config,
            head_bounds := m3.1.head_bounds, trailer_bounds := m3.1.trailer_bounds
          }
          not_head := by simpa [m3.2] using hns
          going := by simp
          body_event := Or.inl hev
          end_stops := by simp [hev]
          broken_stops := by simp [hev]
          unstopped_live := fun hnst _ => by simpa [m3.2] using hnst
          server_stop_event := fun _ _ hs => absurd hstop hs
          content_unstopped := by simp [hev]
          stop_state := by simp [hstop], none_stop_close := fun _ _ hs => absurd hstop hs
          waits := fun fresh => Unfinished.waits (by simpa [Unfinished, m3.2] using fresh) _
        }
      | End _ =>
        ok_simp h
        obtain ⟨b4, h⟩ := h
        obtain ⟨i2, h⟩ := h
        obtain ⟨a, h⟩ := h
        obtain ⟨a1, h⟩ := h
        obtain ⟨cnt, -, h⟩ := h
        obtain ⟨a2, h⟩ := h
        obtain ⟨sec, -, h⟩ := h
        split at h <;>
          (simp only [decoder_stop_eq,
             Std.bind_ok, Http1DecoderBody.uncurry_eq, ok_eq_ok, Prod.mk.injEq] at h
           obtain ⟨rfl, rfl, rfl⟩ := h
           refine {
             dmeta := {
               server := m3.1.server, config := m3.1.config,
               head_bounds := m3.1.head_bounds, trailer_bounds := m3.1.trailer_bounds
             },
             not_head := ?_, going := ?_, body_event := ?_, end_stops := ?_,
             broken_stops := ?_, unstopped_live := ?_, server_stop_event := ?_,
             content_unstopped := ?_, stop_state := ?_, none_stop_close := ?_, waits := ?_
           }
           all_goals simp [Http1DecoderBody.BodyEvent, Waits])
      | _ =>
        dsimp only at h
        split at h
        · simp only [decoder_stop_eq, Std.bind_ok, Http1DecoderBody.uncurry_eq,
            ok_eq_ok, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          refine {
            dmeta := {
              server := m3.1.server, config := m3.1.config,
              head_bounds := m3.1.head_bounds, trailer_bounds := m3.1.trailer_bounds
            },
            not_head := ?_, going := ?_, body_event := ?_, end_stops := ?_,
            broken_stops := ?_, unstopped_live := ?_, server_stop_event := ?_,
            content_unstopped := ?_, stop_state := ?_, none_stop_close := ?_, waits := ?_
          }
          all_goals simp [Http1DecoderBody.BodyEvent, Waits]
        · rename_i hnsrv
          simp only [http1.decoder.Decoder.give_up, Std.bind_ok, Http1DecoderBody.uncurry_eq,
            ok_eq_ok, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          refine {
            dmeta := {
              server := m3.1.server, config := m3.1.config,
              head_bounds := m3.1.head_bounds, trailer_bounds := m3.1.trailer_bounds
            },
            not_head := ?_, going := ?_, body_event := ?_, end_stops := ?_,
            broken_stops := ?_, unstopped_live := ?_, server_stop_event := ?_,
            content_unstopped := ?_, stop_state := ?_, none_stop_close := ?_, waits := ?_
          }
          all_goals first
            | (intro hds; exact absurd (m3.1.server.trans hds) hnsrv)
            | simp [Http1DecoderBody.BodyEvent, Waits, hev]

theorem advance_meta_body (d : http1.decoder.Decoder HEAD LINES) (seg : Slice U8)
    (out : http1.decoder.Step) {g : Bool} {d1 : http1.decoder.Decoder HEAD LINES}
    {o1 : http1.decoder.Step} (hev : out.event = none) (hstop : out.stop = none)
    (h : http1.decoder.Decoder.advance d seg out = ok (g, d1, o1)) :
    DecoderMeta d d1 ∧ (d.state ≠ .Head → BodyAdvOk d d1 g o1) := by
  unfold http1.decoder.Decoder.advance at h
  split at h
  · exact ⟨head_meta d seg out h, fun hne => absurd ‹d.state = .Head› hne⟩
  · ok_simp h
    obtain ⟨rest, h⟩ := h
    obtain ⟨d2, h⟩ := h
    obtain ⟨o2, hc, h⟩ := h
    have hm := Http1DecoderBody.content_move d seg out _ hev hc
    obtain ⟨rfl, hends, hno_fn⟩ := content_post d seg out _ hc
    have hno := hno_fn hev hstop
    split at h <;>
      (ok_simp h; obtain ⟨rfl, rfl, rfl⟩ := h
       exact ⟨DecoderMeta.of_rfl, fun _ => {
         dmeta := DecoderMeta.of_rfl, not_head := by simp, going := hm.1, body_event := hm.2
         end_stops := fun he => absurd he hno.1, broken_stops := fun e he => absurd he (hno.2.1 e)
         unstopped_live := fun _ _ _ => by simp, server_stop_event := fun _ _ hs => absurd hno.2.2 hs
         content_unstopped := fun _ _ => hno.2.2, stop_state := by simp [hno.2.2], none_stop_close := fun _ _ hs => absurd hno.2.2 hs
         waits := fun fresh => by have more := fresh.1; grind [Waits]
       }⟩)
  · have hb := chunk_size_body d seg out hev hstop (by simp [‹d.state = _›]) h
    exact ⟨hb.dmeta, fun _ => hb⟩
  · ok_simp h
    obtain ⟨rest, h⟩ := h
    obtain ⟨d2, h⟩ := h
    obtain ⟨o2, hc, h⟩ := h
    have hm := Http1DecoderBody.content_move d seg out _ hev hc
    obtain ⟨rfl, hends, hno_fn⟩ := content_post d seg out _ hc
    have hno := hno_fn hev hstop
    split at h <;>
      (ok_simp h; obtain ⟨rfl, rfl, rfl⟩ := h
       exact ⟨DecoderMeta.of_rfl, fun _ => {
         dmeta := DecoderMeta.of_rfl, not_head := by simp, going := hm.1, body_event := hm.2
         end_stops := fun he => absurd he hno.1, broken_stops := fun e he => absurd he (hno.2.1 e)
         unstopped_live := fun _ _ _ => by simp, server_stop_event := fun _ _ hs => absurd hno.2.2 hs
         content_unstopped := fun _ _ => hno.2.2, stop_state := by simp [hno.2.2], none_stop_close := fun _ _ hs => absurd hno.2.2 hs
         waits := fun _ => by simp [Waits]
       }⟩)
  · have hb := chunk_end_body d seg out _ hev hstop (by simp [‹d.state = _›]) h
    exact ⟨hb.dmeta, fun _ => hb⟩
  · have hb := trailers_body d seg out hev hstop (by simp [‹d.state = _›]) h
    exact ⟨hb.dmeta, fun _ => hb⟩
  · ok_simp h
    obtain ⟨rest, h⟩ := h
    obtain ⟨d2, h⟩ := h
    obtain ⟨o2, hc, h⟩ := h
    have hm := Http1DecoderBody.content_move d seg out _ hev hc
    obtain ⟨rfl, hends, hno_fn⟩ := content_post d seg out _ hc
    have hno := hno_fn hev hstop
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨DecoderMeta.of_rfl, fun hns => {
      dmeta := DecoderMeta.of_rfl, not_head := hns, going := hm.1, body_event := hm.2
      end_stops := fun he => absurd he hno.1, broken_stops := fun e he => absurd he (hno.2.1 e)
      unstopped_live := fun hnst _ => hnst, server_stop_event := fun _ _ hs => absurd hno.2.2 hs
      content_unstopped := fun _ _ => hno.2.2, stop_state := by simp [hno.2.2], none_stop_close := fun _ _ hs => absurd hno.2.2 hs
      waits := fun fresh => fresh.waits _
    }⟩
  · simp only [decoder_finish_eq, Std.bind_ok,
      uncurry_apply_pair, ok_eq_ok, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨DecoderMeta.of_rfl, fun _ => {
      dmeta := DecoderMeta.of_rfl, not_head := by simp, going := by simp
      body_event := by simp [Http1DecoderBody.BodyEvent], end_stops := by simp
      broken_stops := by simp, unstopped_live := by simp, server_stop_event := by simp
      content_unstopped := by simp, stop_state := by simp, none_stop_close := by simp
      waits := fun _ => by simp [Waits]
    }⟩
  · rename_i after hst
    simp only [ok_eq_ok, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨DecoderMeta.of_rfl, fun hns => {
      dmeta := DecoderMeta.of_rfl, not_head := hns, going := by simp, body_event := Or.inl hev
      end_stops := by simp [hev], broken_stops := by simp [hev]
      unstopped_live := fun hnst _ => absurd hst (hnst after)
      server_stop_event := fun _ hnst _ => absurd hst (hnst after)
      content_unstopped := by simp [hev]
      stop_state := by simp [hst], none_stop_close := fun hnst _ _ => absurd hst (hnst after)
      waits := fun fresh => fresh.waits _
    }⟩

def StepLoopMetaOnly (loop : http1.decoder.Decoder HEAD LINES → http1.decoder.Step → Bool →
    Result (http1.decoder.Step × http1.decoder.Decoder HEAD LINES)) : Prop :=
  ∀ (d : http1.decoder.Decoder HEAD LINES) (out : http1.decoder.Step) (going : Bool)
    (st : http1.decoder.Step) (d' : http1.decoder.Decoder HEAD LINES),
    loop d out going = ok (st, d') →
    (going = true → out.event = none ∧ out.stop = none) →
    DecoderMeta d d'

theorem step_loop_meta_only (seg : Slice U8) :
    StepLoopMetaOnly (HEAD := HEAD) (LINES := LINES)
      (fun d out going => http1.decoder.Decoder.step_loop d seg out going) := by
  refine http1.decoder.Decoder.step_loop.fixpoint_induct seg (motive := StepLoopMetaOnly) ?_ ?_
  · unfold StepLoopMetaOnly
    repeat' (apply Lean.Order.admissible_pi; intro)
    rename_i d out going st d'
    apply Lean.Order.admissible_apply (x := d)
      (P := fun _ (loop : http1.decoder.Step → Bool →
        Result (http1.decoder.Step × http1.decoder.Decoder HEAD LINES)) =>
        loop out going = ok (st, d') →
        (going = true → out.event = none ∧ out.stop = none) → DecoderMeta d d')
    apply Lean.Order.admissible_apply (x := out)
      (P := fun _ (loop : Bool →
        Result (http1.decoder.Step × http1.decoder.Decoder HEAD LINES)) =>
        loop going = ok (st, d') →
        (going = true → out.event = none ∧ out.stop = none) → DecoderMeta d d')
    apply Lean.Order.admissible_apply (x := going)
      (P := fun _ (call : Result (http1.decoder.Step × http1.decoder.Decoder HEAD LINES)) =>
        call = ok (st, d') →
        (going = true → out.event = none ∧ out.stop = none) → DecoderMeta d d')
    apply Http1DecoderBody.ok_admissible
  · intro loop ih d out going st d' h htrue
    beta_reduce at h
    split at h
    · rename_i hg
      obtain ⟨hev, hstop⟩ := htrue hg
      ok_simp h
      obtain ⟨g, h⟩ := h
      obtain ⟨d1, h⟩ := h
      obtain ⟨o1, ha, h1⟩ := h
      have hm := (advance_meta_body d seg out hev hstop ha).1
      have hg1 := (Http1DecoderBody.advance_ok d seg out hev hstop ha).1
      exact hm.trans (ih d1 o1 g st d' h1 hg1)
    · ok_simp h; obtain ⟨rfl, rfl⟩ := h; exact DecoderMeta.of_rfl

theorem decoder_step_meta (d : http1.decoder.Decoder HEAD LINES) (seg : Slice U8)
    {st : http1.decoder.Step} {d' : http1.decoder.Decoder HEAD LINES}
    (h : http1.decoder.Decoder.step d seg = ok (st, d')) : DecoderMeta d d' :=
  step_loop_meta_only seg d _ true st d' h (fun _ => ⟨rfl, rfl⟩)

def StepLoopBody (loop : http1.decoder.Decoder HEAD LINES → http1.decoder.Step → Bool →
    Result (http1.decoder.Step × http1.decoder.Decoder HEAD LINES)) : Prop :=
  ∀ (d : http1.decoder.Decoder HEAD LINES) (out : http1.decoder.Step) (going : Bool)
    (st : http1.decoder.Step) (d' : http1.decoder.Decoder HEAD LINES) (began : Prop),
    loop d out going = ok (st, d') →
    d.state ≠ .Head →
    (going = true → out.event = none ∧ out.stop = none) →
    (going = false → BodyStepOut d.server began d out) →
    (going = true → ∀ a, d.state ≠ .Stopped a) →
    (going = true → began → Unfinished d) →
    BodyStepPost began d d' st

theorem step_loop_body (seg : Slice U8) :
    StepLoopBody (HEAD := HEAD) (LINES := LINES)
      (fun d out going => http1.decoder.Decoder.step_loop d seg out going) := by
  refine http1.decoder.Decoder.step_loop.fixpoint_induct seg (motive := StepLoopBody) ?_ ?_
  · unfold StepLoopBody
    repeat' (apply Lean.Order.admissible_pi; intro)
    rename_i d out going st d' began
    apply Lean.Order.admissible_apply (x := d)
      (P := fun _ (loop : http1.decoder.Step → Bool →
        Result (http1.decoder.Step × http1.decoder.Decoder HEAD LINES)) =>
        loop out going = ok (st, d') → d.state ≠ .Head →
        (going = true → out.event = none ∧ out.stop = none) →
        (going = false → BodyStepOut d.server began d out) →
        (going = true → ∀ a, d.state ≠ .Stopped a) → (going = true → began → Unfinished d) →
          BodyStepPost began d d' st)
    apply Lean.Order.admissible_apply (x := out)
      (P := fun _ (loop : Bool →
        Result (http1.decoder.Step × http1.decoder.Decoder HEAD LINES)) =>
        loop going = ok (st, d') → d.state ≠ .Head →
        (going = true → out.event = none ∧ out.stop = none) →
        (going = false → BodyStepOut d.server began d out) →
        (going = true → ∀ a, d.state ≠ .Stopped a) → (going = true → began → Unfinished d) →
          BodyStepPost began d d' st)
    apply Lean.Order.admissible_apply (x := going)
      (P := fun _ (call : Result (http1.decoder.Step × http1.decoder.Decoder HEAD LINES)) =>
        call = ok (st, d') → d.state ≠ .Head →
        (going = true → out.event = none ∧ out.stop = none) →
        (going = false → BodyStepOut d.server began d out) →
        (going = true → ∀ a, d.state ≠ .Stopped a) → (going = true → began → Unfinished d) →
          BodyStepPost began d d' st)
    apply Http1DecoderBody.ok_admissible
  · intro loop ih d out going st d' began h hns htrue hfalse hnst fresh
    beta_reduce at h
    split at h
    · rename_i hg
      obtain ⟨hev, hstop⟩ := htrue hg
      have hnst0 := hnst hg
      ok_simp h
      obtain ⟨g, h⟩ := h
      obtain ⟨d1, h⟩ := h
      obtain ⟨o1, ha, h1⟩ := h
      have hba := (advance_meta_body d seg out hev hstop ha).2 hns
      cases g with
      | true =>
        have ho1 := hba.going rfl
        have hih := ih d1 o1 true st d' began h1 hba.not_head (fun _ => ho1) (by simp)
          (fun _ => hba.unstopped_live hnst0 ho1.2)
          (fun _ b => let w := hba.waits (fresh hg b); ⟨w.1, fun done => w.2 done ho1.1⟩)
        exact { not_head := hih.not_head, out := hih.out.of_server_eq hba.dmeta.server }
      | false =>
        have hih := ih d1 o1 false st d' began h1 hba.not_head (by simp)
          (fun _ => {
            body_event := hba.body_event
            end_stops := hba.end_stops
            broken_stops := hba.broken_stops
            unstopped_live := hba.unstopped_live hnst0
            server_stop_event := fun hds1 => hba.server_stop_event (hba.dmeta.server.symm.trans hds1) hnst0
            content_unstopped := hba.content_unstopped
            stop_state := hba.stop_state
            none_stop_close := hba.none_stop_close hnst0
            waits := fun b => hba.waits (fresh hg b)
          }) (by simp) (by simp)
        exact { not_head := hih.not_head, out := hih.out.of_server_eq hba.dmeta.server }
    · rename_i hg
      ok_simp h
      obtain ⟨rfl, rfl⟩ := h
      exact { not_head := hns, out := hfalse (by simpa using hg) }

theorem decoder_step_body (d : http1.decoder.Decoder HEAD LINES) (seg : Slice U8)
    {st : http1.decoder.Step} {d' : http1.decoder.Decoder HEAD LINES}
    (hns : d.state ≠ .Head) (hnst : ∀ a, d.state ≠ .Stopped a)
    (h : http1.decoder.Decoder.step d seg = ok (st, d')) :
    BodyStepPost (Unfinished d) d d' st :=
  step_loop_body seg d _ true st d' _ h hns (fun _ => ⟨rfl, rfl⟩) (by simp) (fun _ => hnst) (fun _ => id)

theorem decoder_step_body_none_stop (d : http1.decoder.Decoder HEAD LINES) (seg : Slice U8)
    {st : http1.decoder.Step} {d' : http1.decoder.Decoder HEAD LINES}
    (hns : d.state ≠ .Head) (hnst : ∀ a, d.state ≠ .Stopped a)
    (h : http1.decoder.Decoder.step d seg = ok (st, d')) :
    st.event = none → st.stop ≠ none → st.stop = some .Close :=
  (decoder_step_body d seg hns hnst h).out.none_stop_close

/-- Postcondition of `Decoder::step` starting in `Head`. -/
structure HeadEnterPost (d d' : http1.decoder.Decoder HEAD LINES)
    (st : http1.decoder.Step) : Prop where
  on_req : st.event = some .RequestHead → KindEnterPost d'.request.kind d' st
  on_resp : st.event = some .ResponseHead → KindEnterPost d'.response.kind d' st
  rejected_head_stops : ∀ e, st.event = some (.RejectedHead e) → st.stop ≠ none
  rejected_resp_stops : ∀ e, st.event = some (.RejectedResponse e) → st.stop ≠ none
  server_event : d.server = true → ReqDoneEvent st.event
  client_event : d.server = false → RespDoneEvent st.event

theorem decoder_step_head_enter (d : http1.decoder.Decoder HEAD LINES) (seg : Slice U8)
    {st : http1.decoder.Step} {d' : http1.decoder.Decoder HEAD LINES}
    (hs : d.state = .Head) (h : http1.decoder.Decoder.step d seg = ok (st, d')) :
    HeadEnterPost d d' st := by
  have hh := Http1Rfc.step_in_head d seg hs h
  unfold http1.decoder.Decoder.head at hh
  ok_simp hh
  obtain ⟨rest, -, hh⟩ := hh
  obtain ⟨b, -, hh⟩ := hh
  split at hh
  · ok_simp hh; obtain ⟨-, rfl, rfl⟩ := hh
    exact {
      on_req := fun h => by cases h
      on_resp := fun h => by cases h
      rejected_head_stops := fun _ h => by cases h
      rejected_resp_stops := fun _ h => by cases h
      server_event := fun _ => .none rfl
      client_event := fun _ => .none rfl
    }
  · ok_simp hh
    obtain ⟨found, hh⟩ := hh
    obtain ⟨taken, hh⟩ := hh
    obtain ⟨d1, hscan, hh⟩ := hh
    obtain ⟨d2, hd2, hh⟩ := hh
    obtain ⟨i, -, hh⟩ := hh
    obtain ⟨b1, -, hh⟩ := hh
    have m1 := scan_meta d _ _ hscan
    have hd2s : d2.server = d.server := by
      split at hd2 <;> (ok_simp hd2; subst hd2; exact m1.server)
    split at hh
    · ok_simp hh; obtain ⟨-, rfl, rfl⟩ := hh
      exact {
        on_req := fun h => by cases h
        on_resp := fun h => by cases h
        rejected_head_stops := fun _ h => by cases h
        rejected_resp_stops := fun _ h => by cases h
        server_event := fun _ => .none rfl
        client_event := fun _ => .none rfl
      }
    · split at hh
      · rename_i hds
        ok_simp hh
        obtain ⟨d3, hh⟩ := hh
        obtain ⟨st1, hrd, hh⟩ := hh
        obtain ⟨-, rfl, rfl⟩ := hh
        have hdt : d.server = true := hd2s ▸ hds
        have hpost := decoder_request_done_post _ _ _ _ hrd
        exact {
          on_req := hpost.on_req rfl rfl
          on_resp := fun h' => by
            cases hpost.event_cases rfl rfl with
            | none h | requestHead h | rejectedHead _ h => rw [h'] at h; cases h
          rejected_head_stops := hpost.rejected_head_stops rfl rfl
          rejected_resp_stops := fun _ h' => by
            cases hpost.event_cases rfl rfl with
            | none h | requestHead h | rejectedHead _ h => rw [h'] at h; cases h
          server_event := fun _ => hpost.event_cases rfl rfl
          client_event := fun hf => by rw [hdt] at hf; cases hf
        }
      · rename_i hds
        ok_simp hh
        obtain ⟨d3, hh⟩ := hh
        obtain ⟨st1, hrd, hh⟩ := hh
        obtain ⟨-, rfl, rfl⟩ := hh
        have hdf : d.server = false := by
          cases e : d.server
          · rfl
          · exact absurd (hd2s.trans e) hds
        have hpost := decoder_response_done_post _ _ _ _ hrd
        exact {
          on_req := fun h' => by
            cases hpost.event_cases rfl rfl with
            | none h | responseHead h | rejectedResponse _ h => rw [h'] at h; cases h
          on_resp := hpost.on_resp rfl rfl
          rejected_head_stops := fun _ h' => by
            cases hpost.event_cases rfl rfl with
            | none h | responseHead h | rejectedResponse _ h => rw [h'] at h; cases h
          rejected_resp_stops := hpost.rejected_resp_stops rfl rfl
          server_event := fun ht => by rw [hdf] at ht; cases ht
          client_event := fun _ => hpost.event_cases rfl rfl
        }

/-- Postcondition of `Decoder::step` on an empty slice in `Head`. -/
structure EmptyHeadPost (d d' : http1.decoder.Decoder HEAD LINES)
    (st : http1.decoder.Step) : Prop where
  consumed : st.consumed = 0#usize
  event : st.event = none
  stop : st.stop = none
  decoder_eq : d' = d

theorem decoder_step_empty_head (d : http1.decoder.Decoder HEAD LINES) (seg : Slice U8)
    {st : http1.decoder.Step} {d' : http1.decoder.Decoder HEAD LINES}
    (hs : d.state = .Head) (he : seg.val = [])
    (h : http1.decoder.Decoder.step d seg = ok (st, d')) :
    EmptyHeadPost d d' st := by
  have hh := Http1Rfc.step_in_head d seg hs h
  unfold http1.decoder.Decoder.head at hh
  obtain ⟨rest, hrest, hrv⟩ := Http1Bridge.tail_spec seg 0#usize
  have hre : rest.val = [] := by rw [hrv, he]; rfl
  have hemp : core.slice.Slice.is_empty rest = ok true := by
    simp [core.slice.Slice.is_empty, hre]
  rw [hrest, Std.bind_ok, hemp, Std.bind_ok] at hh
  simp only [↓reduceIte, ok_eq_ok, Prod.mk.injEq] at hh
  obtain ⟨-, hd, hst⟩ := hh
  exact {
    consumed := by rw [← hst]
    event := by rw [← hst]
    stop := by rw [← hst]
    decoder_eq := hd.symm
  }

end DecoderLemmas

end Http1EngineRuns
