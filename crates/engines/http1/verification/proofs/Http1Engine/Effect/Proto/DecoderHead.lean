module
public import Http1Engine.Effect.Core.Queue
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_chunk_line
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_end
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_enter
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_finish
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_request_done
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_request_head
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_response_head
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_stop
import all FictionetProtoHttp1.Groups.http1_head_request_head
@[expose] public section

/-! # Pure effect lemmas for `Decoder` head, enter, request_done, and end

Single owning effect file for `Decoder.request_head`, `Decoder.response_head`,
`Decoder.stop`, `Decoder.finish`, `Decoder.chunk_line`, `Decoder.enter`,
`head.request_head`, `Decoder.request_done`, and `Decoder.end`. -/

open Aeneas Aeneas.Std Result fictionet_proto_http1
open Http1EngineLengthBody (bind_eq_ok bind_tc_eq_ok itree_bind_eq_ok ok_eq_ok)

namespace Http1EngineRuns

set_option autoImplicit false

section DecoderHeadLemmas

variable {HEAD LINES : Usize}

/-- Fields of `Decoder` that never change after construction. -/
structure DecoderMeta (d d' : http1.decoder.Decoder HEAD LINES) : Prop where
  server : d'.server = d.server
  config : d'.config = d.config
  head_bounds : d'.head_bounds = d.head_bounds
  trailer_bounds : d'.trailer_bounds = d.trailer_bounds

theorem DecoderMeta.refl (d : http1.decoder.Decoder HEAD LINES) : DecoderMeta d d where
  server := rfl
  config := rfl
  head_bounds := rfl
  trailer_bounds := rfl

theorem DecoderMeta.of_rfl {d d' : http1.decoder.Decoder HEAD LINES}
    (h1 : d'.server = d.server := by rfl) (h2 : d'.config = d.config := by rfl)
    (h3 : d'.head_bounds = d.head_bounds := by rfl)
    (h4 : d'.trailer_bounds = d.trailer_bounds := by rfl) : DecoderMeta d d' :=
  { server := h1, config := h2, head_bounds := h3, trailer_bounds := h4 }

theorem DecoderMeta.trans {d1 d2 d3 : http1.decoder.Decoder HEAD LINES}
    (h1 : DecoderMeta d1 d2) (h2 : DecoderMeta d2 d3) : DecoderMeta d1 d3 where
  server := h2.server.trans h1.server
  config := h2.config.trans h1.config
  head_bounds := h2.head_bounds.trans h1.head_bounds
  trailer_bounds := h2.trailer_bounds.trans h1.trailer_bounds

theorem decoder_request_head_eq (d : http1.decoder.Decoder HEAD LINES) :
    http1.decoder.Decoder.request_head d = ok d.request := by rfl

theorem decoder_response_head_eq (d : http1.decoder.Decoder HEAD LINES) :
    http1.decoder.Decoder.response_head d = ok d.response := by rfl

theorem decoder_stop_eq (d : http1.decoder.Decoder HEAD LINES) (out : http1.decoder.Step)
    (ev : http1.decoder.Event) (after : http1.head.After) :
    http1.decoder.Decoder.stop d out ev after =
      ok ({ d with state := .Stopped after }, { out with event := some ev, stop := some after }) :=
  by rfl

theorem decoder_finish_eq (d : http1.decoder.Decoder HEAD LINES) (out : http1.decoder.Step) :
    http1.decoder.Decoder.finish d out =
      ok ({ d with fields := 0#usize, state := .Stopped d.after },
        { out with event := some .EndBody, stop := some d.after }) :=
  by rfl

theorem decoder_chunk_line_post (d : http1.decoder.Decoder HEAD LINES)
    {d' : http1.decoder.Decoder HEAD LINES}
    (h : http1.decoder.Decoder.chunk_line d = ok d') :
    ∃ cl, d' = { d with state := .ChunkSize, line := cl } := by
  unfold http1.decoder.Decoder.chunk_line at h
  ok_simp h
  obtain ⟨cl, -, h⟩ := h
  exact ⟨cl, h.symm⟩

/-- Body kinds that carry no body octets and stop immediately upon head entry. -/
inductive KindNoBody : http1.head.BodyKind → Prop where
  | none : KindNoBody .None
  | tunnel : KindNoBody .Tunnel
  | switched : KindNoBody .Switched
  | zero : KindNoBody (.Length 0#u64)

/-- Body kinds that enter a non-empty body decoding state. -/
inductive KindHasBody : http1.head.BodyKind → Prop where
  | chunked : KindHasBody .Chunked
  | untilClose : KindHasBody .UntilClose
  | length (n : U64) (hne : n ≠ 0#u64) : KindHasBody (.Length n)

/-- Possible decoder events produced by `Decoder.request_done` or server `Head` step. -/
inductive ReqDoneEvent (ev : Option http1.decoder.Event) : Prop where
  | none (h : ev = none)
  | requestHead (h : ev = some .RequestHead)
  | rejectedHead (e : http1.head.RequestError) (h : ev = some (.RejectedHead e))

/-- Possible decoder events produced by `Decoder.response_done` or client `Head` step. -/
inductive RespDoneEvent (ev : Option http1.decoder.Event) : Prop where
  | none (h : ev = none)
  | responseHead (h : ev = some .ResponseHead)
  | rejectedResponse (e : Option http1.head.FramingError) (h : ev = some (.RejectedResponse e))

/-- Possible decoder events produced by `Decoder.end`. -/
inductive EndEvent (ev : Option http1.decoder.Event) : Prop where
  | none (h : ev = none)
  | endBody (h : ev = some .EndBody)
  | rejectedHead (e : http1.head.RequestError) (h : ev = some (.RejectedHead e))

/-- The decoder reads a body and has not come to its last octet. -/
def Unfinished (d : http1.decoder.Decoder HEAD LINES) : Prop :=
  d.state ≠ .Length 0#u64 ∧ d.state ≠ .Finish

/-- How a body kind determines stopping vs continuing when entering body decoding. -/
structure KindEnterPost (kind : http1.head.BodyKind)
    (d' : http1.decoder.Decoder HEAD LINES) (st : http1.decoder.Step) : Prop where
  no_body_stops : KindNoBody kind → st.stop ≠ none
  has_body_runs : KindHasBody kind →
    st.stop = none ∧ d'.state ≠ .Head ∧ ∀ a, d'.state ≠ .Stopped a
  has_body_waits : KindHasBody kind → Unfinished d'

/-- Postcondition of `Decoder::enter`. -/
structure EnterPost (d d' : http1.decoder.Decoder HEAD LINES)
    (kind : http1.head.BodyKind) (out st : http1.decoder.Step) : Prop where
  request_eq : d'.request = d.request
  response_eq : d'.response = d.response
  event_eq : st.event = out.event
  kind_post : KindEnterPost kind d' st

theorem decoder_enter_raw (d : http1.decoder.Decoder HEAD LINES)
    (kind : http1.head.BodyKind) (out : http1.decoder.Step)
    {d' : http1.decoder.Decoder HEAD LINES} {st : http1.decoder.Step}
    (h : http1.decoder.Decoder.enter d kind out = ok (d', st)) :
    DecoderMeta d d' ∧ (out.stop = none → EnterPost d d' kind out st) := by
  unfold http1.decoder.Decoder.enter at h
  cases kind with
  | None =>
    ok_simp h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨DecoderMeta.of_rfl, fun _ => {
      request_eq := rfl, response_eq := rfl, event_eq := rfl
      kind_post := {
        no_body_stops := fun _ => by simp
        has_body_runs := fun hc => by cases hc
        has_body_waits := fun hc => by cases hc
      }
    }⟩
  | Tunnel =>
    ok_simp h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨DecoderMeta.of_rfl, fun _ => {
      request_eq := rfl, response_eq := rfl, event_eq := rfl
      kind_post := {
        no_body_stops := fun _ => by simp
        has_body_runs := fun hc => by cases hc
        has_body_waits := fun hc => by cases hc
      }
    }⟩
  | Switched =>
    ok_simp h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨DecoderMeta.of_rfl, fun _ => {
      request_eq := rfl, response_eq := rfl, event_eq := rfl
      kind_post := {
        no_body_stops := fun _ => by simp
        has_body_runs := fun hc => by cases hc
        has_body_waits := fun hc => by cases hc
      }
    }⟩
  | Chunked =>
    ok_simp h
    obtain ⟨d1, hcl, h⟩ := h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨cl, rfl⟩ := decoder_chunk_line_post d hcl
    exact ⟨DecoderMeta.of_rfl, fun hstop => {
      request_eq := rfl, response_eq := rfl, event_eq := rfl
      kind_post := {
        no_body_stops := fun hc => by cases hc
        has_body_runs := fun _ => ⟨hstop, by simp, fun _ => by simp⟩
        has_body_waits := fun _ => by simp [Unfinished]
      }
    }⟩
  | UntilClose =>
    ok_simp h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨DecoderMeta.of_rfl, fun hstop => {
      request_eq := rfl, response_eq := rfl, event_eq := rfl
      kind_post := {
        no_body_stops := fun hc => by cases hc
        has_body_runs := fun _ => ⟨hstop, by simp, fun _ => by simp⟩
        has_body_waits := fun _ => by simp [Unfinished]
      }
    }⟩
  | Length n =>
    dsimp only at h
    split at h
    · ok_simp h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨DecoderMeta.of_rfl, fun _ => {
        request_eq := rfl, response_eq := rfl, event_eq := rfl
        kind_post := {
          no_body_stops := fun _ => by simp
          has_body_runs := fun hc => by cases hc with | length _ hne => exact absurd rfl hne
          has_body_waits := fun hc => by cases hc with | length _ hne => exact absurd rfl hne
        }
      }⟩
    · rename_i hne
      ok_simp h; obtain ⟨rfl, rfl⟩ := h
      refine ⟨DecoderMeta.of_rfl, fun hstop => {
        request_eq := rfl, response_eq := rfl, event_eq := rfl
        kind_post := {
          no_body_stops := fun hc => by cases hc; exact absurd rfl hne
          has_body_runs := fun _ => ⟨hstop, by simp, fun _ => by simp⟩
          has_body_waits := fun _ => ⟨fun zero => hne (http1.decoder.State.Length.inj zero), nofun⟩
        }
      }⟩

theorem enter_meta (d : http1.decoder.Decoder HEAD LINES) (k : http1.head.BodyKind)
    (out : http1.decoder.Step) {d1 : http1.decoder.Decoder HEAD LINES}
    {o1 : http1.decoder.Step} (h : http1.decoder.Decoder.enter d k out = ok (d1, o1)) :
    DecoderMeta d d1 :=
  (decoder_enter_raw d k out h).1

theorem decoder_enter_spec (d : http1.decoder.Decoder HEAD LINES)
    (kind : http1.head.BodyKind) (out : http1.decoder.Step)
    {d' : http1.decoder.Decoder HEAD LINES} {st : http1.decoder.Step}
    (hstop : out.stop = none)
    (h : http1.decoder.Decoder.enter d kind out = ok (d', st)) :
    EnterPost d d' kind out st :=
  (decoder_enter_raw d kind out h).2 hstop

/-- A request head cut short by the end of the stream is never a whole head. -/
theorem request_head_cut (bytes : Slice U8) (lines : http1.lines.Scanner)
    (rows : Slice http1.lines.Row) (config : http1.head.Config)
    (read : http1.head.RequestHead)
    {v : http1.head.Verdict} {r : Slice http1.lines.Row} {h : http1.head.RequestHead}
    (e : http1.head.request_head bytes lines rows config .Cut read = ok (v, r, h)) :
    v ≠ .Head := by
  unfold http1.head.request_head at e
  ok_simp e
  obtain ⟨started, -, e⟩ := e
  obtain ⟨base, -, e⟩ := e
  obtain ⟨i, -, e⟩ := e
  obtain ⟨first, -, e⟩ := e
  obtain ⟨line, -, e⟩ := e
  obtain ⟨read1, -, e⟩ := e
  obtain ⟨b, rfl, e⟩ := e
  simp only [Bool.false_eq_true, ↓reduceIte, bind_eq_ok,
    Prod.exists, uncurry_apply_pair, ok_eq_ok, exists_eq_left'] at e
  obtain ⟨sec, e⟩ := e
  obtain ⟨rows1, -, e⟩ := e
  obtain ⟨o, -, e⟩ := e
  split at e
  · ok_simp e
    obtain ⟨b2, rfl, e⟩ := e
    simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok, Prod.mk.injEq] at e
    obtain ⟨rfl, -, -⟩ := e
    simp
  · simp only [ok_eq_ok, Prod.mk.injEq] at e
    obtain ⟨rfl, -, -⟩ := e
    simp

/-- Postcondition of `Decoder::request_done`. -/
structure RequestDonePost (d d1 : http1.decoder.Decoder HEAD LINES)
    (found : http1.lines.Found) (out o1 : http1.decoder.Step) : Prop where
  dmeta : DecoderMeta d d1
  more_no_head : found = .More → out.event = none →
    o1.event = none ∨ ∃ e, o1.event = some (.RejectedHead e)
  on_req : out.event = none → out.stop = none →
    o1.event = some .RequestHead → KindEnterPost d1.request.kind d1 o1
  rejected_head_stops : out.event = none → out.stop = none →
    ∀ e, o1.event = some (.RejectedHead e) → o1.stop ≠ none
  event_cases : out.event = none → out.stop = none → ReqDoneEvent o1.event

theorem decoder_request_done_post (d : http1.decoder.Decoder HEAD LINES) (rest : Slice U8)
    (found : http1.lines.Found) (out : http1.decoder.Step)
    {d1 : http1.decoder.Decoder HEAD LINES} {o1 : http1.decoder.Step}
    (h : http1.decoder.Decoder.request_done d rest found out = ok (d1, o1)) :
    RequestDonePost d d1 found out o1 := by
  unfold http1.decoder.Decoder.request_done at h
  ok_simp h
  obtain ⟨ext, hext, h⟩ := h
  obtain ⟨rh, h⟩ := h
  obtain ⟨a, h⟩ := h
  obtain ⟨verdict, hmid, h⟩ := h
  have hmore : found = .More → verdict ≠ .Head := by
    intro hf
    subst hf
    simp only [ok_eq_ok] at hext
    subst hext
    ok_simp hmid
    obtain ⟨bytes, -, hmid⟩ := hmid
    obtain ⟨sr, hmid⟩ := hmid
    obtain ⟨back, -, hmid⟩ := hmid
    obtain ⟨v, hmid⟩ := hmid
    obtain ⟨a6, hmid⟩ := hmid
    obtain ⟨b2, hv, hq⟩ := hmid
    simp only [Prod.mk.injEq] at hq
    obtain ⟨-, -, rfl⟩ := hq
    exact request_head_cut _ _ _ _ _ hv
  cases verdict with
  | Head =>
    dsimp only at h
    obtain ⟨hm, hsp⟩ := decoder_enter_raw _ rh.kind _ h
    exact {
      dmeta := { server := hm.server, config := hm.config,
                 head_bounds := hm.head_bounds, trailer_bounds := hm.trailer_bounds }
      more_no_head := fun hf _ => absurd rfl (hmore hf)
      on_req := fun _ hstop _ => by
        have he := hsp hstop
        rw [he.request_eq]; exact he.kind_post
      rejected_head_stops := fun _ hstop _ h' => by
        have he := hsp hstop
        rw [he.event_eq] at h'; cases h'
      event_cases := fun _ hstop => .requestHead (hsp hstop).event_eq
    }
  | Rejected err =>
    dsimp only at h
    rw [decoder_stop_eq, ok_eq_ok, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact {
      dmeta := DecoderMeta.of_rfl
      more_no_head := fun _ _ => Or.inr ⟨err, rfl⟩
      on_req := fun _ _ h' => by cases h'
      rejected_head_stops := fun _ _ _ _ => by simp
      event_cases := fun _ _ => .rejectedHead err rfl
    }
  | Unfinished =>
    dsimp only at h
    rw [ok_eq_ok, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact {
      dmeta := DecoderMeta.of_rfl
      more_no_head := fun _ hev => Or.inl hev
      on_req := fun hev _ h' => by simp [hev] at h'
      rejected_head_stops := fun hev _ _ h' => by simp [hev] at h'
      event_cases := fun hev _ => .none hev
    }

theorem request_done_meta (d : http1.decoder.Decoder HEAD LINES) (rest : Slice U8)
    (found : http1.lines.Found) (out : http1.decoder.Step)
    {d1 : http1.decoder.Decoder HEAD LINES} {o1 : http1.decoder.Step}
    (h : http1.decoder.Decoder.request_done d rest found out = ok (d1, o1)) :
    DecoderMeta d d1 :=
  (decoder_request_done_post d rest found out h).dmeta

theorem request_done_more_event (d : http1.decoder.Decoder HEAD LINES)
    (rest : Slice U8) (out : http1.decoder.Step)
    {d1 : http1.decoder.Decoder HEAD LINES} {o1 : http1.decoder.Step}
    (hev : out.event = none)
    (h : http1.decoder.Decoder.request_done d rest .More out = ok (d1, o1)) :
    o1.event = none ∨ ∃ e, o1.event = some (.RejectedHead e) :=
  (decoder_request_done_post d rest .More out h).more_no_head rfl hev

/-- Postcondition of `Decoder::end`. -/
structure EndMetaPost (d d' : http1.decoder.Decoder HEAD LINES)
    (st : http1.decoder.Step) : Prop where
  dmeta : DecoderMeta d d'
  non_head_event : d.state ≠ .Head → st.event = none ∨ st.event = some .EndBody
  silent : d.state ≠ .Head → d.state ≠ .Finish → st.event = none
  client_event : d.server = false → st.event = none ∨ st.event = some .EndBody
  head_event : d.state = .Head → st.event = none ∨ ∃ e, st.event = some (.RejectedHead e)

theorem decoder_end_meta (d : http1.decoder.Decoder HEAD LINES)
    {st : http1.decoder.Step} {d' : http1.decoder.Decoder HEAD LINES}
    (h : http1.decoder.Decoder.end d = ok (st, d')) :
    EndMetaPost d d' st := by
  unfold http1.decoder.Decoder.end at h
  ok_simp h
  obtain ⟨d1, h⟩ := h
  obtain ⟨o1, h1, h⟩ := h
  have hk : EndMetaPost d d1 o1 := by
    split at h1
    · rename_i hhd
      split at h1
      · rename_i hsrv
        ok_simp h1
        obtain ⟨sl, -, h1⟩ := h1
        exact {
          dmeta := request_done_meta _ _ _ _ h1
          non_head_event := fun hn => absurd hhd hn
          silent := fun hn => absurd hhd hn
          client_event := fun hf => by simp [hf] at hsrv
          head_event := fun _ => request_done_more_event _ _ _ rfl h1
        }
      · ok_simp h1; obtain ⟨rfl, rfl⟩ := h1
        exact {
          dmeta := DecoderMeta.of_rfl
          non_head_event := fun _ => Or.inl rfl
          silent := fun _ _ => rfl
          client_event := fun _ => Or.inl rfl
          head_event := fun _ => Or.inl rfl
        }
    all_goals first
      | (simp only [ok_eq_ok, Prod.mk.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
         exact {
           dmeta := DecoderMeta.of_rfl
           non_head_event := fun _ => Or.inl rfl
           silent := fun _ _ => rfl
           client_event := fun _ => Or.inl rfl
           head_event := fun _ => Or.inl rfl
         })
      | (rw [decoder_finish_eq, ok_eq_ok, Prod.mk.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
         exact {
           dmeta := DecoderMeta.of_rfl
           non_head_event := fun _ => Or.inr rfl
           silent := fun _ body => absurd ‹d.state = .Finish› body
           client_event := fun _ => Or.inr rfl
           head_event := fun hh => by rename_i hst; rw [hst] at hh; cases hh
         })
  split at h <;>
    (ok_simp h
     obtain ⟨rfl, rfl⟩ := h
     exact {
       dmeta := { server := hk.dmeta.server, config := hk.dmeta.config,
                  head_bounds := hk.dmeta.head_bounds, trailer_bounds := hk.dmeta.trailer_bounds }
       non_head_event := hk.non_head_event
       silent := hk.silent
       client_event := hk.client_event
       head_event := hk.head_event
     })

/-- The events `end` reports: none, the end of a body, or a refused head. -/
theorem end_event (d : http1.decoder.Decoder HEAD LINES)
    {st : http1.decoder.Step} {d' : http1.decoder.Decoder HEAD LINES}
    (h : http1.decoder.Decoder.end d = ok (st, d')) :
    EndEvent st.event := by
  have hm := decoder_end_meta d h
  by_cases hhd : d.state = .Head
  · rcases hm.head_event hhd with he | ⟨e, he⟩
    · exact .none he
    · exact .rejectedHead e he
  · rcases hm.non_head_event hhd with he | he
    · exact .none he
    · exact .endBody he

end DecoderHeadLemmas

end Http1EngineRuns
