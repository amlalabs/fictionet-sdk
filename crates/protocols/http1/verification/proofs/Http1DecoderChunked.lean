import Http1DecoderChunks
import Http1TrailerRef

/-! # A chunked body over every cut of the stream, given its trailer section

`Http1DecoderChunks` takes the decoder through the chunks one move at a time.
This file puts the moves together into calls and runs, for any account of the
trailer section that keeps its own octets in step with the reference
(`TrailerPart`): what the decoder holds in the trailer section (`At`), that
the reference has not ended the body there (`more`), and that a move in it
returns as the reference says (`move`).

`chunked_runs`: from the state `enter` leaves after a chunked head, over the
octets `t` after the head cut into segments anyhow, a run exists, and every
run is one of three: it does not stop, has taken all of `t`, and the
reference (`chunkedRun`) reads `t` as a body that can still end, with the
content reported; or it stops with `EndBody` where the trailer section says
the body ended (`Done`); or it stops with `BrokenBody e`, or for a client with
no event, at an octet `z` of `t` before which the reference reads a body that
can still end and at which it reads a broken body, with the content reported
and the error `e` (for a client giving up: over its limits). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1
open Http1ChunkLine (specByte specBytes)
open Http1BridgeDecoder (Decoder Step)
open Http1Spec Http1Spec.Ref Http1Spec.Ref.ChunkedFacts
open Http1DecoderRun Http1DecoderChunks

namespace Http1DecoderChunked

set_option autoImplicit false

variable {HEAD LINES : Usize} (b : BodyLimits) (d0 : Decoder HEAD LINES)

/-- What the trailer section owes the chunks. `At d T`: the decoder holds the
trailer octets `T`. `Done`: what a call that ends the body says. -/
structure TrailerPart where
  At : Decoder HEAD LINES → List U8 → Prop
  Done : List U8 → List U8 → List U8 → Step → Decoder HEAD LINES → Prop
  start : ∀ d, Same d0 d → TrailerStart d → At d []
  more : ∀ d T, Same d0 d → At d T → ∀ c, trailerRun d0.server b c (specBytes T) = .more c
  move : ∀ d T P C (x : Slice U8) (out : Step), Same d0 d → d.state = .Trailers → At d T →
    out.consumed.val ≤ x.length → out.event = none →
    out.stop = none →
    (∀ y, fr (some b) [] (specBytes (P ++ x.val.take out.consumed.val) ++ y) =
      .trailer (specBytes C) (specBytes T ++ y)) →
    ∃ d1 o1, http1.decoder.Decoder.advance d x out = ok (false, d1, o1) ∧ Same d d1 ∧ Within x o1 ∧
      (stopped o1 = true → StopOk b d0.server Done P C x.val o1 d1) ∧
      (stopped o1 = false → o1.event = none ∧ took o1 = x.length ∧ d1.state = .Trailers ∧
        ∃ T', At d1 T' ∧ ∀ y, fr (some b) [] (specBytes (P ++ x.val) ++ y) =
          .trailer (specBytes C) (specBytes T' ++ y))

variable (TP : TrailerPart b d0)

/-- Where the decoder is in a chunked body, after the octets `P` of it with
the content `C` reported: in the chunks, or in the trailer section. -/
def ChInv (d : Decoder HEAD LINES) (_owed : Bool) (P C : List U8) : Prop :=
  Same d0 d ∧
    ((∃ C0 R, (∀ y, fr (some b) [] (specBytes P ++ y) = fr (some b) (specBytes C0) (specBytes R ++ y)) ∧
        FrameAt b d R C0 C) ∨
      (d.state = .Trailers ∧ ∃ T, (∀ y, fr (some b) [] (specBytes P ++ y) =
        .trailer (specBytes C) (specBytes T ++ y)) ∧ TP.At d T))

/-- Within a call: the answer so far has no event and no stop. -/
def Mid (P C : List U8) (x : Slice U8) (d : Decoder HEAD LINES) (out : Step) : Prop :=
  out.consumed.val ≤ x.length ∧ out.event = none ∧ out.stop = none ∧
    ChInv b d0 TP d true (P ++ x.val.take out.consumed.val) C

theorem chunked_bounded (d : Decoder HEAD LINES) (owed : Bool) (P C : List U8) (x : Slice U8)
    (hI : ChInv b d0 TP d owed P C) :
    ∃ o d1, http1.decoder.Decoder.step d x = ok (o, d1) ∧
      Within x o ∧ Post (ChInv b d0 TP) (StopOk b d0.server TP.Done) P C x o d1 := by
  refine step_ok x (Mid b d0 TP P C x)
    (fun d1 o => Within x o ∧ Post (ChInv b d0 TP) (StopOk b d0.server TP.Done) P C x o d1) ?_
    (fun _ _ h => h.1) d ⟨by simp, rfl, rfl, ?_⟩
  · rintro d out ⟨hk, hev, hstop, hS, hI⟩
    rcases hI with ⟨C0, R, hfr, hF⟩ | ⟨hs, T, hfr, hT⟩
    · obtain ⟨g, d1, o1, ha, hS1, hg1, hg2⟩ := frame_adv b d0.server TP.Done P C x d out C0 R
        hk hev hstop hS.2.1 (by simpa using hfr) hF
      refine ⟨g, d1, o1, ha, fun hg => ?_, fun hg => ?_⟩
      · obtain ⟨hlt, hle, hev1, hstop1, hnext⟩ := hg1 hg
        refine ⟨⟨hle, hev1, hstop1, hS.trans hS1, ?_⟩, hlt⟩
        rcases hnext with ⟨C0', R', hfr', hF'⟩ | ⟨hstart, hfr'⟩
        · exact Or.inl ⟨C0', R', by simpa using hfr', hF'⟩
        · exact Or.inr ⟨hstart.1, [], by simpa using hfr', TP.start d1 (hS.trans hS1) hstart⟩
      · obtain ⟨bound, hst, hns⟩ := hg2 hg
        refine ⟨bound, hst, fun h => ?_⟩
        obtain ⟨hle, ⟨C0', R', hfr', hF'⟩, ha1, ha2⟩ := hns h
        exact ⟨hle, ⟨hS.trans hS1, Or.inl ⟨C0', R', by simpa using hfr', hF'⟩⟩, ha1, ha2⟩
    · obtain ⟨d1, o1, ha, hS1, bound, hst, hns⟩ := TP.move d T P C x out hS hs hT hk hev hstop
        (by simpa using hfr)
      refine ⟨false, d1, o1, ha, nofun, fun _ => ⟨bound, hst, fun h => ?_⟩⟩
      obtain ⟨hev1, htook, hs1, T', hT', hfr'⟩ := hns h
      have hc : contentOf x.val o1 = [] := by simp [contentOf, hev1]
      have hx : x.val.take (took o1) = x.val := by
        rw [htook]; exact List.take_of_length_le (le_refl _)
      refine ⟨by rw [htook], ⟨hS.trans hS1, Or.inr ⟨hs1, T', ?_, hT'⟩⟩, fun ha => ?_, fun _ => htook⟩
      · rw [hx, hc, List.append_nil]
        simpa using hfr'
      · simp [again, hev1] at ha
  · simpa [ChInv] using hI

theorem chunked_call (d : Decoder HEAD LINES) (owed : Bool) (P C : List U8) (x : Slice U8)
    (hI : ChInv b d0 TP d owed P C) :
    ∃ o d1, http1.decoder.Decoder.step d x = ok (o, d1) ∧
      Post (ChInv b d0 TP) (StopOk b d0.server TP.Done) P C x o d1 := by
  obtain ⟨o, d1, run, _, post⟩ := chunked_bounded b d0 TP d owed P C x hI
  exact ⟨o, d1, run, post⟩

/-- `Settles` against the whole stream. -/
theorem settles_whole {server : Bool} {P x y C : List U8} {e : RequestError}
    (h : Settles b server P x C e) : Settles b server [] (P ++ x ++ y) C e := by
  obtain ⟨q, z, y', hx, h1, h2⟩ := h
  exact ⟨q, z, y' ++ y, by rw [List.nil_append, hx]; simp, h1, h2⟩

theorem start_chunked (d : Decoder HEAD LINES) (TP : TrailerPart b d) (hs : d.state = .ChunkSize)
    (hline : http1.chunk_line.ChunkLine.new d.budget false = ok d.line)
    (hb : b.maxContent = d.budget.val) (owed : Bool) : ChInv b d TP d owed [] [] := by
  obtain ⟨st, hst, hrel⟩ := Http1ChunkLine.new_spec strictChoices d.budget false rfl
  rw [hline] at hst
  have hl : d.line = st := by simpa using hst
  exact ⟨Same.refl d, Or.inl ⟨[], [], fun y => rfl,
    Or.inl ⟨hs, rfl, by simp [hb], _, _, _, by rw [hl]; exact hrel,
      Http1ChunkLineFacts.inv_init strictChoices⟩⟩⟩

/-- The runs of a chunked body, from the state `enter` leaves after a chunked
head (a fresh chunk-size line reader against the budget, the content limit
`b.maxContent`), over the octets after the head cut into segments anyhow. -/
theorem chunked_runs (d : Decoder HEAD LINES) (TP : TrailerPart b d) (hs : d.state = .ChunkSize)
    (hline : http1.chunk_line.ChunkLine.new d.budget false = ok d.line)
    (hb : b.maxContent = d.budget.val) (owed : Bool) (held : List U8) (segs : List (List U8))
    (hh : held.length < Usize.max) (hsg : ∀ seg ∈ segs, seg.length < Usize.max) :
    (∃ outs d', Runs d owed held segs outs d') ∧
    ∀ outs d', Runs d owed held segs outs d' →
      ((∀ a ∈ outs, a.2.1.stop = none) ∧ Feed.taken took outs = held ++ segs.flatten ∧
        chunkedRun d.server b (specBytes (held ++ segs.flatten)) =
          .more (specBytes (Feed.gathered contentOf outs))) ∨
      (∃ pre x o y, outs = pre ++ [(x, o, d')] ∧
        Feed.taken took pre ++ x ++ y = held ++ segs.flatten ∧ o.stop.isSome = true ∧
        ((∃ e, o.event = some (.BrokenBody e) ∧ Settles b d.server [] (held ++ segs.flatten)
            (Feed.gathered contentOf outs) (Http1Bridge.Head.requestErr e)) ∨
          (d.server = false ∧ o.event = none ∧ ∃ e, (e = .contentTooLarge ∨ e = .trailerTooLarge) ∧
            Settles b d.server [] (held ++ segs.flatten) (Feed.gathered contentOf outs) e) ∨
          TP.Done (Feed.taken took pre) (Feed.gathered contentOf pre) x o d')) := by
  have hI := start_chunked b d TP hs hline hb owed
  have hmx : 4294967295 ≤ Usize.max := by
    rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max_eq, U64.max_eq]
  obtain ⟨hex, hall⟩ := runs_of (ChInv b d TP) (StopOk b d.server TP.Done) Usize.max
    (by omega)
    (fun d' owed P C x hI _ _ => chunked_call b d TP d' owed P C x hI)
    (fun d' owed P C x hI _ => chunked_call b d TP d' owed P C x hI) d owed held segs
    [] [] hI (by omega) (fun g hg => by have := hsg g hg; omega)
  refine ⟨hex, fun outs d' h => ?_⟩
  rcases hall outs d' h with ⟨pre, x, o, y, rfl, _, hQ, ht⟩ | ⟨hns, ⟨hS, hI'⟩, ht⟩
  · simp only [List.nil_append] at hQ
    obtain ⟨hstop, hcase⟩ := hQ
    refine Or.inr ⟨pre, x, o, y, rfl, ht, hstop, ?_⟩
    have hgat : ∀ ev, o.event = some ev → (∀ sp, ev ≠ .Content sp) →
        Feed.gathered contentOf (pre ++ [(x, o, d')]) = Feed.gathered contentOf pre := by
      intro ev hev hnc
      cases ev <;> simp_all [contentOf]
    rcases hcase with ⟨e, hev, hset⟩ | ⟨hsv, hev, e, he, hset⟩ | hdone
    · refine Or.inl ⟨e, hev, ?_⟩
      rw [hgat _ hev (fun _ h => by cases h), ← ht]
      exact settles_whole b hset
    · refine Or.inr (Or.inl ⟨hsv, hev, e, he, ?_⟩)
      have hg : Feed.gathered contentOf (pre ++ [(x, o, d')]) = Feed.gathered contentOf pre := by
        simp [contentOf, hev]
      rw [hg, ← ht]
      exact settles_whole b hset
    · exact Or.inr (Or.inr hdone)
  · simp only [List.nil_append] at hI' ht
    refine Or.inl ⟨fun a ha => by simpa [stopped] using hns a ha, ht, ?_⟩
    rw [← ht, chunkedRun_frame]
    rcases hI' with ⟨C0, R, hfr, hF⟩ | ⟨_, T, hfr, hT⟩
    · have := hfr []
      rw [List.append_nil, List.append_nil, frame_more b hF] at this
      rw [this]
      rfl
    · have := hfr []
      rw [List.append_nil, List.append_nil] at this
      rw [this]
      exact TP.more d' T hS hT _

/-- A stream ruled out at an octet is a broken body for the reference, with the
content before that octet; every prefix that stops before the octet is a body
that can still end. -/
theorem settles_broken {server : Bool} {t C : List U8} {e : RequestError}
    (h : Settles b server [] t C e) :
    (∃ e', chunkedRun server b (specBytes t) = .broken (specBytes C) e') ∧
    ∃ k, k ≤ t.length ∧ chunkedRun server b (specBytes (t.take k)) = .broken (specBytes C) e ∧
      ∀ j < k, ∃ c', chunkedRun server b (specBytes (t.take j)) = .more c' := by
  obtain ⟨q, z, y, ht, ⟨c', hq⟩, hz⟩ := h
  simp only [List.nil_append] at ht
  subst ht
  have e1 : q ++ z :: y = q ++ [z] ++ y := by simp
  refine ⟨?_, q.length + 1, by simp, ?_, fun j hj => ?_⟩
  · rw [e1, sb_append]
    exact Http1Rfc.TrailerRef.chunkedRun_broken_append hz _
  · rw [e1, List.take_left' (by simp)]
    exact hz
  · have hpre : (q ++ z :: y).take j = q.take j := by
      rw [List.take_append_of_le_length (by omega)]
    rw [hpre]
    have hq' : chunkedRun server b (specBytes (q.take j) ++ specBytes (q.drop j)) = .more c' := by
      rw [← sb_append, List.take_append_drop]; exact hq
    exact Http1Rfc.TrailerRef.chunkedRun_more_prefix hq'

end Http1DecoderChunked
