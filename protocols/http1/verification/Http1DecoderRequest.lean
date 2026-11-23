import Http1DecoderHeadScan
import Http1DecoderChunked

/-! # A request over every cut of the stream, read as `readRequest`

The server's decoder after `request()`, fed the octets of a connection in
segments cut anywhere (`Feed.Feeds` of `Decoder::step`, as `rules.rs` calls
it), against `readRequest` of `rfc/http1/Http1Decode.lean` on the whole
stream: the head the strict server accepts, then its body by its framing.

* `step_request_enter`: the call that reports `RequestHead` leaves the
  decoder where `enter` puts it for the head's body kind.
* `Feed.Feeds.split`: a run cut after one of its answers that does not stop
  is a run from the state that answer left, holding what it did not take,
  owing a call when it reported something, over the segments still to come.
* `head_shape`: the answers of a run from a request head, up to the first
  that reports something.
* `length_body`, `until_close_body`, `chunked_body`: the runs of a body from
  where `enter` left the decoder, read as `bodyRun` (`BodyOk`).
* `request_reads`: every run reads as `readRequest` of the whole stream
  (`RequestOk`): no `RequestHead` while no head is accepted; once one is, the
  head as the spec reads it, then the body as `bodyRun` reads it.
* `delivered_iff`, `server_request_of`: with `readRequest_done_iff`, the
  decoder delivers a whole request (`Delivered`) exactly when `RecvRequest`
  receives it and none of the server's optional errors applies.
-/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1
open Http1BridgeDecoder (Decoder Step)

set_option autoImplicit false

namespace Http1DecoderRequest

variable {HEAD LINES : Usize}

/-! ## The call that reports the head -/

/-- Where `enter` leaves the decoder after a head of kind `k`: stopped on the
head's answer when the body has no octets; otherwise in the body's first
state, with no stop. -/
def Entered (k : http1.head.BodyKind) (o : Step) (d : Decoder HEAD LINES) : Prop :=
  match k with
  | .Length n => (n.val = 0 ∧ o.stop = some d.after) ∨ (n.val ≠ 0 ∧ d.state = .Length n ∧ o.stop = none)
  | .Chunked => d.state = .ChunkSize ∧ http1.chunk_line.ChunkLine.new d.budget false = ok d.line ∧
      o.stop = none
  | .UntilClose => d.state = .UntilClose ∧ o.stop = none
  | _ => o.stop = some d.after

theorem enter_entered (d : Decoder HEAD LINES) (kind : http1.head.BodyKind) (out : Step)
    {d1 : Decoder HEAD LINES} {o1 : Step} (hstop : out.stop = none)
    (h : http1.decoder.Decoder.enter d kind out = ok (d1, o1)) :
    d1.request = d.request ∧ d1.config = d.config ∧ d1.server = d.server ∧
      d1.trailer_bounds = d.trailer_bounds ∧ d1.after = d.after ∧ d1.budget = d.budget ∧
      o1.event = out.event ∧ o1.consumed = out.consumed ∧ Entered kind o1 d1 := by
  cases kind <;>
    simp only [http1.decoder.Decoder.enter, http1.decoder.Decoder.chunk_line, Std.bind_assoc,
      Std.bind_ok] at h
  case Length n =>
    split at h
    · simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · rename_i hn
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inr ⟨fun h0 => hn ?_, rfl, hstop⟩⟩
      exact UScalar.eq_of_val_eq (by rw [h0]; rfl)
  case Chunked =>
    rw [Http1DecoderBody.bind_eq_ok] at h
    obtain ⟨cl, hcl, h1⟩ := h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcl, hstop⟩
  case UntilClose =>
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hstop⟩
  all_goals
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `scan` keeps the decoder's configuration, side, bounds and `after`. -/
theorem scan_keeps (d : Decoder HEAD LINES) (rest : Slice U8) (b : http1.lines.Bounds)
    {x : http1.lines.Found × Usize} {d1 : Decoder HEAD LINES}
    (h : http1.decoder.Decoder.scan d rest b = ok (x, d1)) :
    d1.config = d.config ∧ d1.server = d.server ∧ d1.trailer_bounds = d.trailer_bounds ∧
      d1.after = d.after := by
  unfold http1.decoder.Decoder.scan at h
  invert h
  all_goals
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- `request_done` that reports `RequestHead`: the body starts as `enter` says,
with `after` the next request and the whole content budget. -/
theorem request_done_enter (d : Decoder HEAD LINES) (rest : Slice U8) (found : http1.lines.Found)
    (out : Step) {d1 : Decoder HEAD LINES} {o1 : Step} (hev0 : out.event = none)
    (hstop : out.stop = none)
    (h : http1.decoder.Decoder.request_done d rest found out = ok (d1, o1))
    (hev : o1.event = some .RequestHead) :
    d1.config = d.config ∧ d1.server = d.server ∧ d1.trailer_bounds = d.trailer_bounds ∧
      d1.after = .Next ∧ d1.budget = d.config.max_content ∧ o1.consumed = out.consumed ∧
      Entered d1.request.kind o1 d1 := by
  unfold http1.decoder.Decoder.request_done at h
  invert h
  all_goals first
    | (obtain ⟨hreq, hc, hs, ht, ha, hb, -, hcons, hk⟩ :=
         enter_entered _ _ _ (by simpa using hstop) h
       refine ⟨hc, hs, ht, ha, hb, hcons, ?_⟩
       rw [hreq]
       exact hk)
    | (simp only [Result.ok.injEq, Prod.mk.injEq] at h
       obtain ⟨rfl, rfl⟩ := h
       simp [hev0] at hev)

/-- A call of the server's decoder in a head that reports `RequestHead`
leaves it where `enter` puts it for the head's body kind, with the
configuration, side and trailer bounds it had, `after` the next request, and
the whole content budget. -/
theorem step_request_enter (d : Decoder HEAD LINES) (seg : Slice U8) {o : Step}
    {d' : Decoder HEAD LINES} (hs : d.state = .Head) (hsrv : d.server = true)
    (h : http1.decoder.Decoder.step d seg = ok (o, d')) (hev : o.event = some .RequestHead) :
    d'.config = d.config ∧ d'.server = true ∧ d'.trailer_bounds = d.trailer_bounds ∧
      d'.after = .Next ∧ d'.budget = d.config.max_content ∧ Entered d'.request.kind o d' := by
  have hh := Http1Rfc.step_in_head d seg hs h
  unfold http1.decoder.Decoder.head at hh
  rw [Http1DecoderBody.bind_eq_ok] at hh
  obtain ⟨rest, _, h1⟩ := hh
  rw [Http1DecoderBody.bind_eq_ok] at h1
  obtain ⟨b, _, h2⟩ := h1
  split at h2
  · simp only [Result.ok.injEq, Prod.mk.injEq] at h2
    obtain ⟨-, -, rfl⟩ := h2
    simp at hev
  · rw [Http1DecoderBody.bind_eq_ok] at h2
    obtain ⟨⟨⟨found, taken⟩, d2⟩, hscan, h3⟩ := h2
    obtain ⟨k1, k2, k3, -⟩ := scan_keeps _ _ _ hscan
    simp only [uncurry_apply_pair] at h3
    rw [Http1DecoderBody.bind_eq_ok] at h3
    obtain ⟨d3, hd3, h4⟩ := h3
    have hk : d3.config = d.config ∧ d3.server = d.server ∧ d3.trailer_bounds = d.trailer_bounds := by
      split at hd3 <;> (simp only [Result.ok.injEq] at hd3; subst hd3; exact ⟨k1, k2, k3⟩)
    simp only [lift, Std.bind_ok] at h4
    rw [Http1DecoderBody.bind_eq_ok] at h4
    obtain ⟨b1, _, h5⟩ := h4
    split at h5
    · simp only [Result.ok.injEq, Prod.mk.injEq] at h5
      obtain ⟨-, -, rfl⟩ := h5
      simp at hev
    · split at h5
      · rw [Http1DecoderBody.bind_eq_ok] at h5
        obtain ⟨⟨d4, o4⟩, hdone, h6⟩ := h5
        simp only [uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at h6
        obtain ⟨-, rfl, rfl⟩ := h6
        obtain ⟨c1, c2, c3, c4, c5, -, c7⟩ := request_done_enter _ _ _ _ rfl rfl hdone hev
        exact ⟨c1.trans hk.1, by rw [c2, hk.2.1, hsrv], c3.trans hk.2.2, c4,
          by rw [c5, hk.1], c7⟩
      · rename_i hns
        exact absurd (hk.2.1.trans hsrv) hns

/-- `request_done` from a step with no stop out: `RequestHead`, or a stop. -/
theorem request_done_answer (d : Decoder HEAD LINES) (rest : Slice U8) (found : http1.lines.Found)
    (out : Step) {d1 : Decoder HEAD LINES} {o1 : Step}
    (hstop : out.stop = none)
    (h : http1.decoder.Decoder.request_done d rest found out = ok (d1, o1)) :
    o1.event = some .RequestHead ∨ o1.stop ≠ none := by
  unfold http1.decoder.Decoder.request_done at h
  invert h
  all_goals first
    | (obtain ⟨-, -, -, -, -, -, hev1, -, -⟩ := enter_entered _ _ _ (by simpa using hstop) h
       exact Or.inl hev1)
    | (simp only [Result.ok.injEq, Prod.mk.injEq] at h
       obtain ⟨rfl, rfl⟩ := h
       exact Or.inr (by simp))

/-- A call of the server's decoder in a head answers nothing, or `RequestHead`,
or stops. -/
theorem step_head_answer (d : Decoder HEAD LINES) (seg : Slice U8) {o : Step}
    {d' : Decoder HEAD LINES} (hs : d.state = .Head) (hsrv : d.server = true)
    (h : http1.decoder.Decoder.step d seg = ok (o, d')) :
    (o.event = none ∧ o.stop = none) ∨ o.event = some .RequestHead ∨ o.stop ≠ none := by
  have hh := Http1Rfc.step_in_head d seg hs h
  unfold http1.decoder.Decoder.head at hh
  rw [Http1DecoderBody.bind_eq_ok] at hh
  obtain ⟨rest, _, h1⟩ := hh
  rw [Http1DecoderBody.bind_eq_ok] at h1
  obtain ⟨b, _, h2⟩ := h1
  split at h2
  · simp only [Result.ok.injEq, Prod.mk.injEq] at h2
    obtain ⟨-, -, rfl⟩ := h2
    exact Or.inl ⟨rfl, rfl⟩
  · rw [Http1DecoderBody.bind_eq_ok] at h2
    obtain ⟨⟨⟨found, taken⟩, d2⟩, hscan, h3⟩ := h2
    obtain ⟨-, k2, -, -⟩ := scan_keeps _ _ _ hscan
    simp only [uncurry_apply_pair] at h3
    rw [Http1DecoderBody.bind_eq_ok] at h3
    obtain ⟨d3, hd3, h4⟩ := h3
    have hk : d3.server = d.server := by
      split at hd3 <;> (simp only [Result.ok.injEq] at hd3; subst hd3; exact k2)
    simp only [lift, Std.bind_ok] at h4
    rw [Http1DecoderBody.bind_eq_ok] at h4
    obtain ⟨b1, _, h5⟩ := h4
    split at h5
    · simp only [Result.ok.injEq, Prod.mk.injEq] at h5
      obtain ⟨-, -, rfl⟩ := h5
      exact Or.inl ⟨rfl, rfl⟩
    · split at h5
      · rw [Http1DecoderBody.bind_eq_ok] at h5
        obtain ⟨⟨d4, o4⟩, hdone, h6⟩ := h5
        simp only [uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at h6
        obtain ⟨-, rfl, rfl⟩ := h6
        exact Or.inr (request_done_answer _ _ _ _ rfl hdone)
      · rename_i hns
        exact absurd (hk.trans hsrv) hns

/-- `request_done` keeps the configuration, side and trailer bounds. -/
theorem request_done_keeps (d : Decoder HEAD LINES) (rest : Slice U8) (found : http1.lines.Found)
    (out : Step) {d1 : Decoder HEAD LINES} {o1 : Step} (hstop : out.stop = none)
    (h : http1.decoder.Decoder.request_done d rest found out = ok (d1, o1)) :
    d1.config = d.config ∧ d1.server = d.server ∧ d1.trailer_bounds = d.trailer_bounds := by
  unfold http1.decoder.Decoder.request_done at h
  invert h
  all_goals first
    | (simp only [Result.ok.injEq, Prod.mk.injEq] at h
       obtain ⟨h1, -⟩ := h
       subst h1
       exact ⟨rfl, rfl, rfl⟩)
    | (obtain ⟨-, hc, hs, ht, -⟩ := enter_entered _ _ _ (by simpa using hstop) h
       exact ⟨hc, hs, ht⟩)

/-- A call of the server's decoder in a head keeps its configuration, side and
trailer bounds. -/
theorem step_head_keeps (d : Decoder HEAD LINES) (seg : Slice U8) {o : Step}
    {d' : Decoder HEAD LINES} (hs : d.state = .Head)
    (h : http1.decoder.Decoder.step d seg = ok (o, d')) :
    d'.config = d.config ∧ d'.server = d.server ∧ d'.trailer_bounds = d.trailer_bounds := by
  have hh := Http1Rfc.step_in_head d seg hs h
  unfold http1.decoder.Decoder.head at hh
  rw [Http1DecoderBody.bind_eq_ok] at hh
  obtain ⟨rest, _, h1⟩ := hh
  rw [Http1DecoderBody.bind_eq_ok] at h1
  obtain ⟨b, _, h2⟩ := h1
  split at h2
  · simp only [Result.ok.injEq, Prod.mk.injEq] at h2
    obtain ⟨-, rfl, -⟩ := h2
    exact ⟨rfl, rfl, rfl⟩
  · rw [Http1DecoderBody.bind_eq_ok] at h2
    obtain ⟨⟨⟨found, taken⟩, d2⟩, hscan, h3⟩ := h2
    obtain ⟨k1, k2, k3, -⟩ := scan_keeps _ _ _ hscan
    simp only [uncurry_apply_pair] at h3
    rw [Http1DecoderBody.bind_eq_ok] at h3
    obtain ⟨d3, hd3, h4⟩ := h3
    have hk : d3.config = d.config ∧ d3.server = d.server ∧ d3.trailer_bounds = d.trailer_bounds := by
      split at hd3 <;> (simp only [Result.ok.injEq] at hd3; subst hd3; exact ⟨k1, k2, k3⟩)
    simp only [lift, Std.bind_ok] at h4
    rw [Http1DecoderBody.bind_eq_ok] at h4
    obtain ⟨b1, _, h5⟩ := h4
    split at h5
    · simp only [Result.ok.injEq, Prod.mk.injEq] at h5
      obtain ⟨-, rfl, -⟩ := h5
      exact hk
    · split at h5
      · rw [Http1DecoderBody.bind_eq_ok] at h5
        obtain ⟨⟨d4, o4⟩, hdone, h6⟩ := h5
        simp only [uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at h6
        obtain ⟨-, rfl, rfl⟩ := h6
        obtain ⟨c1, c2, c3⟩ := request_done_keeps _ _ _ _ rfl hdone
        exact ⟨c1.trans hk.1, c2.trans hk.2.1, c3.trans hk.2.2⟩
      · rw [Http1DecoderBody.bind_eq_ok] at h5
        obtain ⟨⟨d4, o4⟩, hdone, h6⟩ := h5
        simp only [uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at h6
        obtain ⟨-, rfl, rfl⟩ := h6
        unfold http1.decoder.Decoder.response_done at hdone
        invert hdone
        all_goals first
          | (simp only [Result.ok.injEq, Prod.mk.injEq] at hdone
             obtain ⟨h1, -⟩ := hdone
             subst h1
             exact hk)
          | (obtain ⟨-, hc, hs, ht, -⟩ := enter_entered _ _ _ rfl hdone
             exact ⟨hc.trans hk.1, hs.trans hk.2.1, ht.trans hk.2.2⟩)

end Http1DecoderRequest

/-! ## Cutting a run after an answer -/

namespace Feed

open Aeneas Aeneas.Std Result

variable {S O : Type} {call : S → Slice U8 → Result (O × S)} {took : O → Nat}
  {again stopped : O → Bool}

/-- A run cut after one of its answers: an answer that stops is the last; after
one that does not, the rest of the run is a run from the state it left,
holding what it did not take, owing a call when it asked for one, over a
suffix of the segments; and the octets before it, those it was given, and the
segments after it make up the stream. -/
theorem Feeds.split {s s' : S} {owed : Bool} {held : List U8} {segs : List (List U8)}
    {outs : List (List U8 × O × S)} (h : Feeds call took again stopped s owed held segs outs s') :
    ∀ (pre : List (List U8 × O × S)) (x : List U8) (o : O) (s1 : S) (post : List (List U8 × O × S)),
      outs = pre ++ (x, o, s1) :: post →
      (stopped o = true → post = [] ∧ s1 = s') ∧
      (stopped o = false → ∃ segs', Feeds call took again stopped s1 (again o) (x.drop (took o))
        segs' post s' ∧ taken took pre ++ x ++ segs'.flatten = held ++ segs.flatten ∧
        ∀ g ∈ segs', g ∈ segs) ∧
      (∃ y, taken took pre ++ x ++ y = held ++ segs.flatten) ∧
      (x.length ≤ held.length ∨ ∃ g ∈ segs, x.length ≤ g.length) := by
  induction h with
  | idle s =>
    intro pre x o s1 post e
    exact absurd e (by simp)
  | @arrive s s' seg segs outs _ ih =>
    intro pre x o s1 post e
    obtain ⟨h1, h2, ⟨y, h3⟩, h4⟩ := ih pre x o s1 post e
    refine ⟨h1, fun hs => ?_, ⟨y, by simpa using h3⟩, Or.inr ?_⟩
    · obtain ⟨segs', hf, he, hsub⟩ := h2 hs
      exact ⟨segs', hf, by simpa using he, fun g hg => List.mem_cons_of_mem _ (hsub g hg)⟩
    · rcases h4 with h4 | ⟨g, hg, h4⟩
      · exact ⟨seg, List.mem_cons_self .., h4⟩
      · exact ⟨g, List.mem_cons_of_mem _ hg, h4⟩
  | @stop s s₁ owed held segs xs o hn hx hc hst =>
    intro pre x o' s1 post e
    have hpre : pre = [] := by
      rcases pre with _ | ⟨a, pre⟩
      · rfl
      · simp at e
    subst hpre
    rw [List.nil_append, List.cons.injEq] at e
    obtain ⟨e1, rfl⟩ := e
    cases e1
    refine ⟨fun _ => ⟨rfl, rfl⟩, fun hs => by simp_all,
      ⟨segs.flatten, by simp⟩, Or.inl (le_refl _)⟩
  | @step s s₁ s' owed held segs xs o outs hn hx hc hst hf ih =>
    intro pre x o' s1 post e
    rcases pre with _ | ⟨a, pre⟩
    · rw [List.nil_append, List.cons.injEq] at e
      obtain ⟨e1, rfl⟩ := e
      cases e1
      refine ⟨fun hs => by simp_all, fun _ => ⟨segs, hf, by simp, fun g hg => hg⟩,
        ⟨segs.flatten, by simp⟩, Or.inl (le_refl _)⟩
    · simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, e⟩ := e
      obtain ⟨h1, h2, ⟨y, h3⟩, h4⟩ := ih pre x o' s1 post e
      have hsplit : held.take (took o) ++ held.drop (took o) = held := List.take_append_drop _ _
      refine ⟨h1, fun hs => ?_, ⟨y, ?_⟩, ?_⟩
      · obtain ⟨segs', hf', he, hsub⟩ := h2 hs
        refine ⟨segs', hf', ?_, hsub⟩
        simp only [taken_cons, List.append_assoc] at he ⊢
        rw [he, ← List.append_assoc, hsplit]
      · simp only [taken_cons, List.append_assoc] at h3 ⊢
        rw [h3, ← List.append_assoc, hsplit]
      · rcases h4 with h4 | h4
        · exact Or.inl (le_trans h4 (by simp))
        · exact Or.inr h4

end Feed

/-! ## The head's answers -/

namespace Http1DecoderRequest

open Http1Spec Http1Spec.Ref Http1Spec.Ref.ServerOkFacts Http1Spec.Ref.HeadFacts
open Http1BridgeLinesFacts Http1BridgeLines Http1BridgeLinesModel Http1Rfc.Lines Http1Rfc
open Http1Bridge (sb)

variable {HEAD LINES : Usize}

/-- The answers of a run from a request head: all report nothing; or the
first that reports something comes after answers that each took the whole
segment they were given, and it reports `RequestHead`, having taken no more
than it was given, or it stops. -/
theorem head_shape (lim : Limits) (ch : Choices) (hS : StrictServer ch)
    (hinv : ch.invalidTeUntilClose = false) (hka : ch.honorKeepAlive = true)
    {bd : http1.lines.Bounds}
    (S : ScanSpec LINES (srvLB lim) bd)
    (hHEAD : ∀ w n, n ≤ w.length → NoDec (srvLB lim) w n → n < HEAD.val)
    (hfit32 : lim.maxMethod + lim.maxTarget + lim.maxHeader + 15 < 4294967296)
    (hHu : HEAD.val < Usize.max)
    {d : http1.decoder.Decoder HEAD LINES} {owed : Bool} {h0 : List U8} {segs : List (List U8)}
    {outs : List (List U8 × http1.decoder.Step × http1.decoder.Decoder HEAD LINES)}
    {d' : http1.decoder.Decoder HEAD LINES}
    (hrun : Http1DecoderRun.Runs d owed h0 segs outs d') :
    ∀ q, owed = false → HeadAt S d q → d.server = true →
      h0.length < Usize.max → (∀ x ∈ segs, x.length < Usize.max) →
      d.config.limits.max_target.val = lim.maxTarget →
      d.config.limits.max_method.val = lim.maxMethod →
      d.config.max_content.val = ch.maxContent →
      (∀ a ∈ outs, Quiet a.2.1) ∨
      ∃ pre x o s1 post, outs = pre ++ (x, o, s1) :: post ∧
        (∀ a ∈ pre, Quiet a.2.1 ∧ Http1DecoderRun.took a.2.1 = a.1.length) ∧ ¬ Quiet o ∧
        (o.event = some .RequestHead → Http1DecoderRun.took o ≤ x.length) ∧
        (o.event ≠ some .RequestHead → Http1DecoderRun.stopped o = true) ∧
        (o.event = some .RequestHead → s1.config = d.config ∧ s1.server = true ∧
          s1.trailer_bounds = d.trailer_bounds ∧ s1.after = .Next ∧
          s1.budget = d.config.max_content ∧ Entered s1.request.kind o s1) := by
  induction hrun with
  | idle s => intros; exact Or.inl (by simp)
  | arrive _ ih =>
    intro q hown hd hsrv _ hls hT hM hmc
    exact ih q hown hd hsrv (hls _ (List.mem_cons_self ..))
      (fun x hx => hls x (List.mem_cons_of_mem _ hx)) hT hM hmc
  | @stop s s1 owed held segs x o hn hx hc hst =>
    intro q hown hd hsrv hl0 _ hT hM hmc
    have hheld : held ≠ [] := by
      rcases hn with h | h
      · exact h
      · rw [hown] at h; cases h
    obtain ⟨hmo, hset⟩ := step_head lim ch hS hinv hka S hHEAD hfit32 s q hd hsrv hT hM hmc x
      (by rw [hx]; exact hheld) (by rw [hx]; exact hl0) hHu hc
    have hnq : ¬ Quiet o := fun hq => by simp [Http1DecoderRun.stopped, hq.2] at hst
    refine Or.inr ⟨[], held, o, s1, [], rfl, by simp, hnq, fun hev => ?_, fun _ => hst,
      step_request_enter s x hd.state hsrv hc⟩
    have hnm : (ref (srvLB lim) (q ++ sb x)).out ≠ .more := fun hm =>
      hnq ⟨(hmo hm).1, (hmo hm).2.1⟩
    obtain ⟨-, hiff, hcons⟩ := hset hnm
    obtain ⟨start, fls, ah, rl, fs, kind, ha⟩ := hiff.mp hev
    have h1 := (hcons hev).1
    rw [accepts_settledAt hS ha] at h1
    simp only [List.length_append, Http1Rfc.sb_length] at h1
    simp only [Http1DecoderRun.took, ← hx]
    omega
  | @step s s1 s' owed held segs x o outs hn hx hc hst hf ih =>
    intro q hown hd hsrv hl0 hls hT hM hmc
    have hheld : held ≠ [] := by
      rcases hn with h | h
      · exact h
      · rw [hown] at h; cases h
    obtain ⟨hmo, hset⟩ := step_head lim ch hS hinv hka S hHEAD hfit32 s q hd hsrv hT hM hmc x
      (by rw [hx]; exact hheld) (by rw [hx]; exact hl0) hHu hc
    by_cases hq : Quiet o
    · have hm : (ref (srvLB lim) (q ++ sb x)).out = .more := by
        apply Classical.byContradiction
        intro hnm
        exact (hset hnm).1 hq.1 hq.2
      obtain ⟨-, -, htk, hd', hsrv', hcfg⟩ := hmo hm
      obtain ⟨-, -, htb⟩ := step_head_keeps s x hd.state hc
      have hdrop : held.drop (Http1DecoderRun.took o) = [] := by
        rw [List.drop_eq_nil_iff, Http1DecoderRun.took, htk, hx]
      have hag : Http1DecoderRun.again o = false := by simp [Http1DecoderRun.again, hq.1]
      have hih := ih (q ++ sb x) hag hd' (by rw [hsrv']; exact hsrv) (by rw [hdrop]; simp; omega)
        hls (by rw [hcfg]; exact hT) (by rw [hcfg]; exact hM) (by rw [hcfg]; exact hmc)
      have htl : Http1DecoderRun.took o = held.length := by
        rw [Http1DecoderRun.took, htk, hx]
      rcases hih with hall | ⟨pre, y, o', s2, post, he, hpre, hnq, hk, hstp, hent⟩
      · refine Or.inl fun a ha => ?_
        simp only [List.mem_cons] at ha
        rcases ha with rfl | ha
        · exact hq
        · exact hall a ha
      · refine Or.inr ⟨(held, o, s1) :: pre, y, o', s2, post, by rw [he]; rfl, fun a ha => ?_, hnq,
          hk, hstp, fun hev => ?_⟩
        swap
        · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hent hev
          exact ⟨e1.trans hcfg, e2, e3.trans htb, e4, by rw [e5, hcfg], e6⟩
        simp only [List.mem_cons] at ha
        rcases ha with rfl | ha
        · exact ⟨hq, htl⟩
        · exact hpre a ha
    · have hst' : o.stop = none := by simpa [Http1DecoderRun.stopped] using hst
      have hnm : (ref (srvLB lim) (q ++ sb x)).out ≠ .more := fun hm =>
        hq ⟨(hmo hm).1, (hmo hm).2.1⟩
      obtain ⟨-, hiff, hcons⟩ := hset hnm
      refine Or.inr ⟨[], held, o, s1, outs, rfl, by simp, hq, fun hev => ?_, fun hne => ?_,
        step_request_enter s x hd.state hsrv hc⟩
      · obtain ⟨start, fls, ah, rl, fs, kind, ha⟩ := hiff.mp hev
        have h1 := (hcons hev).1
        rw [accepts_settledAt hS ha] at h1
        simp only [List.length_append, Http1Rfc.sb_length] at h1
        simp only [Http1DecoderRun.took, ← hx]
        omega
      · rcases step_head_answer s x hd.state hsrv hc with h | h | h
        · exact absurd h hq
        · exact absurd h hne
        · exact absurd hst' h

end Http1DecoderRequest

/-! ## The body, read as `bodyRun` -/

namespace Http1DecoderRequest

open Http1Spec Http1Spec.Ref
open Http1ChunkLine (specBytes)
open Http1DecoderRun (took contentOf Runs)

variable {HEAD LINES : Usize}

/-- The trailer fields `tr` a decoder `s` holds after `EndBody`, read as its
user reads them: `fields()` of them, and field `k` (`field(k)`) naming its
name and value in the octets `octets` gives over the segment `z` of the call
that reported it. -/
def TrailersRead (s : Decoder HEAD LINES) (z : List U8) (tr : List Field) : Prop :=
  s.fields.val = tr.length ∧ ∀ xs : Slice U8, xs.val = z → ∀ k (hk : k < tr.length),
    ∃ bytes, http1.decoder.Decoder.octets s xs = ok bytes ∧ ∃ row, s.rows.val[k]? = some row ∧
      (if row.start.val ≤ row.name_end.val ∧ row.name_end.val ≤ bytes.val.length then
        (bytes.val.take row.name_end.val).drop row.start.val else []).map
          (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte)) = tr[k].name ∧
      (if row.value_start.val ≤ row.value_end.val ∧ row.value_end.val ≤ bytes.val.length then
        (bytes.val.take row.value_end.val).drop row.value_start.val else []).map
          (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte)) = tr[k].value

/-- What a call that ends a chunked body owes the reading: `EndBody`, and the
reference reads, in the octets taken so far, a whole body with the content
reported and the trailer fields the decoder holds. -/
def ChunkDone (b : BodyLimits) (P C x : List U8) (o : Step) (d1 : Decoder HEAD LINES) : Prop :=
  o.event = some .EndBody ∧ ∃ tr, TrailersRead d1 x tr ∧
    chunkedRun true b (specBytes (P ++ x.take (took o))) = .done (specBytes C) tr []

/-- The answers `post` of a run over the octets `r` after a head, read as the
body `run` the reference reads from `r`: a body that ends is the run's last
answer, `EndBody`, having reported its content and taken it, the trailer
fields held; a body that can still end has no stop, all of `r` taken and its
content reported; a broken body ends the run with `BrokenBody e'`, its content
reported, at an octet where the reference rules the body out with that error. -/
def BodyOk (b : BodyLimits) (run : ChunkRun) (post : List (List U8 × Step × Decoder HEAD LINES))
    (r : List U8) : Prop :=
  match run with
  | .done c tr rest => ∃ pre z oz sz, post = pre ++ [(z, oz, sz)] ∧ oz.stop.isSome = true ∧
      oz.event = some .EndBody ∧ TrailersRead sz z tr ∧ specBytes (Feed.gathered contentOf post) = c ∧
      specBytes (Feed.taken took post) ++ rest = specBytes r
  | .more c => (∀ a ∈ post, a.2.1.stop = none) ∧ specBytes (Feed.gathered contentOf post) = c ∧
      Feed.taken took post = r
  | .broken c _ => ∃ pre z oz sz e', post = pre ++ [(z, oz, sz)] ∧ oz.stop.isSome = true ∧
      oz.event = some (.BrokenBody e') ∧ specBytes (Feed.gathered contentOf post) = c ∧
      ∃ k ≤ r.length, chunkedRun true b (specBytes (r.take k)) =
        .broken c (Http1Bridge.Head.requestErr e')

theorem specBytes_take (l : List U8) (n : Nat) : specBytes (l.take n) = (specBytes l).take n := by
  simp [specBytes, List.map_take]

theorem specBytes_drop (l : List U8) (n : Nat) : specBytes (l.drop n) = (specBytes l).drop n := by
  simp [specBytes, List.map_drop]

theorem specBytes_app (a b : List U8) : specBytes (a ++ b) = specBytes a ++ specBytes b := by
  simp [specBytes]

theorem specBytes_len (a : List U8) : (specBytes a).length = a.length := by
  simp [specBytes]

/-- A body of `n > 0` octets. -/
theorem length_body (b : BodyLimits) (d : Decoder HEAD LINES) (len : U64) (hpos : 0 < len.val)
    (hs : d.state = .Length len) (owed : Bool) (held : List U8) (segs : List (List U8))
    (hh : held.length ≤ Usize.max) (hsg : ∀ seg ∈ segs, seg.length ≤ Usize.max)
    {post : List (List U8 × Step × Decoder HEAD LINES)} {d' : Decoder HEAD LINES}
    (hrun : Runs d owed held segs post d') :
    BodyOk b (bodyRun true b (.length len.val) (specBytes (held ++ segs.flatten))) post
      (held ++ segs.flatten) := by
  obtain ⟨-, hall⟩ := Http1DecoderRun.length_runs d len hpos hs owed held segs hh hsg
  obtain ⟨hgat, hle, hlt⟩ := hall post d' hrun
  simp only [bodyRun, specBytes_len]
  split
  · rename_i hn
    obtain ⟨⟨pre, x, o, rfl, hev, hstop, hf⟩, htk, -⟩ := hle hn
    refine ⟨pre, x, o, d', rfl, by simp [hstop], hev, ⟨by simp [hf], fun _ _ k hk => by simp at hk⟩,
      by rw [hgat, specBytes_take], ?_⟩
    rw [htk, specBytes_take, List.take_append_drop]
  · rename_i hn
    obtain ⟨hns, htk, -⟩ := hlt (by omega)
    refine ⟨hns, ?_, htk⟩
    rw [hgat, List.take_of_length_le (by omega)]

/-- A body that runs to the close. -/
theorem until_close_body (b : BodyLimits) (d : Decoder HEAD LINES) (hs : d.state = .UntilClose)
    (owed : Bool) (held : List U8) (segs : List (List U8)) (hh : held.length ≤ Usize.max)
    (hsg : ∀ seg ∈ segs, seg.length ≤ Usize.max)
    {post : List (List U8 × Step × Decoder HEAD LINES)} {d' : Decoder HEAD LINES}
    (hrun : Runs d owed held segs post d') (tcs : List TransferCoding) :
    BodyOk b (bodyRun true b (.untilClose tcs) (specBytes (held ++ segs.flatten))) post
      (held ++ segs.flatten) := by
  obtain ⟨-, hall⟩ := Http1DecoderRun.until_close_runs d hs owed held segs hh hsg
  obtain ⟨hgat, hns, htk, -⟩ := hall post d' hrun
  exact ⟨hns, by rw [hgat], htk⟩

/-- A chunked body, given an account of its trailer section whose ends read
as `ChunkDone`. -/
theorem chunked_body (b : BodyLimits) (d : Decoder HEAD LINES)
    (TP : Http1DecoderChunked.TrailerPart b d)
    (hdone : ∀ P C x o d1, TP.Done P C x o d1 → ChunkDone b P C x o d1)
    (hs : d.state = .ChunkSize) (hsrv : d.server = true)
    (hline : http1.chunk_line.ChunkLine.new d.budget false = ok d.line)
    (hb : b.maxContent = d.budget.val) (owed : Bool) (held : List U8) (segs : List (List U8))
    (hh : held.length ≤ Usize.max) (hsg : ∀ seg ∈ segs, seg.length ≤ Usize.max)
    {post : List (List U8 × Step × Decoder HEAD LINES)} {d' : Decoder HEAD LINES}
    (hrun : Runs d owed held segs post d') :
    BodyOk b (chunkedRun true b (specBytes (held ++ segs.flatten))) post (held ++ segs.flatten) := by
  obtain ⟨-, hall⟩ := Http1DecoderChunked.chunked_runs b d TP hs hline hb owed held segs hh hsg
  rw [hsrv] at hall
  rcases hall post d' hrun with ⟨hns, htk, hmore⟩ | ⟨pre, x, o, y, rfl, ht, hstop, hcase⟩
  · rw [hmore]
    exact ⟨hns, rfl, htk⟩
  · rcases hcase with ⟨e, hev, hset⟩ | ⟨hf, -⟩ | hD
    · obtain ⟨⟨e', hbr⟩, k, hk, hbk, -⟩ := Http1DecoderChunked.settles_broken b hset
      rw [hbr]
      exact ⟨pre, x, o, d', e, rfl, hstop, hev, rfl, k, hk, hbk⟩
    · cases hf
    · obtain ⟨hev, tr, htr, hrun'⟩ := hdone _ _ _ _ _ hD
      have hr : held ++ segs.flatten =
          Feed.taken took pre ++ x.take (took o) ++ (x.drop (took o) ++ y) := by
        rw [← ht]
        conv => rhs; rw [List.append_assoc, ← List.append_assoc (x.take _), List.take_append_drop]
        simp
      have hc : Feed.gathered contentOf (pre ++ [(x, o, d')]) = Feed.gathered contentOf pre := by
        simp [contentOf, hev]
      have h2 := Http1Rfc.TrailerRef.chunkedRun_done_append hrun' (specBytes (x.drop (took o) ++ y))
      rw [← specBytes_app, ← hr, List.nil_append] at h2
      rw [h2]
      refine ⟨pre, x, o, d', rfl, hstop, hev, htr, by rw [hc], ?_⟩
      rw [hr, ← specBytes_app]
      congr 1
      simp [took]

/-! ## The whole request -/

open Http1Rfc (Quiet)
open Http1Spec.Ref.DecodeFacts

/-- How the answers `outs` of a run over the stream `w` read against the
request a strict server reads from all of `w` (`readRequest`: the head
`acceptedHead` accepts, then `bodyRun` of the octets after it). While no head
is accepted, no answer reports `RequestHead`. Once one is: the first answer
that reports anything reports `RequestHead`, the decoder then holds the head
as the spec reads it, and the octets taken by then are the head's; then the
body as `BodyOk` reads it, or, for a body of no octets, nothing more. -/
def RequestOk (lim : Limits) (ch : Choices) (w : List U8)
    (outs : List (List U8 × Step × Decoder HEAD LINES)) : Prop :=
  match acceptedHead lim ch (specBytes w) with
  | none => ∀ a ∈ outs, a.2.1.event ≠ some .RequestHead
  | some (rl, fs, kind, ah) => ∃ pre x o s1 post, outs = pre ++ (x, o, s1) :: post ∧
      (∀ a ∈ pre, Quiet a.2.1) ∧ o.event = some .RequestHead ∧
      (∀ xs : Slice U8, xs.val = x → ∃ bytes, http1.decoder.Decoder.octets s1 xs = ok bytes ∧
        Http1Rfc.RequestHeadReads ch bytes s1.request (Array.to_slice s1.rows) rl fs kind ∧
        s1.fields.val = fs.length) ∧
      specBytes (Feed.taken took (pre ++ [(x, o, s1)])) ++ ah = specBytes w ∧
      ((o.stop.isSome = true ∧ post = [] ∧ bodyRun true (serverBody lim ch) kind ah = .done [] [] ah) ∨
        (o.stop = none ∧ ∃ r, specBytes r = ah ∧
          BodyOk (serverBody lim ch) (bodyRun true (serverBody lim ch) kind ah) post r))

theorem taken_full {S : Type} (took' : Step → Nat) (pre : List (List U8 × Step × S))
    (h : ∀ a ∈ pre, took' a.2.1 = a.1.length) :
    (Feed.taken took' pre).length = (pre.map fun e => took' e.2.1).sum := by
  induction pre with
  | nil => rfl
  | cons a pre ih =>
    simp only [Feed.taken_cons, List.length_append, List.length_take, List.map_cons, List.sum_cons]
    rw [ih (fun b hb => h b (List.mem_cons_of_mem _ hb)), h a (List.mem_cons_self ..)]
    simp

theorem request_keeps (d0 d : Decoder HEAD LINES)
    (hreq : http1.decoder.Decoder.impl.request d0 = ok d) :
    d.trailer_bounds = d0.trailer_bounds := by
  unfold http1.decoder.Decoder.impl.request http1.decoder.Decoder.begin at hreq
  rw [Http1DecoderBody.bind_eq_ok] at hreq
  obtain ⟨st, -, hreq⟩ := hreq
  simp only [Result.ok.injEq] at hreq
  subst hreq
  rfl

/-- Every run of a request decoder after `request()` reads as `readRequest`
of the whole stream (`RequestOk`), for a decoder built for the limits `lim`
(`fn bounds`, `fn fits`) and the strict choices `ch`, with an account of the
chunked trailer section (`hTP`). -/
theorem request_reads (lim : Limits) (ch : Choices) (hS : StrictServer ch)
    (hinv : ch.invalidTeUntilClose = false) (hka : ch.honorKeepAlive = true)
    (d0 d : Decoder HEAD LINES) (hreq : http1.decoder.Decoder.impl.request d0 = ok d)
    (hsrv : d0.server = true)
    (hbnd : http1.decoder.bounds d0.config.limits true true = ok d0.head_bounds)
    (hfits : Http1BridgeDecoder.Fits d0.config.limits true HEAD.val LINES.val)
    (hHu : HEAD.val < Usize.max)
    (hT : d0.config.limits.max_target.val = lim.maxTarget)
    (hM : d0.config.limits.max_method.val = lim.maxMethod)
    (hH : d0.config.limits.max_header.val = lim.maxHeader)
    (hF : d0.config.limits.max_field_line.val = lim.maxFieldLine)
    (hmc : d0.config.max_content.val = ch.maxContent)
    (hTP : ∀ d1 : Decoder HEAD LINES, d1.state = .ChunkSize → d1.server = true →
      d1.config = d0.config → d1.after = .Next → d1.budget = d0.config.max_content →
      d1.trailer_bounds = d0.trailer_bounds →
      ∃ TP : Http1DecoderChunked.TrailerPart (serverBody lim ch) d1,
        ∀ P C x o d2, TP.Done P C x o d2 → ChunkDone (serverBody lim ch) P C x o d2)
    {segs : List (List U8)} (hsegs : ∀ x ∈ segs, x.length < Usize.max)
    {outs : List (List U8 × Step × Decoder HEAD LINES)} {d' : Decoder HEAD LINES}
    (hrun : Runs d false [] segs outs d') :
    RequestOk lim ch segs.flatten outs := by
  have hfits' := hfits
  have hB := Http1BridgeLines.bounds_shape d0.config.limits true true d0.head_bounds hbnd
  have hL := Http1BridgeLines.bounds_capacity d0.config.limits true true d0.head_bounds HEAD.val LINES.val hfits hbnd
  have heq := Http1Rfc.lbOf_server d0.config.limits d0.head_bounds lim hbnd hT hM hH hF
  have S := Http1Rfc.scanSpec_tracks d0.head_bounds hB hL
  rw [heq] at S
  obtain ⟨h1, -, h3, -, -, -⟩ := hfits
  obtain ⟨hd, hs, hc⟩ := Http1Rfc.request_headAt S d0 d rfl hreq
  have htb := request_keeps d0 d hreq
  have hHEAD : ∀ w n, n ≤ w.length → Http1BridgeLinesFacts.NoDec (Http1Rfc.Lines.srvLB lim) w n →
      n < HEAD.val := by
    intro w n hn hnd
    have := Http1Rfc.Lines.unsettled_le lim w n hn hnd
    omega
  have hshape := head_shape lim ch hS hinv hka S hHEAD (by omega) hHu hrun [] rfl hd
    (by rw [hs]; exact hsrv) (by simp; omega) hsegs (by rw [hc]; exact hT) (by rw [hc]; exact hM)
    (by rw [hc]; exact hmc)
  obtain ⟨hA, hB', -⟩ := Http1Rfc.run_request_head_segments lim ch hS hinv hka d0 d hreq hsrv hbnd
    hfits' hHu hT hM hH hF hmc hsegs hrun
  have hquiet : ∀ (pre : List (List U8 × Step × Decoder HEAD LINES)) x o s1 post,
      outs = pre ++ (x, o, s1) :: post → (∀ a ∈ pre, Quiet a.2.1) →
      ∀ j y o' s', j < pre.length → outs[j]? = some (y, o', s') → Quiet o' := by
    intro pre x o s1 post he hpre j y o' s' hj hy
    rw [he, List.getElem?_append_left hj] at hy
    exact hpre _ (List.mem_of_getElem? hy)
  have hat : ∀ (pre : List (List U8 × Step × Decoder HEAD LINES)) x o s1 post,
      outs = pre ++ (x, o, s1) :: post → outs[pre.length]? = some (x, o, s1) := by
    intro pre x o s1 post he
    rw [he]
    simp
  unfold RequestOk
  cases hacc : acceptedHead lim ch (specBytes segs.flatten) with
  | none =>
    intro a ha hev
    rcases hshape with hall | ⟨pre, x, o, s1, post, he, hpre, hnq, -, hstp, -⟩
    · rw [(hall a ha).1] at hev
      cases hev
    · have hpre' : ∀ a ∈ pre, Quiet a.2.1 := fun a h => (hpre a h).1
      by_cases ho : o.event = some .RequestHead
      · obtain ⟨start, fls, ah, rl, fs, kind, hacc', -⟩ := hA pre.length x o s1
          (hat pre x o s1 post he) (hquiet pre x o s1 post he hpre') ho
        have := (Http1Rfc.acceptedHead_iff hS _ rl fs kind ah).mpr ⟨start, fls, hacc'⟩
        rw [hacc] at this
        cases this
      · obtain ⟨hstop, -⟩ := Feed.Feeds.split hrun pre x o s1 post he
        obtain ⟨rfl, -⟩ := hstop (hstp ho)
        rw [he] at ha
        simp only [List.mem_append, List.mem_singleton] at ha
        rcases ha with ha | rfl
        · rw [(hpre' a ha).1] at hev
          cases hev
        · exact ho hev
  | some v =>
    obtain ⟨rl, fs, kind, ah⟩ := v
    obtain ⟨start, fls, haccS⟩ := (Http1Rfc.acceptedHead_iff hS _ rl fs kind ah).mp hacc
    obtain ⟨i, o', ⟨⟨x', s', hx'⟩, hpre'⟩, hev'⟩ := hB' ⟨start, fls, ah, rl, fs, kind, haccS⟩
    rcases hshape with hall | ⟨pre, x, o, s1, post, he, hpre, hnq, hk, hstp, hent⟩
    · have := (hall _ (List.mem_of_getElem? hx')).1
      simp only at this
      rw [this] at hev'
      cases hev'
    have hpq : ∀ a ∈ pre, Quiet a.2.1 := fun a h => (hpre a h).1
    have hi : i = pre.length := by
      rcases Nat.lt_trichotomy i pre.length with h | h | h
      · have := hquiet pre x o s1 post he hpq i x' o' s' h hx'
        rw [this.1] at hev'
        cases hev'
      · exact h
      · exact absurd (hpre' pre.length x o s1 h (hat pre x o s1 post he)) hnq
    subst hi
    rw [hat pre x o s1 post he] at hx'
    simp only [Option.some.injEq, Prod.mk.injEq] at hx'
    obtain ⟨e1, e2, e3⟩ := hx'
    subst e1 e2 e3
    obtain ⟨start2, fls2, ah2, rl2, fs2, kind2, hacc2, hsum, hreads⟩ :=
      hA pre.length x o s1 (hat pre x o s1 post he) (hquiet pre x o s1 post he hpq) hev'
    have h2 := (Http1Rfc.acceptedHead_iff hS _ rl2 fs2 kind2 ah2).mpr ⟨start2, fls2, hacc2⟩
    rw [hacc] at h2
    simp only [Option.some.injEq, Prod.mk.injEq] at h2
    obtain ⟨e1, e2, e3, e4⟩ := h2
    subst e1 e2 e3 e4
    obtain ⟨hstopc, hcont, ⟨y, hy⟩, hxb⟩ := Feed.Feeds.split hrun pre x o s1 post he
    simp only [List.nil_append] at hy
    -- the octets taken up to the head's answer are the head's
    have htake : outs.take (pre.length + 1) = pre ++ [(x, o, s1)] := by
      rw [he, List.take_append, List.take_of_length_le (by omega)]
      simp
    rw [htake] at hsum
    have hlen : (Feed.taken took (pre ++ [(x, o, s1)])).length =
        (specBytes segs.flatten).length - ah.length := by
      have hk' := hk hev'
      rw [← hsum, Feed.taken_append, List.length_append, taken_full took pre (fun a h => (hpre a h).2),
        List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Feed.taken_cons,
        Feed.taken_nil, List.append_nil, List.length_take]
      have e : (List.map (fun e => took e.2.1) pre).sum =
          (List.map (fun (e : List U8 × http1.decoder.Step × http1.decoder.Decoder HEAD LINES) =>
            took e.2.1) pre).sum := rfl
      rw [e]
      omega
    obtain ⟨head, hw, -⟩ := headOf_complete_length ch true _ start fls ah haccS.1
    have hrest : ∀ z, Feed.taken took (pre ++ [(x, o, s1)]) ++ z = segs.flatten →
        specBytes (Feed.taken took (pre ++ [(x, o, s1)])) = head ∧ specBytes z = ah := by
      intro z hz
      have e := congrArg specBytes hz
      rw [specBytes_app, hw] at e
      have hl : (specBytes (Feed.taken took (pre ++ [(x, o, s1)]))).length = head.length := by
        rw [specBytes_len, hlen, hw]
        simp
      exact List.append_inj e hl
    have hz0 : Feed.taken took (pre ++ [(x, o, s1)]) ++ (x.drop (took o) ++ y) = segs.flatten := by
      rw [← hy, Feed.taken_append]
      simp only [Feed.taken_cons, Feed.taken_nil, List.append_nil, List.append_assoc]
      rw [← List.append_assoc (x.take _), List.take_append_drop]
    obtain ⟨hhead, -⟩ := hrest _ hz0
    have hxl : x.length ≤ Usize.max := by
      rcases hxb with h | ⟨g, hg, h⟩
      · simp only [List.length_nil] at h; omega
      · have := hsegs g hg; omega
    obtain ⟨bytes, -, hR, -⟩ := hreads (Slice.from x hxl) (Slice.from_val x hxl)
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hent hev'
    refine ⟨pre, x, o, s1, post, he, hpq, hev', hreads, by rw [hhead, ← hw], ?_⟩
    have hK := hR.body
    -- the body after the head's answer
    have hnext : o.stop = none → ∃ segs1, Runs s1 (Http1DecoderRun.again o) (x.drop (took o))
        segs1 post d' ∧ specBytes (x.drop (took o) ++ segs1.flatten) = ah ∧
        (x.drop (took o)).length ≤ Usize.max ∧ ∀ g ∈ segs1, g.length ≤ Usize.max := by
      intro hst
      obtain ⟨segs1, hf', heq', hsub⟩ := hcont (by simp [Http1DecoderRun.stopped, hst])
      refine ⟨segs1, hf', (hrest _ ?_).2, by simp; omega, fun g hg => by
        have := hsegs g (hsub g hg); omega⟩
      rw [← List.nil_append segs.flatten, ← heq', Feed.taken_append]
      simp only [Feed.taken_cons, Feed.taken_nil, List.append_nil, List.append_assoc]
      rw [← List.append_assoc (x.take _), List.take_append_drop]
    have hlast : o.stop.isSome = true → post = [] := fun h =>
      (hstopc (by simpa [Http1DecoderRun.stopped] using h)).1
    generalize hrk : s1.request.kind = rk at e6 hK
    cases rk <;> cases kind <;> simp only [Http1Bridge.Head.KindAgrees] at hK
    · -- no body
      have hs1 : o.stop.isSome = true := by simp [Entered] at e6; simp [e6]
      exact Or.inl ⟨hs1, hlast hs1, rfl⟩
    · have hs1 : o.stop.isSome = true := by simp [Entered] at e6; simp [e6]
      exact Or.inl ⟨hs1, hlast hs1, rfl⟩
    · have hs1 : o.stop.isSome = true := by simp [Entered] at e6; simp [e6]
      exact Or.inl ⟨hs1, hlast hs1, rfl⟩
    · -- chunked
      obtain ⟨hcs, hline, hst⟩ := e6
      obtain ⟨segs1, hf', hah, hhl, hsg⟩ := hnext hst
      obtain ⟨TP, hD⟩ := hTP s1 hcs e2 (e1.trans hc) e4 (by rw [e5, hc]) (e3.trans htb)
      refine Or.inr ⟨hst, _, hah, ?_⟩
      rw [← hah]
      exact chunked_body _ s1 TP hD hcs e2 hline (by simp [serverBody, e5, hc, hmc]) _ _ _ hhl hsg hf'
    · -- until the close
      obtain ⟨hcs, hst⟩ := e6
      obtain ⟨segs1, hf', hah, hhl, hsg⟩ := hnext hst
      refine Or.inr ⟨hst, _, hah, ?_⟩
      rw [← hah]
      exact until_close_body _ s1 hcs _ _ _ hhl hsg hf' _
    · -- a length
      rename_i n m
      subst hK
      rcases e6 with ⟨h0, hst⟩ | ⟨h0, hls, hst⟩
      · have hs1 : o.stop.isSome = true := by simp [hst]
        refine Or.inl ⟨hs1, hlast hs1, ?_⟩
        simp [bodyRun, h0]
      · obtain ⟨segs1, hf', hah, hhl, hsg⟩ := hnext hst
        refine Or.inr ⟨hst, _, hah, ?_⟩
        rw [← hah]
        exact length_body _ s1 n (by omega) hls _ _ _ hhl hsg hf'

/-- A decoder `Decoder::server config` makes: a server's, for `config`, with
the head bounds `fn bounds` gives and a buffer and table that `fits`. -/
theorem server_made (config : http1.head.Config) (d0 : Decoder HEAD LINES)
    (h : http1.decoder.Decoder.impl.server HEAD LINES config = ok (some d0)) :
    d0.server = true ∧ d0.config = config ∧
      http1.decoder.bounds config.limits true true = ok d0.head_bounds ∧
      http1.decoder.bounds config.limits true false = ok d0.trailer_bounds ∧
      Http1BridgeDecoder.Fits config.limits true HEAD.val LINES.val := by
  unfold http1.decoder.Decoder.impl.server http1.decoder.Decoder.new at h
  rw [Http1BridgeDecoder.fits_spec] at h
  simp only [Std.bind_ok] at h
  by_cases hf : Http1BridgeDecoder.Fits config.limits true HEAD.val LINES.val
  · simp only [hf, decide_true, ↓reduceIte] at h
    rw [Http1DecoderBody.bind_eq_ok] at h
    obtain ⟨sc, -, h⟩ := h
    rw [Http1DecoderBody.bind_eq_ok] at h
    obtain ⟨b1, hb1, h⟩ := h
    rw [Http1DecoderBody.bind_eq_ok] at h
    obtain ⟨b2, hb2, h⟩ := h
    rw [Http1DecoderBody.bind_eq_ok] at h
    obtain ⟨cl, -, h⟩ := h
    simp only [Result.ok.injEq, Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl, hb1, hb2, hf⟩
  · simp [hf] at h

/-! ## A whole request delivered -/

/-- The octets a range of `l` holds (`Http1Bridge.Field.seg`), spelled out. -/
theorem seg_eq (l : List U8) (a b : Nat) :
    Http1Bridge.Field.seg l a b = (if a ≤ b ∧ b ≤ l.length then (l.take b).drop a else []).map
      (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte)) := rfl

/-- The decoder delivers the request `req`, with `rest` after it, over the
stream `w`: its first answer that reports anything reports `RequestHead`, the
decoder then holds `req`'s method, request-target (as `parseTarget` reads the
target's octets), version, host information and field lines (`fields`,
`field`, `octets`), its codings are those of its framing; the last answer
stops, with `EndBody` and `req`'s trailer fields held, or on the head with
none; the content reported is `req`'s content, and the octets taken are those
of `w` before `rest`. -/
def Delivered (ch : Choices) (outs : List (List U8 × Step × Decoder HEAD LINES)) (req : Request)
    (rest : Bytes) (w : List U8) : Prop :=
  ∃ (i : Nat) (x : List U8) (o : Step) (s : Decoder HEAD LINES), outs[i]? = some (x, o, s) ∧
    o.event = some .RequestHead ∧
    (∀ j y o' s', j < i → outs[j]? = some (y, o', s') → o'.event = none ∧ o'.stop = none) ∧
    (∀ xs : Slice U8, xs.val = x → ∃ bytes, http1.decoder.Decoder.octets s xs = ok bytes ∧
      req.method = ((bytes.val.take s.request.method.end.val).drop s.request.method.start.val).map
        (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte)) ∧
      parseTarget req.method (((bytes.val.take s.request.target.end.val).drop
        s.request.target.start.val).map (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte))) =
          some req.target ∧
      req.version = ⟨s.request.version.major.val, s.request.version.minor.val⟩ ∧
      req.hostInfo = s.request.host_info.map (fun sp => ((bytes.val.take sp.end.val).drop
        sp.start.val).map (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte))) ∧
      req.headers.length = s.fields.val ∧
      ∀ k (hk : k < req.headers.length), ∃ row, s.rows.val[k]? = some row ∧
        (if row.start.val ≤ row.name_end.val ∧ row.name_end.val ≤ bytes.val.length then
          (bytes.val.take row.name_end.val).drop row.start.val else []).map
            (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte)) = req.headers[k].name ∧
        (if row.value_start.val ≤ row.value_end.val ∧ row.value_end.val ≤ bytes.val.length then
          (bytes.val.take row.value_end.val).drop row.value_start.val else []).map
            (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte)) = req.headers[k].value) ∧
    (∃ kind, framingF ch ⟨true, [], 0, req.headers⟩ = .ok kind ∧ req.codings = codingsOf kind) ∧
    ∃ pre z oz sz, outs = pre ++ [(z, oz, sz)] ∧ oz.stop.isSome = true ∧
      ((oz.event = some .EndBody ∧ TrailersRead sz z req.trailers) ∨
        (oz.event = some .RequestHead ∧ req.trailers = [])) ∧
      (outs.map fun a => match a.2.1.event with
        | some (.Content sp) => (a.1.drop sp.start.val).take (sp.end.val - sp.start.val)
        | _ => []).flatten.map (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte)) = req.content ∧
      (outs.map fun a => a.1.take a.2.1.consumed.val).flatten.map
        (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte)) ++ rest =
          w.map (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte))

theorem gathered_eq (outs : List (List U8 × Step × Decoder HEAD LINES)) :
    (outs.map fun a => match a.2.1.event with
        | some (.Content sp) => (a.1.drop sp.start.val).take (sp.end.val - sp.start.val)
        | _ => []).flatten = Feed.gathered contentOf outs := by
  unfold Feed.gathered contentOf
  rfl

theorem taken_eq (outs : List (List U8 × Step × Decoder HEAD LINES)) :
    (outs.map fun a => a.1.take a.2.1.consumed.val).flatten = Feed.taken took outs := rfl

/-- Two first answers that report something are the same. -/
theorem first_same {outs pre post : List (List U8 × Step × Decoder HEAD LINES)} {x x' : List U8}
    {o o' : Step} {s1 s' : Decoder HEAD LINES} {i : Nat}
    (he : outs = pre ++ (x, o, s1) :: post) (hpre : ∀ a ∈ pre, Quiet a.2.1) (hq : ¬ Quiet o)
    (hi : outs[i]? = some (x', o', s')) (hq' : ¬ Quiet o')
    (hbefore : ∀ j y o'' s'', j < i → outs[j]? = some (y, o'', s'') → Quiet o'') :
    i = pre.length ∧ x' = x ∧ o' = o ∧ s' = s1 := by
  have hat : outs[pre.length]? = some (x, o, s1) := by rw [he]; simp
  rcases Nat.lt_trichotomy i pre.length with h | h | h
  · rw [he, List.getElem?_append_left h] at hi
    exact absurd (hpre _ (List.mem_of_getElem? hi)) hq'
  · subst h
    rw [hat] at hi
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨e1, e2, e3⟩ := hi
    exact ⟨rfl, e1.symm, e2.symm, e3.symm⟩
  · exact absurd (hbefore _ _ _ _ h hat) hq

/-- Quiet answers report no content. -/
theorem gathered_quiet (pre : List (List U8 × Step × Decoder HEAD LINES))
    (h : ∀ a ∈ pre, Quiet a.2.1) : Feed.gathered contentOf pre = [] := by
  induction pre with
  | nil => rfl
  | cons a pre ih =>
    simp only [Feed.gathered_cons]
    rw [ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    have := (h a (List.mem_cons_self ..)).1
    simp [contentOf, this]

theorem trailers_unique {s : Decoder HEAD LINES} {z : List U8} {tr tr' : List Field}
    (hz : z.length ≤ Usize.max) (h : TrailersRead s z tr) (h' : TrailersRead s z tr') : tr = tr' := by
  obtain ⟨hl, hf⟩ := h
  obtain ⟨hl', hf'⟩ := h'
  have hlen : tr.length = tr'.length := by omega
  apply List.ext_getElem hlen
  intro k hk hk'
  obtain ⟨b1, hb1, r1, hr1, n1, v1⟩ := hf (Slice.from z hz) (Slice.from_val z hz) k hk
  obtain ⟨b2, hb2, r2, hr2, n2, v2⟩ := hf' (Slice.from z hz) (Slice.from_val z hz) k hk'
  rw [hb1] at hb2
  simp only [Result.ok.injEq] at hb2
  subst hb2
  rw [hr1] at hr2
  simp only [Option.some.injEq] at hr2
  subst hr2
  have key : ∀ f g : Field, f.name = g.name → f.value = g.value → f = g := by
    intro f g h1 h2; cases f; cases g; simp_all
  exact key _ _ (n1.symm.trans n2) (v1.symm.trans v2)

theorem last_eq {α : Type} {A B : List α} {a b : α} (h1 : A ++ [a] = B ++ [b]) : a = b := by
  have := (List.append_inj' h1 rfl).2
  simpa using this

/-- What the decoder holds of a head, as `Delivered` reads it, is the head
`acceptedHead` reads. -/
theorem head_part_iff {ch : Choices} {bytes : Slice U8} {s : Decoder HEAD LINES}
    {rl : RequestLine} {fs : List Field} {kind : BodyKind} (req : Request)
    (hRH : Http1Rfc.RequestHeadReads ch bytes s.request (Array.to_slice s.rows) rl fs kind)
    (hfl : s.fields.val = fs.length) (hvalid : rl.Valid) :
    (req.method = ((bytes.val.take s.request.method.end.val).drop s.request.method.start.val).map
        (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte)) ∧
      parseTarget req.method (((bytes.val.take s.request.target.end.val).drop
        s.request.target.start.val).map (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte))) =
          some req.target ∧
      req.version = ⟨s.request.version.major.val, s.request.version.minor.val⟩ ∧
      req.hostInfo = s.request.host_info.map (fun sp => ((bytes.val.take sp.end.val).drop
        sp.start.val).map (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte))) ∧
      req.headers.length = s.fields.val ∧
      ∀ k (hk : k < req.headers.length), ∃ row, s.rows.val[k]? = some row ∧
        (if row.start.val ≤ row.name_end.val ∧ row.name_end.val ≤ bytes.val.length then
          (bytes.val.take row.name_end.val).drop row.start.val else []).map
            (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte)) = req.headers[k].name ∧
        (if row.value_start.val ≤ row.value_end.val ∧ row.value_end.val ≤ bytes.val.length then
          (bytes.val.take row.value_end.val).drop row.value_start.val else []).map
            (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte)) = req.headers[k].value) ↔
    (req.method = rl.method ∧ req.target = rl.target ∧ req.version = rl.version ∧
      req.hostInfo = hostInfoOf rl.target fs ∧ req.headers = fs) := by
  have hm := hRH.method
  have ht := hRH.target
  have hv := hRH.version
  have hh := hRH.host
  have hfs := hRH.fields
  unfold Http1Rfc.spanOctets at hm ht hh
  unfold Http1Bridge.Head.specVersion at hv
  have hpt : parseTarget rl.method rl.target.render = some rl.target :=
    parseTarget_complete hvalid.2.1 hvalid.2.2.2
  have hrows : (Array.to_slice s.rows).val = s.rows.val := by simp [Array.to_slice]
  rw [hrows] at hfs
  have key : ∀ f g : Field, f.name = g.name → f.value = g.value → f = g := by
    intro f g h1 h2; cases f; cases g; simp_all
  constructor
  · rintro ⟨e1, e2, e3, e4, e5, e6⟩
    rw [hm] at e1
    rw [e1, ht, hpt] at e2
    simp only [Option.some.injEq] at e2
    refine ⟨e1, e2.symm, by rw [e3, ← hv], by rw [e4, ← hh], ?_⟩
    have hlen : req.headers.length = fs.length := by rw [e5, hfl]
    apply List.ext_getElem hlen
    intro k hk hk'
    obtain ⟨r1, hr1, n1, v1⟩ := e6 k hk
    obtain ⟨r2, hr2, n2, v2⟩ := hfs k hk'
    rw [hr1] at hr2
    simp only [Option.some.injEq] at hr2
    subst hr2
    rw [seg_eq] at n2 v2
    exact key _ _ (n1.symm.trans n2) (v1.symm.trans v2)
  · rintro ⟨e1, e2, e3, e4, rfl⟩
    refine ⟨by rw [e1, hm], by rw [e1, e2, ht, hpt], by rw [e3, ← hv], by rw [e4, ← hh],
      by rw [hfl], fun k hk => ?_⟩
    obtain ⟨r, hr, n, v⟩ := hfs k hk
    rw [seg_eq] at n v
    exact ⟨r, hr, n, v⟩

/-- A run that reads as `RequestOk` delivers the request `req` with `rest`
after it exactly when `readRequest` of the whole stream reads `req` to its end
with `rest` after it. -/
theorem delivered_iff {lim : Limits} {ch : Choices} {w : List U8}
    {outs : List (List U8 × Step × Decoder HEAD LINES)} (hR : RequestOk lim ch w outs)
    (hb : ∀ a ∈ outs, a.1.length ≤ Usize.max) (req : Request) (rest : Bytes) :
    Delivered ch outs req rest w ↔
      ∃ h, readRequest lim ch (specBytes w) = some (h, .done req.content req.trailers rest) ∧
        req = { h with content := req.content, trailers := req.trailers } := by
  unfold RequestOk at hR
  unfold readRequest
  cases hacc : acceptedHead lim ch (specBytes w) with
  | none =>
    rw [hacc] at hR
    constructor
    · rintro ⟨i, x, o, s, hi, hev, -⟩
      exact absurd hev (hR _ (List.mem_of_getElem? hi))
    · rintro ⟨h, hr, -⟩
      cases hr
  | some v =>
    obtain ⟨rl, fs, kind, ah⟩ := v
    rw [hacc] at hR
    obtain ⟨pre, x, o, s1, post, he, hpq, hev, hreads, htk, hbody⟩ := hR
    have hnq : ¬ Quiet o := fun h => by rw [h.1] at hev; cases hev
    obtain ⟨start, fls, -, hd, hf, -, -⟩ := acceptedHead_some hacc
    obtain ⟨hpl, -⟩ := (Http1Spec.Ref.decodeHead_some start fls rl fs).mp hd
    have hvalid := ((parseRequestLine_iff start rl).mp hpl).1
    have hx : x.length ≤ Usize.max := hb (x, o, s1) (by rw [he]; simp)
    obtain ⟨bytes, hoct, hRH, hfl⟩ := hreads (Slice.from x hx) (Slice.from_val x hx)
    have hHP := head_part_iff req hRH hfl hvalid
    -- the reading of the head over any slice of `x` is the one over `bytes`
    have hxs : ∀ (P : Slice U8 → Prop), (∀ xs : Slice U8, xs.val = x → ∃ bytes',
        http1.decoder.Decoder.octets s1 xs = ok bytes' ∧ P bytes') ↔ P bytes := by
      intro P
      constructor
      · intro h
        obtain ⟨b', hb', hp⟩ := h (Slice.from x hx) (Slice.from_val x hx)
        rw [hoct] at hb'
        simp only [Result.ok.injEq] at hb'
        rw [hb']
        exact hp
      · intro hp xs hxs
        have : xs = Slice.from x hx := Slice.ext _ _ (by rw [hxs, Slice.from_val])
        subst this
        exact ⟨bytes, hoct, hp⟩
    have hcod : req.headers = fs → ((∃ k, framingF ch ⟨true, [], 0, req.headers⟩ = .ok k ∧
        req.codings = codingsOf k) ↔ req.codings = codingsOf kind) := by
      rintro rfl
      constructor
      · rintro ⟨k, hk, hc⟩
        rw [hf] at hk
        cases hk
        exact hc
      · intro hc
        exact ⟨kind, hf, hc⟩
    have hgat : Feed.gathered contentOf outs = Feed.gathered contentOf post := by
      rw [he, Feed.gathered_append, gathered_quiet pre hpq, Feed.gathered_cons]
      simp [contentOf, hev]
    have htkn : Feed.taken took outs =
        Feed.taken took (pre ++ [(x, o, s1)]) ++ Feed.taken took post := by
      rw [he]; simp
    have hstops : ∀ a ∈ outs, a ∉ post → a.2.1.stop = none ∨ a = (x, o, s1) := by
      intro a ha hp
      rw [he] at ha
      simp only [List.mem_append, List.mem_cons] at ha
      rcases ha with ha | ha | ha
      · exact Or.inl (hpq a ha).2
      · exact Or.inr ha
      · exact absurd ha hp
    -- the body, as the last answer reads it
    have hBody : (∃ pre' z oz sz, outs = pre' ++ [(z, oz, sz)] ∧ oz.stop.isSome = true ∧
        ((oz.event = some .EndBody ∧ TrailersRead sz z req.trailers) ∨
          (oz.event = some .RequestHead ∧ req.trailers = [])) ∧
        specBytes (Feed.gathered contentOf outs) = req.content ∧
        specBytes (Feed.taken took outs) ++ rest = specBytes w) ↔
        bodyRun true (serverBody lim ch) kind ah = .done req.content req.trailers rest := by
      rcases hbody with ⟨hst, rfl, hrun⟩ | ⟨hst, r, hr, hbo⟩
      · rw [hrun]
        have hg0 : Feed.gathered contentOf outs = [] := by
          rw [hgat]; rfl
        constructor
        · rintro ⟨pre', z, oz, sz, he', -, htr, hc, ht⟩
          rw [he] at he'
          obtain ⟨rfl, rfl, rfl⟩ : z = x ∧ oz = o ∧ sz = s1 := by
            have := last_eq he'.symm
            simp only [Prod.mk.injEq] at this
            exact this
          have htrl : req.trailers = [] := by
            rcases htr with ⟨h1, -⟩ | ⟨-, h2⟩
            · rw [hev] at h1; cases h1
            · exact h2
          rw [hg0] at hc
          have hrest : rest = ah := by
            rw [htkn, Feed.taken_nil, List.append_nil, ← htk] at ht
            exact List.append_cancel_left ht
          rw [htrl, ← hc, hrest]
          rfl
        · intro hd'
          simp only [ChunkRun.done.injEq] at hd'
          obtain ⟨hc, htr, hrest⟩ := hd'
          refine ⟨pre, x, o, s1, by rw [he], hst, Or.inr ⟨hev, htr.symm⟩, by rw [hg0, ← hc]; rfl, ?_⟩
          rw [htkn, Feed.taken_nil, List.append_nil, ← hrest]
          exact htk
      · have hrw : specBytes (Feed.taken took outs) =
            specBytes (Feed.taken took (pre ++ [(x, o, s1)])) ++ specBytes (Feed.taken took post) := by
          rw [htkn, specBytes_app]
        have hwr : specBytes w = specBytes (Feed.taken took (pre ++ [(x, o, s1)])) ++ specBytes r := by
          rw [hr, htk]
        generalize hrun : bodyRun true (serverBody lim ch) kind ah = run at hbo
        cases run with
        | done c tr rest' =>
          obtain ⟨p2, z2, oz2, sz2, hp2, hs2, he2, htr2, hc2, ht2⟩ := hbo
          have hout : outs = (pre ++ (x, o, s1) :: p2) ++ [(z2, oz2, sz2)] := by
            rw [he, hp2]; simp
          have hz2 : z2.length ≤ Usize.max := hb (z2, oz2, sz2) (by rw [hout]; simp)
          constructor
          · rintro ⟨pre', z, oz, sz, he', -, htr, hc, ht⟩
            rw [hout] at he'
            obtain ⟨rfl, rfl, rfl⟩ : z = z2 ∧ oz = oz2 ∧ sz = sz2 := by
              have := last_eq he'.symm
              simp only [Prod.mk.injEq] at this
              exact this
            have htrl : req.trailers = tr := by
              rcases htr with ⟨-, h1⟩ | ⟨h2, -⟩
              · exact trailers_unique hz2 h1 htr2
              · rw [he2] at h2; cases h2
            rw [hgat, hc2] at hc
            have hrest : rest = rest' := by
              rw [hrw, hwr, ← ht2, List.append_assoc] at ht
              exact List.append_cancel_left (List.append_cancel_left ht)
            rw [htrl, hc, hrest]
          · intro hd'
            simp only [ChunkRun.done.injEq] at hd'
            obtain ⟨hc, htr, hrest⟩ := hd'
            refine ⟨_, z2, oz2, sz2, hout, hs2, Or.inl ⟨he2, htr ▸ htr2⟩, by rw [hgat, hc2, hc], ?_⟩
            rw [hrw, hwr, ← ht2, List.append_assoc, hrest]
        | more c =>
          obtain ⟨hns, -, -⟩ := hbo
          constructor
          · rintro ⟨pre', z, oz, sz, he', hs, -⟩
            have hm : (z, oz, sz) ∈ outs := by rw [he']; simp
            by_cases hp : (z, oz, sz) ∈ post
            · rw [hns _ hp] at hs; cases hs
            · rcases hstops _ hm hp with h | h
              · simp only at h; rw [h] at hs; cases hs
              · simp only [Prod.mk.injEq] at h
                obtain ⟨-, rfl, -⟩ := h
                rw [hst] at hs; cases hs
          · intro h; cases h
        | broken c e =>
          obtain ⟨p2, z2, oz2, sz2, e', hp2, -, he2, -⟩ := hbo
          constructor
          · rintro ⟨pre', z, oz, sz, he', -, htr, -⟩
            rw [he, hp2] at he'
            have := last_eq (show pre' ++ [(z, oz, sz)] = (pre ++ (x, o, s1) :: p2) ++ [(z2, oz2, sz2)]
              by rw [← he']; simp)
            simp only [Prod.mk.injEq] at this
            obtain ⟨-, rfl, -⟩ := this
            rcases htr with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [he2] at h1 <;> cases h1
          · intro h; cases h
    -- put together
    constructor
    · rintro ⟨i, x', o', s', hi, hev', hbefore, hhead, hcods, hlast⟩
      obtain ⟨-, rfl, rfl, rfl⟩ := first_same he hpq hnq hi
        (fun h => by rw [h.1] at hev'; cases hev') hbefore
      have hH := hHP.mp ((hxs _).mp hhead)
      obtain ⟨e1, e2, e3, e4, e5⟩ := hH
      have hc := (hcod e5).mp hcods
      have hB := hBody.mp (by
        obtain ⟨pre', z, oz, sz, h1, h2, h3, h4, h5⟩ := hlast
        exact ⟨pre', z, oz, sz, h1, h2, h3, by rw [← gathered_eq]; exact h4,
          by rw [← taken_eq]; exact h5⟩)
      refine ⟨_, by simp only [Option.map_some]; rw [hB], ?_⟩
      cases req
      simp only at e1 e2 e3 e4 e5 hc ⊢
      subst e1 e2 e3 e5 hc
      rw [e4]
    · rintro ⟨h, hh, hreq⟩
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hh
      obtain ⟨hh1, hh2⟩ := hh
      subst hh1
      have e1 : req.method = rl.method := by rw [hreq]
      have e2 : req.target = rl.target := by rw [hreq]
      have e3 : req.version = rl.version := by rw [hreq]
      have e4 : req.hostInfo = hostInfoOf rl.target fs := by rw [hreq]
      have e5 : req.headers = fs := by rw [hreq]
      have e6 : req.codings = codingsOf kind := by rw [hreq]
      obtain ⟨pre', z, oz, sz, h1, h2, h3, h4, h5⟩ := hBody.mpr hh2
      refine ⟨pre.length, x, o, s1, by rw [he]; simp, hev, ?_, (hxs _).mpr (hHP.mpr ⟨e1, e2, e3, e4, e5⟩),
        (hcod e5).mpr e6, pre', z, oz, sz, h1, h2, h3, by rw [gathered_eq]; exact h4,
        by rw [taken_eq]; exact h5⟩
      intro j y o' s' hj hy
      rw [he, List.getElem?_append_left hj] at hy
      exact hpq _ (List.mem_of_getElem? hy)

/-- Every answer of a run was given octets of one segment. -/
theorem answers_fit {d : Decoder HEAD LINES} {segs : List (List U8)}
    {outs : List (List U8 × Step × Decoder HEAD LINES)} {d' : Decoder HEAD LINES}
    (hrun : Runs d false [] segs outs d') (hsegs : ∀ x ∈ segs, x.length < Usize.max) :
    ∀ a ∈ outs, a.1.length ≤ Usize.max := by
  intro a ha
  obtain ⟨pre, post, he⟩ := List.append_of_mem ha
  obtain ⟨-, -, -, h⟩ := Feed.Feeds.split hrun pre a.1 a.2.1 a.2.2 post he
  rcases h with h | ⟨g, hg, h⟩
  · simp only [List.length_nil] at h; omega
  · have := hsegs g hg; omega

/-! ## A run exists -/

section Exists

open Http1Rfc.Lines Http1BridgeLinesFacts
open Http1Bridge (sb)

/-- A run exists from a request head for every cut of the rest of the stream,
when every call in a head returns (`hstep`) and the chunked trailer section
has an account (`hTP`). -/
theorem head_exists (lim : Limits) (ch : Choices) (hS : StrictServer ch)
    (hinv : ch.invalidTeUntilClose = false) (hka : ch.honorKeepAlive = true)
    {bd : http1.lines.Bounds}
    (S : Http1Rfc.ScanSpec LINES (srvLB lim) bd)
    (hHEAD : ∀ w n, n ≤ w.length → NoDec (srvLB lim) w n → n < HEAD.val)
    (hfit32 : lim.maxMethod + lim.maxTarget + lim.maxHeader + 15 < 4294967296)
    (hHu : HEAD.val < Usize.max) (dB : Decoder HEAD LINES)
    (hmcB : dB.config.max_content.val = ch.maxContent)
    (hstep : ∀ (d : Decoder HEAD LINES) q, Http1Rfc.HeadAt S d q → d.server = true →
      d.config = dB.config → ∀ x : Slice U8, x.val ≠ [] →
      ∃ o d1, http1.decoder.Decoder.step d x = ok (o, d1))
    (hTP : ∀ d1 : Decoder HEAD LINES, d1.state = .ChunkSize → d1.server = true →
      d1.config = dB.config → d1.after = .Next → d1.budget = dB.config.max_content →
      d1.trailer_bounds = dB.trailer_bounds →
      Nonempty (Http1DecoderChunked.TrailerPart (serverBody lim ch) d1)) :
    ∀ (n : Nat) (d : Decoder HEAD LINES) q (held : List U8) (segs : List (List U8)),
      2 * (held.length + (segs.map List.length).sum) + segs.length ≤ n →
      Http1Rfc.HeadAt S d q → d.server = true → d.config = dB.config →
      d.trailer_bounds = dB.trailer_bounds →
      held.length < Usize.max → (∀ x ∈ segs, x.length < Usize.max) →
      dB.config.limits.max_target.val = lim.maxTarget →
      dB.config.limits.max_method.val = lim.maxMethod →
      ∃ outs d', Runs d false held segs outs d'
  | 0, d, q, held, segs, hn, _, _, _, _, _, _, _, _ => by
    have h1 : held = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h2 : segs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h1 h2
    exact ⟨[], d, Feed.Feeds.idle d⟩
  | n + 1, d, q, held, segs, hn, hd, hsrv, hcfg, htb, hl0, hls, hT, hM => by
    by_cases hh : held = []
    · subst hh
      cases segs with
      | nil => exact ⟨[], d, Feed.Feeds.idle d⟩
      | cons seg segs =>
        obtain ⟨outs, d', hf⟩ := head_exists lim ch hS hinv hka S hHEAD hfit32 hHu dB hmcB hstep
          hTP n d q seg segs (by simp only [List.length_nil, List.map_cons, List.sum_cons,
            List.length_cons] at hn; omega) hd hsrv hcfg htb (hls seg (List.mem_cons_self ..))
          (fun x hx => hls x (List.mem_cons_of_mem _ hx)) hT hM
        exact ⟨outs, d', Feed.Feeds.arrive hf⟩
    · have hle : held.length ≤ Usize.max := by omega
      have hv : (Slice.from held hle).val = held := Slice.from_val held hle
      obtain ⟨o, d1, hc⟩ := hstep d q hd hsrv hcfg (Slice.from held hle) (by rw [hv]; exact hh)
      obtain ⟨hmo, hset⟩ := Http1Rfc.step_head lim ch hS hinv hka S hHEAD hfit32 d q hd hsrv
        (by rw [hcfg]; exact hT) (by rw [hcfg]; exact hM) (by rw [hcfg]; exact hmcB) _
        (by rw [hv]; exact hh) (by rw [hv]; exact hl0) hHu hc
      cases hso : Http1DecoderRun.stopped o with
      | true => exact ⟨_, _, Feed.Feeds.stop (Or.inl hh) hv hc hso⟩
      | false =>
        have hst : o.stop = none := by simpa [Http1DecoderRun.stopped] using hso
        by_cases hq : o.event = none
        · have hm : (ref (srvLB lim) (q ++ sb (Slice.from held hle))).out = .more := by
            apply Classical.byContradiction
            intro hnm
            exact (hset hnm).1 hq hst
          obtain ⟨-, -, htk, hd', hsrv', hcfg'⟩ := hmo hm
          obtain ⟨-, -, htb'⟩ := step_head_keeps d _ hd.state hc
          have hdrop : held.drop (took o) = [] := by
            rw [List.drop_eq_nil_iff, took, htk, hv]
          have hag : Http1DecoderRun.again o = false := by simp [Http1DecoderRun.again, hq]
          have hpos : 0 < held.length := List.length_pos_iff.mpr hh
          obtain ⟨outs, d', hf⟩ := head_exists lim ch hS hinv hka S hHEAD hfit32 hHu dB hmcB hstep
            hTP n d1 _ [] segs (by simp only [List.length_nil] at hn ⊢; omega) hd'
            (by rw [hsrv']; exact hsrv) (by rw [hcfg']; exact hcfg) (htb'.trans htb)
            (by simp; omega) hls hT hM
          rw [← hag, ← hdrop] at hf
          exact ⟨_, _, Feed.Feeds.step (Or.inl hh) hv hc hso hf⟩
        · rcases step_head_answer d _ hd.state hsrv hc with h | hev | h
          · exact absurd h.1 hq
          · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := step_request_enter d _ hd.state hsrv hc hev
            have hhl : (held.drop (took o)).length ≤ Usize.max := by simp; omega
            have hsg : ∀ g ∈ segs, g.length ≤ Usize.max := fun g hg => by
              have := hls g hg; omega
            have hbody : ∃ outs d', Runs d1 (Http1DecoderRun.again o) (held.drop (took o)) segs
                outs d' := by
              generalize hrk : d1.request.kind = rk at e6
              cases rk <;> simp only [Entered] at e6
              · rw [hst] at e6; cases e6
              · rw [hst] at e6; cases e6
              · rw [hst] at e6; cases e6
              · obtain ⟨hcs, hline, -⟩ := e6
                obtain ⟨TP⟩ := hTP d1 hcs e2 (e1.trans hcfg) e4 (by rw [e5, hcfg]) (e3.trans htb)
                exact (Http1DecoderChunked.chunked_runs _ d1 TP hcs hline
                  (by simp [serverBody, e5, hcfg, hmcB]) _ _ _ hhl hsg).1
              · exact (Http1DecoderRun.until_close_runs d1 e6.1 _ _ _ hhl hsg).1
              · rename_i len
                rcases e6 with ⟨-, h0⟩ | ⟨h0, hls', -⟩
                · rw [hst] at h0; cases h0
                · exact (Http1DecoderRun.length_runs d1 len (by omega) hls' _ _ _ hhl hsg).1
            obtain ⟨outs, d', hf⟩ := hbody
            exact ⟨_, _, Feed.Feeds.step (Or.inl hh) hv hc hso hf⟩
          · exact absurd hst h

/-- A run exists from a request decoder after `request()` for every cut of the
stream, when every call in a head returns and the chunked trailer section has
an account. -/
theorem request_exists (lim : Limits) (ch : Choices) (hS : StrictServer ch)
    (hinv : ch.invalidTeUntilClose = false) (hka : ch.honorKeepAlive = true)
    (d0 d : Decoder HEAD LINES) (hreq : http1.decoder.Decoder.impl.request d0 = ok d)
    (hsrv : d0.server = true)
    (hbnd : http1.decoder.bounds d0.config.limits true true = ok d0.head_bounds)
    (hfits : Http1BridgeDecoder.Fits d0.config.limits true HEAD.val LINES.val)
    (hHu : HEAD.val < Usize.max)
    (hT : d0.config.limits.max_target.val = lim.maxTarget)
    (hM : d0.config.limits.max_method.val = lim.maxMethod)
    (hH : d0.config.limits.max_header.val = lim.maxHeader)
    (hF : d0.config.limits.max_field_line.val = lim.maxFieldLine)
    (hmc : d0.config.max_content.val = ch.maxContent)
    (hstep : ∀ {bd : http1.lines.Bounds} (S : Http1Rfc.ScanSpec LINES (srvLB lim) bd)
      (d : Decoder HEAD LINES) q, Http1Rfc.HeadAt S d q → d.server = true →
      d.config = d0.config → ∀ x : Slice U8, x.val ≠ [] →
      ∃ o d1, http1.decoder.Decoder.step d x = ok (o, d1))
    (hTP : ∀ d1 : Decoder HEAD LINES, d1.state = .ChunkSize → d1.server = true →
      d1.config = d0.config → d1.after = .Next → d1.budget = d0.config.max_content →
      d1.trailer_bounds = d0.trailer_bounds →
      Nonempty (Http1DecoderChunked.TrailerPart (serverBody lim ch) d1))
    (segs : List (List U8)) (hsegs : ∀ x ∈ segs, x.length < Usize.max) :
    ∃ outs d', Runs d false [] segs outs d' := by
  have hB := Http1BridgeLines.bounds_shape d0.config.limits true true d0.head_bounds hbnd
  have hL := Http1BridgeLines.bounds_capacity d0.config.limits true true d0.head_bounds HEAD.val
    LINES.val hfits hbnd
  have heq := Http1Rfc.lbOf_server d0.config.limits d0.head_bounds lim hbnd hT hM hH hF
  have S := Http1Rfc.scanSpec_tracks d0.head_bounds hB hL
  rw [heq] at S
  obtain ⟨h1, -, h3, -, -, -⟩ := hfits
  obtain ⟨hd, hs, hc⟩ := Http1Rfc.request_headAt S d0 d rfl hreq
  have htb := request_keeps d0 d hreq
  have hHEAD : ∀ w n, n ≤ w.length → NoDec (srvLB lim) w n → n < HEAD.val := by
    intro w n hn hnd
    have := unsettled_le lim w n hn hnd
    omega
  exact head_exists lim ch hS hinv hka S hHEAD (by omega) hHu d0 hmc (hstep S) hTP _ d [] [] segs
    (le_refl _) hd (by rw [hs]; exact hsrv) hc htb (by simp; omega) hsegs hT hM

end Exists

open Http1Rfc.Lines in
/-- The server's decoder made by `Decoder::server config`, after `request()`,
for the limits `lim` and the strict choices `ch` its configuration implements,
given that every call in a head returns (`hstep`) and an account of the
chunked trailer section (`hTP`): every run delivers a whole request exactly
when `RecvRequest` receives it and none of the optional errors the server
raises applies. -/
theorem server_request_of (config : http1.head.Config) (d0 d : Decoder HEAD LINES)
    (hd0 : http1.decoder.Decoder.impl.server HEAD LINES config = ok (some d0))
    (hreq : http1.decoder.Decoder.impl.request d0 = ok d) (hHu : HEAD.val < Usize.max)
    (lim : Limits) (ch : Choices) (hS : StrictServer ch)
    (hinv : ch.invalidTeUntilClose = false) (hka : ch.honorKeepAlive = true)
    (hT : config.limits.max_target.val = lim.maxTarget)
    (hM : config.limits.max_method.val = lim.maxMethod)
    (hH : config.limits.max_header.val = lim.maxHeader)
    (hF : config.limits.max_field_line.val = lim.maxFieldLine)
    (hmc : config.max_content.val = ch.maxContent)
    (hTP : ∀ d1 : Decoder HEAD LINES, d1.state = .ChunkSize → d1.server = true →
      d1.config = d0.config → d1.after = .Next → d1.budget = d0.config.max_content →
      d1.trailer_bounds = d0.trailer_bounds →
      ∃ TP : Http1DecoderChunked.TrailerPart (serverBody lim ch) d1,
        ∀ P C x o d2, TP.Done P C x o d2 → ChunkDone (serverBody lim ch) P C x o d2)
    (hstep : ∀ {bd : http1.lines.Bounds} (S : Http1Rfc.ScanSpec LINES (srvLB lim) bd)
      (d1 : Decoder HEAD LINES) q, Http1Rfc.HeadAt S d1 q → d1.server = true →
      d1.config = d0.config → ∀ x : Slice U8, x.val ≠ [] →
      ∃ o d2, http1.decoder.Decoder.step d1 x = ok (o, d2))
    (segs : List (List U8)) (hsegs : ∀ x ∈ segs, x.length < Usize.max)
    (tctx : TargetContext) (conn : ConnEnd) :
    (∃ outs d', Runs d false [] segs outs d') ∧
    ∀ outs d', Runs d false [] segs outs d' → ∀ (req : Request) (rest : Bytes),
      Delivered ch outs req rest segs.flatten ↔
        RecvRequest lim ch (specBytes segs.flatten) conn req rest
          (closeRequired ch req.version req.headers) ∧
        ∀ e ∈ serverOptional, ¬ RequestErrorAt lim ch isChunked tctx (specBytes segs.flatten) conn e := by
  obtain ⟨hsrv, hcfg, hbnd, -, hfits⟩ := server_made config d0 hd0
  subst hcfg
  refine ⟨request_exists lim ch hS hinv hka d0 d hreq hsrv hbnd hfits hHu hT hM hH hF hmc
    (fun S d1 q h1 h2 h3 => hstep S d1 q h1 h2 h3)
    (fun d1 h1 h2 h3 h4 h5 h6 => (hTP d1 h1 h2 h3 h4 h5 h6).elim fun TP _ => ⟨TP⟩) segs hsegs,
    fun outs d' hrun req rest => ?_⟩
  have hR := request_reads lim ch hS hinv hka d0 d hreq hsrv hbnd hfits hHu hT hM hH hF hmc hTP
    hsegs hrun
  rw [delivered_iff hR (answers_fit hrun hsegs) req rest]
  exact readRequest_done_iff hS tctx conn _ req rest

end Http1DecoderRequest

#print axioms Http1DecoderRequest.request_reads
#print axioms Http1DecoderRequest.delivered_iff
#print axioms Http1DecoderRequest.server_request_of
