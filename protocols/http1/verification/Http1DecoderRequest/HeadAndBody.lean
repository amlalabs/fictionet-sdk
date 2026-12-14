import Http1DecoderHeadScan
import Http1DecoderHeadTotal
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
    (hh : held.length < Usize.max) (hsg : ∀ seg ∈ segs, seg.length < Usize.max)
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


end Http1DecoderRequest
