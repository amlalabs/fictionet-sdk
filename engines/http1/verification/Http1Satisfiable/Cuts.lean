import Http1Satisfiable.Position

/-!
# The engine takes content in any cut

RFC 9112 2.2, 6.3, 7.1: content is a sequence of octets, and where it is cut
carries no meaning. `CodecFeeds` gives the inputs of a decoder's report with
the content in any cut (`Recut`). This file keeps the earlier exact form and
relates the two:

* `codecFeeds_of_exact`, `offered_of_exact`: the exact form implies the present
  one for a report with no empty content event, which the codec obligations
  require (`request_content_nonempty`, `response_content_nonempty`).
* `exact_feeds_reject_recut`: a reader fed whole segments reports the content
  so far as one event. After the engine took the first octet from its first
  report, the present `Offered` gives the second octet; the exact form gives
  nothing.
* `codecFeeds_split`, `offered_shorter_cut`: every nonempty start of an offered
  content input is offered too.
-/

namespace HttpSpec.Interface

open Http1Spec.Interface

set_option autoImplicit false

/-! ## The earlier exact form -/

/-- The earlier `CodecFeeds`: the image of the report's events in the report's
own cut. The end of the feed is as in `CodecFeeds`. -/
def CodecFeedsExact (dcfg : DecoderConfig) (dec : Decoder) (server : Bool) (side : Option Side)
    (bytes : Bytes) (conn : Http1Spec.ConnEnd) (inputs : List Input) : Prop :=
  match side with
  | some side =>
    let rep := dec.read dcfg side bytes conn
    ∃ blanks evs eof, blanks ≤ dcfg.choices.emptyLinesBefore server ∧
      Http1Spec.Each2 (CodecInput side) rep.events evs ∧
      (if conn ≠ .open ∧ rep.stop = some .close then
        ∃ i, EofInput conn (rep.events.isEmpty && !bytes.isEmpty) i ∧ eof = [i]
       else if rep.stop = some .close ∧ stoppedInBody side rep.events = true then
        eof = [.brokenBody .incomplete]
       else eof = []) ∧
      inputs = List.replicate blanks .blank ++ evs ++ eof
  | none =>
    (bytes ≠ [] ∧ inputs = [.extra bytes]) ∨
    (bytes = [] ∧ conn ≠ .open ∧ ∃ i, EofInput conn false i ∧ inputs = [i])

/-- The earlier `Offered`, over `CodecFeedsExact`. -/
def OfferedExact (dcfg : DecoderConfig) (dec : Decoder) (s : State) (w : Wire) (i : Input) : Prop :=
  match s.read with
  | .head | .body _ => ∃ ins, CodecFeedsExact dcfg dec s.server (w.sideIn s) w.input w.conn ins ∧
      w.taken ++ [i] <+: ins
  | .discard => (∃ d, d ≠ [] ∧ d <:+: w.input ∧ i = .content d) ∨
      (w.conn ≠ .open ∧ ∃ l, EofInput w.conn l i)
  | .paused => w.conn ≠ .open ∧ ∃ l, EofInput w.conn l i
  | .ended => False

/-- The exact form implies the present one when the report has no empty content
event. -/
theorem codecFeeds_of_exact {dcfg : DecoderConfig} {dec : Decoder} {server : Bool}
    {side : Option Side} {bytes : Bytes} {conn : Http1Spec.ConnEnd} {inputs : List Input}
    (hne : ∀ sd, side = some sd → ∀ d, Event.content d ∈ (dec.read dcfg sd bytes conn).events → d ≠ [])
    (h : CodecFeedsExact dcfg dec server side bytes conn inputs) :
    CodecFeeds dcfg dec server side bytes conn inputs := by
  cases side with
  | none =>
    rcases h with ⟨hne, rfl⟩ | h
    · exact .inl ⟨bytes, hne, List.prefix_refl _, rfl⟩
    · exact .inr h
  | some sd =>
    obtain ⟨blanks, evs, eof, hb, he2, heof, rfl⟩ := h
    exact ⟨blanks, _, evs, eof, hb, ⟨rfl, hne sd rfl⟩, he2, heof, rfl⟩

theorem offered_of_exact {dcfg : DecoderConfig} {dec : Decoder} {s : State} {w : Wire} {i : Input}
    (hne : ∀ sd, w.sideIn s = some sd →
      ∀ d, Event.content d ∈ (dec.read dcfg sd w.input w.conn).events → d ≠ [])
    (h : OfferedExact dcfg dec s w i) : Offered dcfg dec s w i := by
  unfold OfferedExact at h
  unfold Offered
  generalize s.read = rs at h ⊢
  cases rs <;> dsimp only at h ⊢
  · obtain ⟨ins, hf, hp⟩ := h
    exact ⟨ins, codecFeeds_of_exact hne hf, hp⟩
  · obtain ⟨ins, hf, hp⟩ := h
    exact ⟨ins, codecFeeds_of_exact hne hf, hp⟩
  · exact h
  · exact h

/-- The content events of a body's events are never empty. -/
theorem evShape_content_nonempty {kind : BodyKind} {stop : Option Http1Spec.After}
    {evs : List Event} (h : EvShape kind stop evs) : ∀ d, Event.content d ∈ evs → d ≠ [] := by
  obtain ⟨pieces, tail, rfl, hne, _, _, ht, _⟩ := h
  intro d hd
  rcases List.mem_append.mp hd with hd | hd
  · obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hd
    cases hpe
    exact hne _ hp
  · rcases ht with rfl | ⟨t, rfl, _⟩ | ⟨⟨e, rfl⟩ | rfl, _⟩ <;> simp at hd

/-- A server decoder that meets its obligations reports no empty content. -/
theorem request_content_nonempty {dcfg : DecoderConfig} {dec : Decoder} {ε : Type}
    {enc : Encoder ε} (hco : CodecObligations dec dcfg true enc) (input : Bytes)
    (conn : Http1Spec.ConnEnd) :
    ∀ d, Event.content d ∈ (dec.read dcfg .request input conn).events → d ≠ [] := by
  obtain ⟨seen, conn', _, hrep⟩ := hco.request rfl input conn
  generalize dec.read dcfg .request input conn = rep at hrep ⊢
  unfold RequestReportOk at hrep
  generalize rep.events = E at hrep
  intro d hd
  cases E with
  | nil => cases hd
  | cons ev evs =>
    cases ev with
    | requestHead r kind =>
      obtain ⟨_, _, hhead, hbody⟩ := hrep
      obtain ⟨_, fs, _, _, hfr, _, _⟩ := id hhead
      have hk := framing_reqKind hfr
      have hsh : EvShape kind rep.stop evs := by
        refine req_evShape hk ?_ hbody
        rintro c t rest ⟨close, hacc⟩ n rfl
        exact Http1Spec.server_whole_length hhead hacc
      rcases List.mem_cons.mp hd with hd | hd
      · cases hd
      · exact evShape_content_nonempty hsh d hd
    | rejectedRequest r kind e =>
      obtain ⟨⟨_, _, _, _, _, _, _, hfr, _⟩, hbody⟩ := hrep
      have hk := framing_reqKind hfr
      have hsh : EvShape kind rep.stop evs := by
        refine req_evShape hk ?_ hbody
        rintro c t rest ⟨⟨_, _, _, _, _, hrb⟩, _⟩ n rfl
        exact Http1Spec.readBody_length hrb
      rcases List.mem_cons.mp hd with hd | hd
      · cases hd
      · exact evShape_content_nonempty hsh d hd
    | rejectedHead e m =>
      obtain ⟨_, rfl, _⟩ := hrep
      simp at hd
    | unsafeRequest m =>
      obtain ⟨_, rfl, _⟩ := hrep
      simp at hd
    | responseHead _ _ => exact absurd hrep (by simp)
    | rejectedResponse _ => exact absurd hrep (by simp)
    | content _ => exact absurd hrep (by simp)
    | endBody _ => exact absurd hrep (by simp)
    | brokenBody _ => exact absurd hrep (by simp)
    | unsafeTrailers => exact absurd hrep (by simp)

/-- A client decoder that meets its obligations reports no empty content. -/
theorem response_content_nonempty {dcfg : DecoderConfig} {dec : Decoder} {ε : Type}
    {enc : Encoder ε} (hco : CodecObligations dec dcfg false enc) (m : Bytes) (fs : List Field)
    (input : Bytes) (conn : Http1Spec.ConnEnd) :
    ∀ d, Event.content d ∈ (dec.read dcfg (.response m fs) input conn).events → d ≠ [] := by
  obtain ⟨seen, conn', _, hrep⟩ := hco.response rfl m fs input conn
  generalize dec.read dcfg (.response m fs) input conn = rep at hrep ⊢
  unfold ResponseReportOk at hrep
  generalize rep.events = E at hrep
  intro d hd
  cases E with
  | nil => cases hd
  | cons ev evs =>
    cases ev with
    | responseHead r kind =>
      obtain ⟨_, _, hhead, hbody⟩ := hrep
      rcases List.mem_cons.mp hd with hd | hd
      · cases hd
      · exact evShape_content_nonempty (resp_evShape hhead hbody) d hd
    | rejectedResponse f =>
      obtain ⟨rfl, _⟩ := hrep
      simp at hd
    | requestHead _ _ => exact absurd hrep (by simp)
    | rejectedRequest _ _ _ => exact absurd hrep (by simp)
    | rejectedHead _ _ => exact absurd hrep (by simp)
    | unsafeRequest _ => exact absurd hrep (by simp)
    | content _ => exact absurd hrep (by simp)
    | endBody _ => exact absurd hrep (by simp)
    | brokenBody _ => exact absurd hrep (by simp)
    | unsafeTrailers => exact absurd hrep (by simp)

/-! ## A reader the exact form leaves stuck -/

/-- A reader fed whole segments (`Http1Spec.Interface.segmentReader`) has
received two octets of a body and reports them as one content event. The
engine took the first octet from the earlier report. The present `Offered`
gives the second octet. The exact form gives nothing: the inputs taken are no
prefix of the report's own cut. -/
theorem exact_feeds_reject_recut (dcfg : DecoderConfig) (r : Request) (kind : BodyKind)
    (s : State) (rd : Receiving) (hr : s.read = .body rd) :
    let dec := segmentReader (.requestHead r kind)
    let w : Wire := ⟨[1, 2], .open, some .request, [.requestHead r kind, .content [1]]⟩
    Offered dcfg dec s w (.content [2]) ∧ ¬ ∃ i, OfferedExact dcfg dec s w i := by
  intro dec w
  have hside : w.sideIn s = some .request := by
    show (if w.taken = [] then DecoderSide s else w.side) = _
    rw [ite_eq_right (by simp [w])]
  have hev : (dec.read dcfg .request w.input w.conn).events =
      [.requestHead r kind, .content [1, 2]] := rfl
  have hstop : (dec.read dcfg .request w.input w.conn).stop = none := rfl
  constructor
  · unfold Offered
    rw [hr]
    refine ⟨[.requestHead r kind, .content [1], .content [2]], ?_, List.prefix_refl _⟩
    rw [hside]
    refine ⟨0, [.requestHead r kind, .content [1], .content [2]], _, [], Nat.zero_le _, ⟨?_, ?_⟩,
      .cons (.requestHead r kind) (.cons (.content _ _) (.cons (.content _ _) .nil)), ?_, rfl⟩
    · rw [hev]
      exact (joinContent_split [.requestHead r kind] [1] [2] []).symm
    · intro d hd
      simp only [List.mem_cons, reduceCtorEq, Event.content.injEq, List.not_mem_nil, or_false,
        false_or] at hd
      rcases hd with rfl | rfl <;> simp
    · rw [ite_eq_right (by simp [w]), ite_eq_right (by rw [hstop]; simp)]
  · rintro ⟨i, h⟩
    unfold OfferedExact at h
    rw [hr] at h
    obtain ⟨ins, hf, hp⟩ := h
    rw [hside] at hf
    obtain ⟨blanks, evs, eof, _, he2, heof, rfl⟩ := hf
    rw [hev] at he2
    cases he2 with
    | cons h1 h2 =>
    cases h1
    cases h2 with
    | cons h3 h4 =>
    cases h3
    cases h4
    have hp' : [Input.requestHead r kind, .content [1]] <+:
        List.replicate blanks Input.blank ++ [.requestHead r kind, .content [1, 2]] ++ eof :=
      (List.prefix_append _ _).trans hp
    cases blanks with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, List.cons_append] at hp'
      have h2 := (List.cons_prefix_cons.mp (List.cons_prefix_cons.mp hp').2).1
      cases h2
    | succ b =>
      simp only [List.replicate_succ, List.cons_append] at hp'
      cases (List.cons_prefix_cons.mp hp').1

/-! ## Shorter cuts -/

theorem each2_split_right {α β : Type} {r : α → β → Prop} {as : List α} {b1 : List β} {y : β}
    {b2 : List β} (h : Http1Spec.Each2 r as (b1 ++ y :: b2)) :
    ∃ a1 x a2, as = a1 ++ x :: a2 ∧ Http1Spec.Each2 r a1 b1 ∧ r x y ∧ Http1Spec.Each2 r a2 b2 := by
  induction b1 generalizing as with
  | nil =>
    cases h with
    | cons hxy hrest => exact ⟨[], _, _, rfl, .nil, hxy, hrest⟩
  | cons b bs ih =>
    cases h with
    | cons hab hrest =>
      obtain ⟨a1, x, a2, rfl, h1, hx, h2⟩ := ih hrest
      exact ⟨_ :: a1, x, a2, rfl, .cons hab h1, hx, h2⟩

theorem each2_join {α β : Type} {r : α → β → Prop} {a1 a2 : List α} {b1 b2 : List β}
    (h1 : Http1Spec.Each2 r a1 b1) (h2 : Http1Spec.Each2 r a2 b2) :
    Http1Spec.Each2 r (a1 ++ a2) (b1 ++ b2) := by
  induction h1 with
  | nil => exact h2
  | cons hab _ ih => exact .cons hab ih

/-- Where an element sits in a list of three parts, when it is in neither the
first nor the last. -/
theorem middle_split {α : Type} {A evs eof pre post : List α} {c : α} (hA : c ∉ A)
    (hE : c ∉ eof) (h : A ++ evs ++ eof = pre ++ c :: post) :
    ∃ e1 e2, evs = e1 ++ c :: e2 ∧ pre = A ++ e1 ∧ post = e2 ++ eof := by
  induction A generalizing pre with
  | nil =>
    simp only [List.nil_append] at h ⊢
    induction evs generalizing pre with
    | nil =>
      simp only [List.nil_append] at h
      exact absurd (by rw [h]; simp) hE
    | cons x xs ih =>
      cases pre with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨[], xs, rfl, rfl, rfl⟩
      | cons y pre' =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, h⟩ := h
        obtain ⟨e1, e2, h1, h2, h3⟩ := ih h
        exact ⟨x :: e1, e2, by rw [h1]; rfl, by rw [h2], h3⟩
  | cons a A' ih =>
    cases pre with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      exact absurd (by rw [h.1]; exact List.mem_cons_self) hA
    | cons y pre' =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨e1, e2, h1, h2, h3⟩ := ih (fun hc => hA (List.mem_cons_of_mem _ hc)) h
      exact ⟨e1, e2, h1, by rw [h2]; rfl, h3⟩

theorem codecInput_content {side : Side} {ev : Event} {d : Bytes}
    (h : CodecInput side ev (.content d)) : ev = .content d := by
  cases h; rfl

/-- A content input of the lower layer's inputs can be cut in two nonempty
pieces: the result is again the lower layer's inputs for the same octets. -/
theorem codecFeeds_split {dcfg : DecoderConfig} {dec : Decoder} {server : Bool}
    {side : Option Side} {bytes : Bytes} {conn : Http1Spec.ConnEnd} {pre post : List Input}
    {d1 d2 : Bytes} (h1 : d1 ≠ []) (h2 : d2 ≠ [])
    (hf : CodecFeeds dcfg dec server side bytes conn (pre ++ .content (d1 ++ d2) :: post)) :
    CodecFeeds dcfg dec server side bytes conn (pre ++ .content d1 :: .content d2 :: post) := by
  cases side with
  | none =>
    exfalso
    have hone : ∀ x : Input, pre ++ .content (d1 ++ d2) :: post = [x] → x = .content (d1 ++ d2) := by
      intro x hx
      cases pre with
      | nil => cases hx; rfl
      | cons y ys =>
        have hl := congrArg List.length hx
        simp at hl
    rcases hf with ⟨_, _, _, hx⟩ | ⟨_, _, i, hi, hx⟩
    · cases hone _ hx
    · have := hone _ hx
      subst this
      cases hi
  | some sd =>
    obtain ⟨blanks, cut, evs, eof, hb, hrc, he2, heof, heq⟩ := hf
    have hA : Input.content (d1 ++ d2) ∉ List.replicate blanks Input.blank := by
      intro hm
      cases (List.mem_replicate.mp hm).2
    have hE : Input.content (d1 ++ d2) ∉ eof := by
      intro hm
      split at heof
      · obtain ⟨i, hi, rfl⟩ := heof
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        subst hm
        cases hi
      · split at heof <;> rw [heof] at hm <;> simp at hm
    obtain ⟨e1, e2, rfl, rfl, rfl⟩ := middle_split hA hE heq.symm
    obtain ⟨c1, y, c2, rfl, hc1, hy, hc2⟩ := each2_split_right he2
    have hy' := codecInput_content hy
    subst hy'
    refine ⟨blanks, c1 ++ .content d1 :: .content d2 :: c2, e1 ++ .content d1 :: .content d2 :: e2,
      eof, hb, ⟨?_, ?_⟩, each2_join hc1 (.cons (.content sd d1) (.cons (.content sd d2) hc2)), heof,
      by simp⟩
    · rw [← hrc.1]
      exact (joinContent_split c1 d1 d2 c2).symm
    · intro d hd
      rcases List.mem_append.mp hd with hd | hd
      · exact hrc.2 d (List.mem_append_left _ hd)
      · rcases List.mem_cons.mp hd with hd | hd
        · cases hd; exact h1
        · rcases List.mem_cons.mp hd with hd | hd
          · cases hd; exact h2
          · exact hrc.2 d (List.mem_append_right _ (List.mem_cons_of_mem _ hd))

/-- Every nonempty start of an offered content input is offered too. The lower
layer has no cut of its own to insist on: an engine with room for fewer octets
is offered a shorter piece (RFC 9112 2.2, 6.3, 7.1, 9.5). -/
theorem offered_shorter_cut {dcfg : DecoderConfig} {dec : Decoder} {s : State} {w : Wire}
    {d1 d2 : Bytes} (h1 : d1 ≠ []) (h : Offered dcfg dec s w (.content (d1 ++ d2))) :
    Offered dcfg dec s w (.content d1) := by
  by_cases h2 : d2 = []
  · subst h2; simpa using h
  have key : (∃ ins, CodecFeeds dcfg dec s.server (w.sideIn s) w.input w.conn ins ∧
      w.taken ++ [.content (d1 ++ d2)] <+: ins) →
      ∃ ins, CodecFeeds dcfg dec s.server (w.sideIn s) w.input w.conn ins ∧
        w.taken ++ [.content d1] <+: ins := by
    rintro ⟨ins, hf, more, rfl⟩
    rw [List.append_assoc, List.singleton_append] at hf
    exact ⟨_, codecFeeds_split h1 h2 hf, .content d2 :: more, by simp⟩
  unfold Offered at h ⊢
  generalize s.read = rs at h ⊢
  cases rs <;> dsimp only at h ⊢
  · exact key h
  · exact key h
  · obtain ⟨_, l, hi⟩ := h
    obtain ⟨c, hc⟩ := eofInput_eof hi
    cases hc
  · rcases h with ⟨d, _, hinf, hd⟩ | ⟨_, l, hi⟩
    · cases hd
      exact .inl ⟨d1, h1, (List.prefix_append d1 d2).isInfix.trans hinf, rfl⟩
    · obtain ⟨c, hc⟩ := eofInput_eof hi
      cases hc

#print axioms codecFeeds_of_exact
#print axioms offered_of_exact
#print axioms request_content_nonempty
#print axioms response_content_nonempty
#print axioms exact_feeds_reject_recut
#print axioms codecFeeds_split
#print axioms offered_shorter_cut

end HttpSpec.Interface
