import Http1Satisfiable.Parse
import Http1ContentCuts

/-!
# What the lower layer can give the engine

From the codec obligations (`Http1Spec.Interface.CodecObligations`), the
inputs `CodecFeeds` gives for one message have a fixed shape: empty lines, then
one head, then content pieces, then at most one end of the body or one body
error, then possibly the end of the stream. A Content-Length body never gets
more content than its length, and ends exactly at it (RFC 9112 6.3, 7.1, 8).
The content comes in any cut (`Recut`), and the shape does not depend on the
cut: it speaks of the octets of the pieces, never of the pieces themselves.
-/

namespace HttpSpec.Interface

open Http1Spec.Interface

set_option autoImplicit false

/-! ## Shapes -/

/-- `k` ignored empty lines. -/
def Blanks (k : Nat) : List Input := List.replicate k .blank

def NoBlank (l : List Input) : Prop := ∀ x ∈ l, x ≠ .blank

/-- RFC 9112 6.3: a request is never a tunnel, a switch, or delimited by the
close. -/
def ReqKind (k : BodyKind) : Prop := k ≠ .tunnel ∧ k ≠ .switched ∧ closeDelimited k = false

/-- RFC 9112 6.3 items 1-2, RFC 9110 7.8, 15.2: the kind of a response to the
request of `e`, by its status. -/
def RespKind (e : Exchange) (r : Response) (kind : BodyKind) : Prop :=
  (informational r.status = true ∧ r.status ≠ 101 ∧ kind = .none) ∨
  (r.status = 101 ∧ kind = .switched) ∨
  (e.request.method = bytes "CONNECT" ∧ 200 ≤ r.status ∧ r.status < 300 ∧ kind = .tunnel) ∨
  (informational r.status = false ∧ kind ≠ .tunnel ∧ kind ≠ .switched ∧
    connectSuccess e.request r.status = false)

/-- The inputs after a head of this kind. -/
def BodyShape (kind : BodyKind) (stop : Option Http1Spec.After) (ins : List Input) : Prop :=
  ∃ pieces tail, ins = pieces.map Input.content ++ tail ∧ (∀ p ∈ pieces, p ≠ []) ∧
    (∀ n, kind = .length n → (Http1Spec.concat pieces).length ≤ n) ∧
    (headOnly kind = true → pieces = [] ∧ tail = []) ∧
    (tail = [] ∨ (∃ t, tail = [.endBody t] ∧ CanEnd kind (Http1Spec.concat pieces).length t) ∨
      ((∃ x, tail = [.brokenBody x]) ∧ headOnly kind = false)) ∧
    (∀ rest, stop = some (.next rest) → headOnly kind = true ∨ ∃ t, tail = [.endBody t])

/-- The same shape over decoder events. -/
def EvShape (kind : BodyKind) (stop : Option Http1Spec.After) (evs : List Event) : Prop :=
  ∃ pieces tail, evs = pieces.map Event.content ++ tail ∧ (∀ p ∈ pieces, p ≠ []) ∧
    (∀ n, kind = .length n → (Http1Spec.concat pieces).length ≤ n) ∧
    (headOnly kind = true → pieces = [] ∧ tail = []) ∧
    (tail = [] ∨ (∃ t, tail = [.endBody t] ∧ CanEnd kind (Http1Spec.concat pieces).length t) ∨
      (((∃ e, tail = [.brokenBody e]) ∨ tail = [.unsafeTrailers]) ∧ headOnly kind = false)) ∧
    (∀ rest, stop = some (.next rest) → headOnly kind = true ∨ ∃ t, tail = [.endBody t])

/-! ## Lists -/

theorem each2_append {α β : Type} {r : α → β → Prop} {as bs : List α} {cs : List β}
    (h : Http1Spec.Each2 r (as ++ bs) cs) :
    ∃ c1 c2, cs = c1 ++ c2 ∧ Http1Spec.Each2 r as c1 ∧ Http1Spec.Each2 r bs c2 := by
  induction as generalizing cs with
  | nil => exact ⟨[], cs, rfl, .nil, h⟩
  | cons a as ih =>
    cases h with
    | cons hab hrest =>
      obtain ⟨c1, c2, rfl, h1, h2⟩ := ih hrest
      exact ⟨_ :: c1, c2, rfl, .cons hab h1, h2⟩

theorem each2_content {side : Side} {pieces : List Bytes} {cs : List Input}
    (h : Http1Spec.Each2 (CodecInput side) (pieces.map Event.content) cs) :
    cs = pieces.map Input.content := by
  induction pieces generalizing cs with
  | nil => cases h; rfl
  | cons p ps ih =>
    cases h with
    | cons hab hrest =>
      cases hab
      rw [ih hrest]; rfl

theorem codecInput_not_blank {side : Side} {ev : Event} {i : Input}
    (h : CodecInput side ev i) : i ≠ .blank := by
  cases h <;> simp

theorem each2_noBlank {side : Side} {evs : List Event} {ins : List Input}
    (h : Http1Spec.Each2 (CodecInput side) evs ins) : NoBlank ins := by
  induction h with
  | nil => intro x hx; cases hx
  | cons hab _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact codecInput_not_blank hab
    · exact ih x hx

theorem concat_eq_nil {pieces : List Bytes} (hne : ∀ p ∈ pieces, p ≠ [])
    (h : Http1Spec.concat pieces = []) : pieces = [] := by
  cases pieces with
  | nil => rfl
  | cons p ps =>
    simp only [Http1Spec.concat, List.foldr_cons, List.append_eq_nil_iff] at h
    exact absurd h.1 (hne p List.mem_cons_self)

theorem concat_append (a b : List Bytes) :
    Http1Spec.concat (a ++ b) = Http1Spec.concat a ++ Http1Spec.concat b := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [Http1Spec.concat, List.foldr_cons] at ih ⊢; rw [ih]

theorem concat_prefix_length {a b : List Bytes} (h : a <+: b) :
    (Http1Spec.concat a).length ≤ (Http1Spec.concat b).length := by
  obtain ⟨c, rfl⟩ := h
  rw [concat_append]; simp

/-! ## Content prefixes -/

theorem bodyContentPrefix_facts {ch : Http1Spec.Choices} {kind : BodyKind} {ah c : Bytes}
    (h : Http1Spec.Interface.BodyContentPrefix ch kind ah c) :
    (∀ n, kind = .length n → c.length ≤ n) ∧ (headOnly kind = true → c = []) := by
  cases kind with
  | none => exact ⟨fun _ h => (by cases h), fun _ => h⟩
  | tunnel => exact ⟨fun _ h => (by cases h), fun _ => h⟩
  | switched => exact ⟨fun _ h => (by cases h), fun _ => h⟩
  | chunked _ => exact ⟨fun _ h => (by cases h), fun h => (by simp [headOnly] at h)⟩
  | untilClose _ => exact ⟨fun _ h => (by cases h), fun h => (by simp [headOnly] at h)⟩
  | untilCloseOpaque => exact ⟨fun _ h => (by cases h), fun h => (by simp [headOnly] at h)⟩
  | length m =>
    have hp : c <+: ah.take m := h
    refine ⟨fun n hn => ?_, fun ho => ?_⟩
    · cases hn
      exact Nat.le_trans hp.length_le (List.length_take_le _ _)
    · cases m with
      | zero => simpa using hp
      | succ k => cases ho

theorem requestContentPrefix_facts {cfg : DecoderConfig} {input : Bytes} {kind : BodyKind}
    {c : Bytes} (h : RequestContentPrefix cfg input kind c) :
    (∀ n, kind = .length n → c.length ≤ n) ∧ (headOnly kind = true → c = []) := by
  obtain ⟨_, _, _, _, _, hb⟩ := h
  exact bodyContentPrefix_facts hb

theorem responseContentPrefix_facts {cfg : DecoderConfig} {method input : Bytes} {kind : BodyKind}
    {c : Bytes} (h : ResponseContentPrefix cfg method input kind c) :
    (∀ n, kind = .length n → c.length ≤ n) ∧ (headOnly kind = true → c = []) := by
  obtain ⟨_, _, _, _, _, hb⟩ := h
  exact bodyContentPrefix_facts hb

/-- Content events whose octets come from the wire. -/
theorem evShape_content {kind : BodyKind} {stop : Option Http1Spec.After} {c : Bytes} {evs : List Event}
    (h : ContentEvents c evs) (hb : ∀ n, kind = .length n → c.length ≤ n)
    (hh : headOnly kind = true → c = []) (hs : ∀ rest, stop ≠ some (.next rest)) :
    EvShape kind stop evs := by
  obtain ⟨pieces, hne, rfl, rfl⟩ := h
  refine ⟨pieces, [], by simp, hne, hb, fun ho => ⟨concat_eq_nil hne (hh ho), rfl⟩, .inl rfl, ?_⟩
  intro rest hr; exact absurd hr (hs rest)

theorem canEnd_of {kind : BodyKind} {c : Bytes} {t : List Field} (hh : headOnly kind = false)
    (hc : toClose kind = false) (hl : ∀ n, kind = .length n → c.length = n ∧ t = []) :
    CanEnd kind c.length t := by
  cases kind with
  | length n => exact hl n rfl
  | chunked _ => trivial
  | none => cases hh
  | tunnel => cases hh
  | switched => cases hh
  | untilClose _ => cases hc
  | untilCloseOpaque => cases hc

/-! ## Other cuts of a report -/

theorem recut_nil {cut : List Event} (h : Recut [] cut) : cut = [] :=
  joinContent_eq_nil.mp h.1

theorem recut_of_nil {evs : List Event} (h : Recut evs []) : evs = [] :=
  joinContent_eq_nil.mp h.1.symm

/-- An event that is not content is in every cut, at its place. -/
theorem recut_cons_other {x : Event} {evs cut : List Event} (hx : x.isContent = false)
    (h : Recut (x :: evs) cut) : ∃ cut0, cut = x :: cut0 ∧ Recut evs cut0 := by
  obtain ⟨hj, hne⟩ := h
  rw [joinContent_other evs hx] at hj
  obtain ⟨cut0, rfl, hj0⟩ := joinContent_eq_other_cons hx hj
  exact ⟨cut0, rfl, hj0, fun d hd => hne d (List.mem_cons_of_mem _ hd)⟩

/-- The shape of a body's events does not depend on how its content is cut. -/
theorem evShape_recut {kind : BodyKind} {stop : Option Http1Spec.After} {evs cut : List Event}
    (h : EvShape kind stop evs) (hr : Recut evs cut) : EvShape kind stop cut := by
  obtain ⟨pieces, tail, rfl, _, hb, hh, ht, hn⟩ := h
  have htail : ∀ e ∈ tail, e.isContent = false := by
    rcases ht with rfl | ⟨t, rfl, _⟩ | ⟨⟨e, rfl⟩ | rfl, _⟩ <;> simp [Event.isContent]
  obtain ⟨pieces', rfl, hc, hne'⟩ := recut_pieces hr.2 htail hr.1
  refine ⟨pieces', tail, rfl, hne', by rw [hc]; exact hb, ?_, by rw [hc]; exact ht, hn⟩
  intro ho
  obtain ⟨rfl, rfl⟩ := hh ho
  exact ⟨concat_eq_nil hne' hc, rfl⟩

/-! ## Request reports -/

theorem framing_reqKind {ch : Http1Spec.Choices} {fs : List Field} {k : BodyKind}
    (h : Http1Spec.Framing ch ⟨true, [], 0, fs⟩ (.ok k)) : ReqKind k := by
  unfold Http1Spec.Framing at h
  simp only [Bool.true_eq_false, false_and, ite_false] at h
  cases hte : Http1Spec.combinedValue fs (Http1Spec.str "Transfer-Encoding") with
  | some tv =>
    rw [hte] at h
    rcases h with ⟨_, _, h⟩ | ⟨_, ⟨_, h⟩ | ⟨tcs, _, h⟩⟩
    · cases h
    · simp at h
    · split at h
      · cases h; exact ⟨by simp, by simp, rfl⟩
      · simp at h
  | none =>
    rw [hte] at h
    obtain ⟨cl, _, hm⟩ := h
    cases cl with
    | invalid => cases hm
    | rejected => cases hm
    | value n => cases hm; exact ⟨by simp, by simp, rfl⟩
    | absent => simp at hm; subst hm; exact ⟨by simp, by simp, rfl⟩

theorem reqKind_headOnly {k : BodyKind} (h : ReqKind k) : headOnly k = emptyBody k := by
  obtain ⟨h1, h2, _⟩ := h
  cases k with
  | length n => cases n <;> rfl
  | _ => simp_all [headOnly, emptyBody]

theorem reqKind_toClose {k : BodyKind} (h : ReqKind k) : toClose k = false := by
  rw [← closeDelimited_eq_toClose]; exact h.2.2

/-- The events after a request head. `hw` says a complete body of a
Content-Length request has its length. -/
theorem req_evShape {cfg : DecoderConfig} {input : Bytes} {conn : Http1Spec.ConnEnd}
    {kind : BodyKind} {whole : Bytes → List Field → Bytes → Prop} {rep : Report}
    {evs : List Event} (hk : ReqKind kind)
    (hw : ∀ c t rest, whole c t rest → ∀ n, kind = .length n → c.length = n ∧ t = [])
    (h : RequestBodyOk cfg input conn kind whole rep evs) : EvShape kind rep.stop evs := by
  rcases h with ⟨content, trailers, rest, hbe, hst, hwh⟩ | ⟨c, hce, hpre, hst, _⟩ |
      ⟨c, pre, last, hho, hce, hpre, rfl, hst, hstop⟩ | ⟨c, hce, hpre, _, hst, _⟩
  · unfold BodyEvents at hbe
    split at hbe
    · rename_i hho
      obtain ⟨_, _, rfl⟩ := hbe
      exact ⟨[], [], rfl, by simp, fun _ hn => by subst hn; simp [Http1Spec.concat],
        fun _ => ⟨rfl, rfl⟩, .inl rfl, fun _ _ => .inl hho⟩
    · rename_i hho
      split at hbe
      · rename_i htc; rw [reqKind_toClose hk] at htc; cases htc
      · rename_i htc
        obtain ⟨pre, ⟨pieces, hne, rfl, rfl⟩, rfl⟩ := hbe
        have hl := hw _ _ _ hwh
        refine ⟨pieces, [.endBody trailers], rfl, hne, fun n hn => Nat.le_of_eq (hl n hn).1,
          fun ho => absurd ho hho, .inr (.inl ⟨trailers, rfl, ?_⟩), fun _ _ => .inr ⟨_, rfl⟩⟩
        exact canEnd_of (by simpa using hho) (by simpa using htc) hl
  · obtain ⟨hb, hh⟩ := requestContentPrefix_facts hpre
    exact evShape_content hce hb hh (by rw [hst]; simp)
  · obtain ⟨hb, _⟩ := requestContentPrefix_facts hpre
    obtain ⟨pieces, hne, rfl, rfl⟩ := hce
    refine ⟨pieces, [last], rfl, hne, hb, fun ho => Bool.noConfusion (ho.symm.trans hho),
      .inr (.inr ⟨?_, hho⟩),
      (by rw [hst]; simp)⟩
    cases last with
    | brokenBody e => exact .inl ⟨e, rfl⟩
    | unsafeTrailers => exact .inr rfl
    | _ => exact absurd hstop (by simp [RequestStopOk])
  · obtain ⟨hb, hh⟩ := requestContentPrefix_facts hpre
    exact evShape_content hce hb hh (by rw [hst]; simp)

theorem codecInput_endBody {side : Side} {t : List Field} {i : Input}
    (h : CodecInput side (.endBody t) i) : i = .endBody t := by cases h; rfl

/-- Event shapes become input shapes. -/
theorem bodyShape_of {side : Side} {kind : BodyKind} {stop : Option Http1Spec.After}
    {evs : List Event} {ins : List Input} (h : EvShape kind stop evs)
    (he : Http1Spec.Each2 (CodecInput side) evs ins) : BodyShape kind stop ins := by
  obtain ⟨pieces, tail, rfl, hne, hb, hh, ht, hn⟩ := h
  obtain ⟨c1, c2, rfl, h1, h2⟩ := each2_append he
  rw [each2_content h1]
  refine ⟨pieces, c2, rfl, hne, hb, ?_, ?_, ?_⟩
  · intro ho
    obtain ⟨h3, rfl⟩ := hh ho
    cases h2; exact ⟨h3, rfl⟩
  · rcases ht with rfl | ⟨t, rfl, hc⟩ | ⟨⟨e, rfl⟩ | rfl, hho⟩
    · cases h2; exact .inl rfl
    · cases h2 with
      | cons hab hr =>
        cases hr
        rw [codecInput_endBody hab]
        exact .inr (.inl ⟨t, rfl, hc⟩)
    · cases h2 with
      | cons hab hr =>
        cases hr
        cases hab <;> exact .inr (.inr ⟨⟨_, rfl⟩, hho⟩)
    · cases h2 with
      | cons hab hr =>
        cases hr
        cases hab
        exact .inr (.inr ⟨⟨_, rfl⟩, hho⟩)
  · intro rest hr
    rcases hn rest hr with hh' | ⟨t, rfl⟩
    · exact .inl hh'
    · cases h2 with
      | cons hab hr' =>
        cases hr'
        rw [codecInput_endBody hab]
        exact .inr ⟨t, rfl⟩
/-- The inputs for a message on a side the decoder reads: empty lines, the
images of the report's events, then possibly the end of the stream. -/
theorem feeds_split {dcfg : DecoderConfig} {dec : Decoder} {server : Bool} {side : Side}
    {input : Bytes} {conn : Http1Spec.ConnEnd} {ins : List Input}
    (hf : CodecFeeds dcfg dec server (some side) input conn ins) :
    ∃ b cut evs eofs, ins = Blanks b ++ evs ++ eofs ∧
      Recut (dec.read dcfg side input conn).events cut ∧
      Http1Spec.Each2 (CodecInput side) cut evs ∧
      (eofs = [] ∨ (∃ c l, eofs = [.eof c l] ∧ (evs ≠ [] → l = false)) ∨
        (eofs = [.brokenBody .incomplete] ∧
          stoppedInBody side (dec.read dcfg side input conn).events = true)) ∧
      (eofs ≠ [] → (dec.read dcfg side input conn).stop = some .close) ∧
      NoBlank (evs ++ eofs) := by
  unfold CodecFeeds at hf
  dsimp only at hf
  obtain ⟨blanks, cut, evs, eof, _, hrc, he2, heof, rfl⟩ := hf
  have heofs : (eof = [] ∨ (∃ c l, eof = [.eof c l] ∧ (evs ≠ [] → l = false)) ∨
        (eof = [.brokenBody .incomplete] ∧
          stoppedInBody side (dec.read dcfg side input conn).events = true)) ∧
      (eof ≠ [] → (dec.read dcfg side input conn).stop = some .close) := by
    split at heof
    · rename_i hc
      obtain ⟨i, hi, rfl⟩ := heof
      refine ⟨.inr (.inl ?_), fun _ => hc.2⟩
      have hl : evs ≠ [] → ((dec.read dcfg side input conn).events.isEmpty &&
          !List.isEmpty input) = false := by
        intro hne
        have hev : (dec.read dcfg side input conn).events ≠ [] := by
          intro h0
          rw [h0] at hrc
          rw [recut_nil hrc] at he2
          cases he2
          exact hne rfl
        cases hE : (dec.read dcfg side input conn).events with
        | nil => exact absurd hE hev
        | cons _ _ => simp
      cases hi with
      | closed l => exact ⟨_, _, rfl, hl⟩
      | closedWithError l => exact ⟨_, _, rfl, hl⟩
    · split at heof
      · rename_i hc
        exact ⟨.inr (.inr ⟨heof, hc.2⟩), fun _ => hc.1⟩
      · exact ⟨.inl heof, fun h => absurd heof h⟩
  have hnb : NoBlank (evs ++ eof) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact each2_noBlank he2 x hx
    · rcases heofs.1 with rfl | ⟨c, l, rfl, _⟩ | ⟨rfl, _⟩
      · cases hx
      · simp at hx; subst hx; simp
      · simp at hx; subst hx; simp
  exact ⟨blanks, cut, evs, eof, rfl, hrc, he2, heofs.1, heofs.2, hnb⟩


/-- RFC 9112 2.2, 6.3, 8: the inputs a request report gives. -/
theorem server_feeds {dcfg : DecoderConfig} {dec : Decoder} {ε : Type} {enc : Encoder ε}
    {input : Bytes} {conn : Http1Spec.ConnEnd} {ins : List Input}
    (hco : CodecObligations dec dcfg true enc)
    (hf : CodecFeeds dcfg dec true (some .request) input conn ins) :
    ∃ b evIns eofs, ins = Blanks b ++ evIns ++ eofs ∧ NoBlank (evIns ++ eofs) ∧
      (eofs = [] ∨ ∃ c l, eofs = [.eof c l] ∧ (evIns ≠ [] → l = false)) ∧
      (∀ rest, (dec.read dcfg .request input conn).stop = some (.next rest) →
        eofs = [] ∧ evIns ≠ []) ∧
      (evIns = [] ∨
       (∃ r kind bodyIns, evIns = .requestHead r kind :: bodyIns ∧ r.content = [] ∧
          r.trailers = [] ∧ ReqKind kind ∧
          BodyShape kind (dec.read dcfg .request input conn).stop bodyIns) ∨
       (∃ r kind x bodyIns, evIns = .rejectedRequest r kind x :: bodyIns ∧ ReqKind kind ∧
          BodyShape kind (dec.read dcfg .request input conn).stop bodyIns) ∨
       (∃ x m, evIns = [.rejectedHead x m] ∧
          (dec.read dcfg .request input conn).stop = some .close)) := by
  obtain ⟨seen, conn', _, hrep⟩ := hco.request rfl input conn
  obtain ⟨b, cut, evs, eofs, rfl, hrc, he2, heofs0, hclose, hnb⟩ := feeds_split hf
  have heofs : eofs = [] ∨ ∃ c l, eofs = [.eof c l] ∧ (evs ≠ [] → l = false) := by
    rcases heofs0 with h | h | ⟨_, h⟩
    · exact .inl h
    · exact .inr h
    · simp [stoppedInBody] at h
  generalize dec.read dcfg .request input conn = rep at hrep hrc hclose ⊢
  refine ⟨b, evs, eofs, rfl, hnb, heofs, ?_, ?_⟩
  · intro rest hr
    have he : eofs = [] := by
      rcases heofs with h | ⟨c, l, rfl, _⟩
      · exact h
      · have := hclose (by simp); rw [hr] at this; cases this
    refine ⟨he, ?_⟩
    rintro rfl
    cases he2
    have hE := recut_of_nil hrc
    unfold RequestReportOk at hrep
    generalize rep.events = E at hE hrep
    subst hE
    rcases hrep with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> rw [hr] at h <;> cases h
  · unfold RequestReportOk at hrep
    generalize rep.events = E at hrc hrep
    cases E with
    | nil =>
      rw [recut_nil hrc] at he2
      cases he2
      exact .inl rfl
    | cons ev evs0 =>
      cases ev with
      | requestHead r kind =>
        obtain ⟨cut0, rfl, hrc0⟩ := recut_cons_other rfl hrc
        cases he2 with
        | @cons _ i _ ins' hab hrest =>
        cases hab
        obtain ⟨hc, ht, hhead, hbody⟩ := hrep
        obtain ⟨_, fs, _, _, hfr, _, _⟩ := id hhead
        have hk := framing_reqKind hfr
        refine .inr (.inl ⟨r, kind, ins', rfl, hc, ht, hk, bodyShape_of (evShape_recut ?_ hrc0) hrest⟩)
        refine req_evShape hk ?_ hbody
        rintro c t rest ⟨close, hacc⟩ n rfl
        exact Http1Spec.server_whole_length hhead hacc
      | rejectedRequest r kind e =>
        obtain ⟨cut0, rfl, hrc0⟩ := recut_cons_other rfl hrc
        cases he2 with
        | @cons _ i _ ins' hab hrest =>
        cases hab with
        | rejectedRequest _ _ _ x _ =>
          obtain ⟨⟨_, _, _, _, _, _, _, hfr, _⟩, hbody⟩ := hrep
          have hk := framing_reqKind hfr
          refine .inr (.inr (.inl ⟨r, kind, x, ins', rfl, hk,
            bodyShape_of (evShape_recut ?_ hrc0) hrest⟩))
          refine req_evShape hk ?_ hbody
          rintro c t rest ⟨⟨_, _, _, _, _, hrb⟩, _⟩ n rfl
          exact Http1Spec.readBody_length hrb
      | rejectedHead e m =>
        obtain ⟨cut0, rfl, hrc0⟩ := recut_cons_other rfl hrc
        cases he2 with
        | @cons _ i _ ins' hab hrest =>
        cases hab with
        | rejectedHead _ _ x _ =>
          obtain ⟨_, rfl, hst, _⟩ := hrep
          rw [recut_nil hrc0] at hrest
          cases hrest
          exact .inr (.inr (.inr ⟨x, m, rfl, hst⟩))
      | unsafeRequest m =>
        obtain ⟨cut0, rfl, hrc0⟩ := recut_cons_other rfl hrc
        cases he2 with
        | @cons _ i _ ins' hab hrest =>
        cases hab
        obtain ⟨_, rfl, hst, _⟩ := hrep
        rw [recut_nil hrc0] at hrest
        cases hrest
        exact .inr (.inr (.inr ⟨_, m, rfl, hst⟩))
      | responseHead _ _ => exact absurd hrep (by simp)
      | rejectedResponse _ => exact absurd hrep (by simp)
      | content _ => exact absurd hrep (by simp)
      | endBody _ => exact absurd hrep (by simp)
      | brokenBody _ => exact absurd hrep (by simp)
      | unsafeTrailers => exact absurd hrep (by simp)


/-! ## Response reports -/

theorem informational_eq (s : Nat) : informational s = Http1Spec.isInformational s := by
  unfold informational Http1Spec.isInformational
  by_cases h : s < 200
  · have : s ≤ 199 := by omega
    simp [h, this]
  · have : ¬ s ≤ 199 := by omega
    simp [h, this]

theorem framing_respKind {ch : Http1Spec.Choices} {method : Bytes} {code : Nat}
    {fs : List Field} {kind : BodyKind}
    (h : Http1Spec.Framing ch ⟨false, method, code, fs⟩ (.ok kind)) (e : Exchange) (r : Response)
    (hm : e.request.method = method) (hs : r.status = code) : RespKind e r kind := by
  subst hm hs
  have hcs : connectSuccess e.request r.status = true →
      e.request.method = bytes "CONNECT" ∧ Http1Spec.isSuccessful r.status = true := by
    intro hc
    unfold connectSuccess at hc
    unfold Http1Spec.isSuccessful
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    refine ⟨hc.1.1, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  unfold Http1Spec.Framing at h
  dsimp only at h
  by_cases h1 : (false = false ∧ (e.request.method = Http1Spec.str "HEAD" ∨
      Http1Spec.isInformational r.status = true ∨ r.status = 204 ∨ r.status = 304))
  · rw [ite_eq_left h1] at h
    by_cases h101 : r.status = 101
    · rw [ite_eq_left h101] at h
      cases h
      exact .inr (.inl ⟨h101, rfl⟩)
    · rw [ite_eq_right h101] at h
      by_cases hc : e.request.method = Http1Spec.str "CONNECT" ∧
          Http1Spec.isSuccessful r.status = true
      · rw [ite_eq_left hc] at h
        cases h
        unfold Http1Spec.isSuccessful at hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact .inr (.inr (.inl ⟨hc.1, hc.2.1, by omega, rfl⟩))
      · rw [ite_eq_right hc] at h
        cases h
        cases hi : informational r.status
        · refine .inr (.inr (.inr ⟨hi, by simp, by simp, ?_⟩))
          cases hcs' : connectSuccess e.request r.status
          · rfl
          · exact absurd (hcs hcs') hc
        · exact .inl ⟨hi, h101, rfl⟩
  · rw [ite_eq_right h1] at h
    by_cases h2 : (false = false ∧ e.request.method = Http1Spec.str "CONNECT" ∧
        Http1Spec.isSuccessful r.status = true)
    · rw [ite_eq_left h2] at h
      cases h
      obtain ⟨_, hc, hsu⟩ := h2
      unfold Http1Spec.isSuccessful at hsu
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hsu
      exact .inr (.inr (.inl ⟨hc, hsu.1, by omega, rfl⟩))
    · rw [ite_eq_right h2] at h
      have hinf : informational r.status = false := by
        rw [informational_eq]
        cases hi : Http1Spec.isInformational r.status
        · rfl
        · exact absurd ⟨rfl, .inr (.inl hi)⟩ h1
      have hcs' : connectSuccess e.request r.status = false := by
        cases hc : connectSuccess e.request r.status
        · rfl
        · exact absurd ⟨rfl, hcs hc⟩ h2
      refine .inr (.inr (.inr ⟨hinf, ?_, ?_, hcs'⟩))
      · rintro rfl
        cases hte : Http1Spec.combinedValue fs (Http1Spec.str "Transfer-Encoding") with
        | some tv => rw [hte] at h; simp at h
        | none =>
          rw [hte] at h
          obtain ⟨cl, _, hm⟩ := h
          cases cl <;> simp at hm
      · rintro rfl
        cases hte : Http1Spec.combinedValue fs (Http1Spec.str "Transfer-Encoding") with
        | some tv => rw [hte] at h; simp at h
        | none =>
          rw [hte] at h
          obtain ⟨cl, _, hm⟩ := h
          cases cl <;> simp at hm

/-- The events after a response head. -/
theorem resp_evShape {cfg : DecoderConfig} {m : Bytes} {fs : List Field} {input : Bytes}
    {conn : Http1Spec.ConnEnd} {r : Response} {kind : BodyKind} {rep : Report} {evs : List Event}
    (hhead : ResponseHeadOk cfg m fs input r kind)
    (h : (∃ content trailers a, BodyEvents kind content trailers evs ∧ rep.stop = some a ∧
          ∃ t, ClientOk cfg m fs input conn (.response { r with content, trailers } t a)) ∨
        (∃ c, ContentEvents c evs ∧ ResponseContentPrefix cfg m input kind c ∧
          rep.stop = none ∧ ClientOk cfg m fs input conn .wait) ∨
        ((∃ c, ResponseContentPrefix cfg m input kind c ∧
            (ContentEvents c evs ∨ ∃ pre, ContentEvents c pre ∧ evs = pre ++ [.brokenBody .badChunked])) ∧
          rep.stop = some .close ∧ ClientOk cfg m fs input conn .incomplete ∧
          (toClose kind = true → conn ≠ .open)) ∨
        (∃ c pre, headOnly kind = false ∧ ContentEvents c pre ∧
          ResponseContentPrefix cfg m input kind c ∧ evs = pre ++ [.unsafeTrailers] ∧
          rep.stop = some .close ∧ ClientOk cfg m fs input conn .discard) ∨
        (∃ c, ContentEvents c evs ∧ ResponseContentPrefix cfg m input kind c ∧
          rep.stop = some .close ∧ ClientOk cfg m fs input conn .abort ∧
          toClose kind = false)) :
    EvShape kind rep.stop evs := by
  rcases h with ⟨content, trailers, a, hbe, hst, t, hok⟩ | ⟨c, hce, hpre, hst, _⟩ |
      ⟨⟨c, hpre, hce⟩, hst, hinc, _⟩ | ⟨c, pre, hho, hce, hpre, rfl, hst, _⟩ |
      ⟨c, hce, hpre, hst, _, _⟩
  · unfold BodyEvents at hbe
    split at hbe
    · rename_i hho
      obtain ⟨_, _, rfl⟩ := hbe
      exact ⟨[], [], rfl, by simp, fun _ hn => by subst hn; simp [Http1Spec.concat],
        fun _ => ⟨rfl, rfl⟩, .inl rfl, fun _ _ => .inl hho⟩
    · rename_i hho
      split at hbe
      · rename_i htc
        obtain ⟨rfl, hce⟩ := hbe
        refine evShape_content hce ?_ (fun ho => absurd ho hho) ?_
        · rintro n rfl; cases htc
        · intro rest hr
          rw [hst] at hr
          cases hr
          exact Http1Spec.toClose_not_next hhead htc hok
      · rename_i htc
        obtain ⟨pre, ⟨pieces, hne, rfl, rfl⟩, rfl⟩ := hbe
        have hl : ∀ n, kind = .length n → (Http1Spec.concat pieces).length = n ∧ trailers = [] := by
          rintro n rfl
          exact Http1Spec.client_whole_length hhead hok
        refine ⟨pieces, [.endBody trailers], rfl, hne, fun n hn => Nat.le_of_eq (hl n hn).1,
          fun ho => absurd ho hho, .inr (.inl ⟨trailers, rfl, ?_⟩), fun _ _ => .inr ⟨_, rfl⟩⟩
        exact canEnd_of (by simpa using hho) (by simpa using htc) hl
  · obtain ⟨hb, hh⟩ := responseContentPrefix_facts hpre
    exact evShape_content hce hb hh (by rw [hst]; simp)
  · cases hho : headOnly kind
    · obtain ⟨hb, _⟩ := responseContentPrefix_facts hpre
      rcases hce with hce | ⟨pre, ⟨pieces, hne, rfl, rfl⟩, rfl⟩
      · exact evShape_content hce hb (fun ho => Bool.noConfusion (ho.symm.trans hho)) (by rw [hst]; simp)
      · exact ⟨pieces, [.brokenBody .badChunked], rfl, hne, hb,
          fun ho => Bool.noConfusion (ho.symm.trans hho), .inr (.inr ⟨.inl ⟨_, rfl⟩, hho⟩),
          (by rw [hst]; simp)⟩
    · exact absurd (Http1Spec.headOnly_not_incomplete hhead hho hinc) id
  · obtain ⟨hb, _⟩ := responseContentPrefix_facts hpre
    obtain ⟨pieces, hne, rfl, rfl⟩ := hce
    exact ⟨pieces, [.unsafeTrailers], rfl, hne, hb, fun ho => Bool.noConfusion (ho.symm.trans hho),
      .inr (.inr ⟨.inr rfl, hho⟩), (by rw [hst]; simp)⟩
  · obtain ⟨hb, hh⟩ := responseContentPrefix_facts hpre
    exact evShape_content hce hb hh (by rw [hst]; simp)

/-- RFC 9112 4-9: the inputs a response report gives, for the response to a
request with method `m` and fields `fs`. -/
theorem client_events {dcfg : DecoderConfig} {dec : Decoder} {ε : Type} {enc : Encoder ε}
    {m : Bytes} {fs : List Field} {input : Bytes} {conn : Http1Spec.ConnEnd}
    {cut : List Event} {evs : List Input}
    (hco : CodecObligations dec dcfg false enc)
    (hrc : Recut (dec.read dcfg (.response m fs) input conn).events cut)
    (he2 : Http1Spec.Each2 (CodecInput (.response m fs)) cut evs) :
    (∀ rest, (dec.read dcfg (.response m fs) input conn).stop = some (.next rest) → evs ≠ []) ∧
      (evs = [] ∨
       (∃ r kind bodyIns, evs = .responseHead r kind :: bodyIns ∧ r.content = [] ∧
          r.trailers = [] ∧ (∀ e : Exchange, e.request.method = m → RespKind e r kind) ∧
          BodyShape kind (dec.read dcfg (.response m fs) input conn).stop bodyIns) ∨
       (∃ x, evs = [.rejectedHead x m])) := by
  obtain ⟨seen, conn', _, hrep⟩ := hco.response rfl m fs input conn
  generalize dec.read dcfg (.response m fs) input conn = rep at hrep hrc ⊢
  refine ⟨?_, ?_⟩
  · intro rest hr
    rintro rfl
    cases he2
    have hE := recut_of_nil hrc
    unfold ResponseReportOk at hrep
    generalize rep.events = E at hE hrep
    subst hE
    rcases hrep with ⟨h, _⟩ | ⟨_, h, _⟩ <;> rw [hr] at h <;> cases h
  · unfold ResponseReportOk at hrep
    generalize rep.events = E at hrc hrep
    cases E with
    | nil =>
      rw [recut_nil hrc] at he2
      cases he2
      exact .inl rfl
    | cons ev evs0 =>
      cases ev with
      | responseHead r kind =>
        obtain ⟨cut0, rfl, hrc0⟩ := recut_cons_other rfl hrc
        cases he2 with
        | @cons _ i _ ins' hab hrest =>
        cases hab
        obtain ⟨hc, ht, hhead, hbody⟩ := hrep
        obtain ⟨sl, _, _, _, hfr, hdel⟩ := id hhead
        have hst : r.status = sl.code := by
          obtain ⟨_, _, hs, _⟩ := hdel
          exact hs.trans rfl
        exact .inr (.inl ⟨r, kind, ins', rfl, hc, ht,
          fun e he => framing_respKind hfr e r he hst,
          bodyShape_of (evShape_recut (resp_evShape hhead hbody) hrc0) hrest⟩)
      | rejectedResponse f =>
        obtain ⟨cut0, rfl, hrc0⟩ := recut_cons_other rfl hrc
        cases he2 with
        | @cons _ i _ ins' hab hrest =>
        cases hab
        obtain ⟨rfl, _⟩ := hrep
        rw [recut_nil hrc0] at hrest
        cases hrest
        exact .inr (.inr ⟨_, rfl⟩)
      | requestHead _ _ => exact absurd hrep (by simp)
      | rejectedRequest _ _ _ => exact absurd hrep (by simp)
      | rejectedHead _ _ => exact absurd hrep (by simp)
      | unsafeRequest _ => exact absurd hrep (by simp)
      | content _ => exact absurd hrep (by simp)
      | endBody _ => exact absurd hrep (by simp)
      | brokenBody _ => exact absurd hrep (by simp)
      | unsafeTrailers => exact absurd hrep (by simp)

/-- Events that are all content are a list of content pieces. -/
theorem all_content_map {evs : List Event}
    (h : evs.all (fun ev => match ev with | .content _ => true | _ => false) = true) :
    ∃ ps : List Bytes, evs = ps.map Event.content := by
  induction evs with
  | nil => exact ⟨[], rfl⟩
  | cons ev t ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨ps, rfl⟩ := ih h.2
    cases ev with
    | content d => exact ⟨d :: ps, rfl⟩
    | _ => exact absurd h.1 (by simp)

/-- A report where the decoder stopped inside a response body gives the head
and then content only, in every cut (RFC 9112 8, 9.5). -/
theorem stopped_inputs {m : Bytes} {fs : List Field} {events cut : List Event}
    {evs : List Input} (hs : stoppedInBody (.response m fs) events = true)
    (hrc : Recut events cut) (he2 : Http1Spec.Each2 (CodecInput (.response m fs)) cut evs) :
    ∃ (r : Response) (kind : BodyKind) (ps : List Bytes), evs = .responseHead r kind :: ps.map Input.content ∧ headOnly kind = false := by
  cases events with
  | nil => simp [stoppedInBody] at hs
  | cons ev evs0 =>
    cases ev with
    | responseHead r kind =>
      simp only [stoppedInBody, Bool.and_eq_true, Bool.not_eq_true'] at hs
      obtain ⟨hho, hall⟩ := hs
      obtain ⟨ps0, rfl⟩ := all_content_map hall
      obtain ⟨cut0, rfl, hrc0⟩ := recut_cons_other rfl hrc
      cases he2 with
      | @cons _ i _ ins' hab hrest =>
      cases hab
      obtain ⟨ps', hcut, _, _⟩ := recut_pieces (tail := []) hrc0.2 (by simp)
        (by simpa using hrc0.1)
      rw [List.append_nil] at hcut
      subst hcut
      exact ⟨r, kind, ps', by rw [each2_content hrest], hho⟩
    | _ => simp [stoppedInBody] at hs

/-- Inputs that are all content end in no other input. -/
theorem map_content_tail {ps qs : List Bytes} {tail : List Input}
    (h : ps.map Input.content = qs.map Input.content ++ tail)
    (ht : ∀ x ∈ tail, ∀ d, x ≠ .content d) : tail = [] := by
  cases tail with
  | nil => rfl
  | cons x t =>
    have hx : x ∈ ps.map Input.content := by rw [h]; simp
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hx
    exact absurd rfl (ht _ List.mem_cons_self d)

/-- RFC 9112 4-9: the inputs a response report gives, for the response to a
request with method `m` and fields `fs`. When the decoder stopped inside the
body with the stream open, the body's inputs end with `.brokenBody .incomplete`
(RFC 9112 8, 9.5). -/
theorem client_feeds {dcfg : DecoderConfig} {dec : Decoder} {ε : Type} {enc : Encoder ε}
    {m : Bytes} {fs : List Field} {input : Bytes} {conn : Http1Spec.ConnEnd} {ins : List Input}
    (hco : CodecObligations dec dcfg false enc)
    (hf : CodecFeeds dcfg dec false (some (.response m fs)) input conn ins) :
    ∃ b evIns eofs, ins = Blanks b ++ evIns ++ eofs ∧ NoBlank (evIns ++ eofs) ∧
      (eofs = [] ∨ ∃ c l, eofs = [.eof c l] ∧ (evIns ≠ [] → l = false)) ∧
      (∀ rest, (dec.read dcfg (.response m fs) input conn).stop = some (.next rest) →
        eofs = [] ∧ evIns ≠ []) ∧
      (evIns = [] ∨
       (∃ r kind bodyIns, evIns = .responseHead r kind :: bodyIns ∧ r.content = [] ∧
          r.trailers = [] ∧ (∀ e : Exchange, e.request.method = m → RespKind e r kind) ∧
          BodyShape kind (dec.read dcfg (.response m fs) input conn).stop bodyIns) ∨
       (∃ x, evIns = [.rejectedHead x m])) := by
  obtain ⟨b, cut, evs, eofs, rfl, hrc, he2, heofs, hclose, hnb⟩ := feeds_split hf
  obtain ⟨hnext, hshape⟩ := client_events hco hrc he2
  rcases heofs with h | h | ⟨rfl, hsb⟩
  · exact ⟨b, evs, eofs, rfl, hnb, .inl h, fun rest hr => ⟨h, hnext rest hr⟩, hshape⟩
  · refine ⟨b, evs, eofs, rfl, hnb, .inr h, fun rest hr => ?_, hshape⟩
    obtain ⟨c, l, rfl, _⟩ := h
    have := hclose (by simp)
    rw [hr] at this
    cases this
  · have hstop := hclose (by simp)
    obtain ⟨r, kind, ps, rfl, hho⟩ := stopped_inputs hsb hrc he2
    refine ⟨b, .responseHead r kind :: (ps.map Input.content ++ [.brokenBody .incomplete]), [],
      by simp, by simpa using hnb, .inl rfl, fun rest hr => ?_, .inr (.inl ?_)⟩
    · rw [hr] at hstop
      cases hstop
    · rcases hshape with h0 | ⟨r', kind', bodyIns, heq, hc, ht, hk, hbody⟩ | ⟨x, hx⟩
      · cases h0
      · obtain ⟨hhd, rfl⟩ := List.cons.inj heq
        cases hhd
        obtain ⟨pieces, tail, hins, hne, hb, _, htl, _⟩ := hbody
        have htail : tail = [] := by
          refine map_content_tail hins ?_
          rcases htl with rfl | ⟨t, rfl, _⟩ | ⟨⟨x, rfl⟩, _⟩ <;> simp
        subst htail
        refine ⟨r, kind, _, rfl, hc, ht, hk, pieces, [.brokenBody .incomplete], by rw [hins]; simp,
          hne, hb, fun ho => absurd (ho.symm.trans hho) (by simp), .inr (.inr ⟨⟨_, rfl⟩, hho⟩),
          fun rest hr => ?_⟩
        rw [hr] at hstop
        cases hstop
      · cases ps <;> cases hx

end HttpSpec.Interface
