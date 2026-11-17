import Http1ProtoSpec

/-!
# Content cuts carry no meaning: facts about `joinContent` and `EventsGrow`

RFC 9112 2.2, 6.3, 7.1: content is a sequence of octets. `joinContent` joins
adjacent content events, and `EventsGrow` compares two reports up to that
joining. This file holds the lemmas a codec proof and the engine need, and the
two theorems about the earlier exact-prefix form of
`CodecObligations.streams`:

* `eventsGrow_of_prefix`: an exact prefix is still accepted.
* `exact_prefix_rejects_recut`: the exact-prefix form rejects a reader that
  reports the content received so far as one event (`segmentReader`), which
  `EventsGrow` admits (`segmentReader_grows`).
-/

namespace Http1Spec.Interface

open scoped List

/-- A content event. -/
def Event.isContent : Event → Bool
  | .content _ => true
  | _ => false

/-- Content `a` put in front of joined events: it joins a content event at the
front. `joinContent` on a content event is this (`joinContent_content`). -/
def glue (a : Bytes) : List Event → List Event
  | .content b :: r => .content (a ++ b) :: r
  | r => .content a :: r

theorem Event.eq_content {x : Event} (h : x.isContent = true) : ∃ a, x = .content a := by
  cases x with
  | content a => exact ⟨a, rfl⟩
  | _ => cases h

@[simp] theorem glue_nil (a : Bytes) : glue a [] = [.content a] := rfl

@[simp] theorem glue_content (a b : Bytes) (r : List Event) :
    glue a (.content b :: r) = .content (a ++ b) :: r := rfl

theorem glue_other (a : Bytes) {x : Event} (r : List Event) (hx : x.isContent = false) :
    glue a (x :: r) = .content a :: x :: r := by
  cases x <;> first | rfl | cases hx

theorem glue_ne_nil (a : Bytes) (l : List Event) : glue a l ≠ [] := by
  cases l with
  | nil => simp
  | cons x r => cases x <;> simp [glue]

theorem glue_glue (a b : Bytes) (l : List Event) : glue a (glue b l) = glue (a ++ b) l := by
  cases l with
  | nil => simp
  | cons x r => cases x <;> simp [glue]

theorem glue_append (a : Bytes) {l : List Event} (r : List Event) (hl : l ≠ []) :
    glue a (l ++ r) = glue a l ++ r := by
  cases l with
  | nil => exact absurd rfl hl
  | cons x t => cases x <;> simp [glue]

/-! ## `joinContent`, one event at a time -/

theorem joinContent_content (a : Bytes) (l : List Event) :
    joinContent (.content a :: l) = glue a (joinContent l) := by
  simp only [joinContent]
  split
  · rename_i h; rw [h]; rfl
  · rename_i h
    cases hj : joinContent l with
    | nil => rfl
    | cons x r =>
      cases x with
      | content b => exact absurd hj (h b r)
      | _ => rfl

theorem joinContent_other {x : Event} (l : List Event) (hx : x.isContent = false) :
    joinContent (x :: l) = x :: joinContent l := by
  cases x <;> first | rfl | cases hx

@[simp] theorem joinContent_nil : joinContent [] = [] := rfl

theorem joinContent_eq_nil {l : List Event} : joinContent l = [] ↔ l = [] := by
  constructor
  · intro h
    cases l with
    | nil => rfl
    | cons x r =>
      cases hx : x.isContent
      · rw [joinContent_other r hx] at h; cases h
      · obtain ⟨a, rfl⟩ := Event.eq_content hx
        rw [joinContent_content] at h
        exact absurd h (glue_ne_nil _ _)
  · rintro rfl; rfl

/-- Joining commutes with putting content in front. -/
theorem joinContent_glue (a : Bytes) (l : List Event) :
    joinContent (glue a l) = glue a (joinContent l) := by
  cases l with
  | nil => rfl
  | cons x r =>
    cases hx : x.isContent
    · rw [glue_other a r hx, joinContent_content, joinContent_other r hx]
    · obtain ⟨b, rfl⟩ := Event.eq_content hx
      rw [glue_content, joinContent_content, joinContent_content, glue_glue]

/-- Joining twice is joining once. -/
theorem joinContent_idem (l : List Event) : joinContent (joinContent l) = joinContent l := by
  induction l with
  | nil => rfl
  | cons x r ih =>
    cases hx : x.isContent
    · rw [joinContent_other r hx, joinContent_other _ hx, ih]
    · obtain ⟨a, rfl⟩ := Event.eq_content hx
      rw [joinContent_content, joinContent_glue, ih]

/-- An event that is not content separates what is joined before it from what is
joined after it. -/
theorem joinContent_append_other (l : List Event) {x : Event} (r : List Event)
    (hx : x.isContent = false) :
    joinContent (l ++ x :: r) = joinContent l ++ x :: joinContent r := by
  induction l with
  | nil => exact joinContent_other r hx
  | cons y t ih =>
    cases hy : y.isContent
    · rw [List.cons_append, joinContent_other _ hy, ih, joinContent_other _ hy, List.cons_append]
    · obtain ⟨a, rfl⟩ := Event.eq_content hy
      rw [List.cons_append, joinContent_content, ih, joinContent_content]
      by_cases ht : joinContent t = []
      · rw [ht, List.nil_append, glue_other a _ hx, glue_nil]; rfl
      · exact glue_append a _ ht

/-- Joining a list is joining it after its tail is joined. -/
theorem joinContent_append_right (a b : List Event) :
    joinContent (a ++ b) = joinContent (a ++ joinContent b) := by
  induction a with
  | nil => exact (joinContent_idem b).symm
  | cons x t ih =>
    cases hx : x.isContent
    · rw [List.cons_append, List.cons_append, joinContent_other _ hx, joinContent_other _ hx, ih]
    · obtain ⟨a, rfl⟩ := Event.eq_content hx
      rw [List.cons_append, List.cons_append, joinContent_content, joinContent_content, ih]

/-- Joining a list is joining it after its front is joined. -/
theorem joinContent_append_left (a b : List Event) :
    joinContent (a ++ b) = joinContent (joinContent a ++ b) := by
  induction a with
  | nil => rfl
  | cons x t ih =>
    cases hx : x.isContent
    · rw [List.cons_append, joinContent_other _ hx, joinContent_other _ hx, List.cons_append,
        joinContent_other _ hx, ih]
    · obtain ⟨a, rfl⟩ := Event.eq_content hx
      rw [List.cons_append, joinContent_content, joinContent_content, ih]
      by_cases ht : joinContent t = []
      · rw [ht, glue_nil]
        exact (joinContent_content a b).symm
      · rw [← glue_append a b ht, joinContent_glue]

/-- Lists equal up to content cuts stay so when appended. -/
theorem joinContent_append_congr {a a' b b' : List Event} (ha : joinContent a = joinContent a')
    (hb : joinContent b = joinContent b') : joinContent (a ++ b) = joinContent (a' ++ b') := by
  rw [joinContent_append_left a b, joinContent_append_right _ b, ha, hb,
    ← joinContent_append_right, ← joinContent_append_left]

/-- Cutting one content event in two changes nothing. -/
theorem joinContent_split (l : List Event) (a b : Bytes) (r : List Event) :
    joinContent (l ++ .content (a ++ b) :: r) = joinContent (l ++ .content a :: .content b :: r) := by
  refine joinContent_append_congr rfl ?_
  rw [joinContent_content, joinContent_content, joinContent_content, glue_glue]

/-! ## Lists without content, and runs of content -/

theorem joinContent_of_no_content {l : List Event} (h : ∀ e ∈ l, e.isContent = false) :
    joinContent l = l := by
  induction l with
  | nil => rfl
  | cons x r ih =>
    rw [joinContent_other r (h x List.mem_cons_self),
      ih (fun e he => h e (List.mem_cons_of_mem _ he))]

/-- A run of content events joins to one content event with all the octets, or
to nothing when there is no event. -/
theorem joinContent_pieces (pieces : List Bytes) :
    joinContent (pieces.map Event.content) =
      if pieces = [] then [] else [.content (concat pieces)] := by
  induction pieces with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons, joinContent_content, ih]
    by_cases hps : ps = []
    · subst hps; simp [concat]
    · simp [hps, concat]

theorem concat_eq_nil_of_nonempty {pieces : List Bytes} (hne : ∀ p ∈ pieces, p ≠ [])
    (h : concat pieces = []) : pieces = [] := by
  cases pieces with
  | nil => rfl
  | cons p ps =>
    simp only [concat, List.foldr_cons, List.append_eq_nil_iff] at h
    exact absurd h.1 (hne p List.mem_cons_self)

/-- `ContentEvents` join to one content event, or to none when there is no
content. -/
theorem ContentEvents.joinContent {content : Bytes} {evs : List Event}
    (h : ContentEvents content evs) :
    Interface.joinContent evs = if content = [] then [] else [.content content] := by
  obtain ⟨pieces, hne, rfl, rfl⟩ := h
  rw [joinContent_pieces]
  by_cases hp : pieces = []
  · subst hp; rfl
  · have hc : concat pieces ≠ [] := fun hc => hp (concat_eq_nil_of_nonempty hne hc)
    simp [hp, hc]

/-- A run of content, then events that do not start with content. -/
theorem joinContent_pieces_append (pieces : List Bytes) {rest : List Event}
    (hr : ∀ x r, rest = x :: r → x.isContent = false) :
    joinContent (pieces.map Event.content ++ rest) =
      joinContent (pieces.map Event.content) ++ joinContent rest := by
  cases rest with
  | nil => simp
  | cons x r =>
    rw [joinContent_append_other _ r (hr x r rfl), joinContent_other r (hr x r rfl)]

/-- Every list is a run of content events, then events that do not start with
content. -/
theorem exists_content_run (l : List Event) :
    ∃ (pieces : List Bytes) (rest : List Event), l = pieces.map Event.content ++ rest ∧
      ∀ x r, rest = x :: r → x.isContent = false := by
  induction l with
  | nil => exact ⟨[], [], rfl, fun _ _ h => by cases h⟩
  | cons x t ih =>
    cases hx : x.isContent
    · exact ⟨[], x :: t, rfl, fun y r h => by cases h; exact hx⟩
    · obtain ⟨pieces, rest, rfl, hr⟩ := ih
      obtain ⟨a, rfl⟩ := Event.eq_content hx
      exact ⟨a :: pieces, rest, rfl, hr⟩

/-! ## Reading a cut back from its joined form -/

/-- A list that joins to one starting with an event that is not content starts
with that event. -/
theorem joinContent_eq_other_cons {l : List Event} {x : Event} {t : List Event}
    (hx : x.isContent = false) (h : joinContent l = x :: t) :
    ∃ r, l = x :: r ∧ joinContent r = t := by
  cases l with
  | nil => cases h
  | cons y r =>
    cases hy : y.isContent
    · rw [joinContent_other r hy] at h
      cases h
      exact ⟨r, rfl, rfl⟩
    · obtain ⟨a, rfl⟩ := Event.eq_content hy
      rw [joinContent_content] at h
      cases hj : joinContent r with
      | nil => rw [hj] at h; cases h; cases hx
      | cons z s =>
        rw [hj] at h
        cases hz : z.isContent
        · rw [glue_other a s hz] at h; cases h; cases hx
        · obtain ⟨b, rfl⟩ := Event.eq_content hz
          cases h; cases hx

/-- A list that joins to events with no content among them is those events. -/
theorem eq_of_joinContent_eq {l t : List Event} (ht : ∀ e ∈ t, e.isContent = false)
    (h : joinContent l = t) : l = t := by
  induction t generalizing l with
  | nil => exact joinContent_eq_nil.mp h
  | cons x t ih =>
    obtain ⟨r, rfl, hr⟩ := joinContent_eq_other_cons (ht x List.mem_cons_self) h
    rw [ih (fun e he => ht e (List.mem_cons_of_mem _ he)) hr]

/-- Another cut of a run of content followed by events without content: the
same octets in other nonempty pieces, then the same events. -/
theorem recut_pieces {l : List Event} {pieces : List Bytes} {tail : List Event}
    (hl : ∀ d, Event.content d ∈ l → d ≠ []) (ht : ∀ e ∈ tail, e.isContent = false)
    (h : joinContent l = joinContent (pieces.map Event.content ++ tail)) :
    ∃ pieces', l = pieces'.map Event.content ++ tail ∧ concat pieces' = concat pieces ∧
      ∀ p ∈ pieces', p ≠ [] := by
  obtain ⟨ps, rest, rfl, hrest⟩ := exists_content_run l
  have htail : ∀ x r, tail = x :: r → x.isContent = false :=
    fun x r hx => ht x (by rw [hx]; exact List.mem_cons_self)
  have hne : ∀ p ∈ ps, p ≠ [] := fun p hp =>
    hl p (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
  rw [joinContent_pieces_append ps hrest, joinContent_pieces_append pieces htail,
    joinContent_pieces, joinContent_pieces, joinContent_of_no_content ht] at h
  have hstart : ∀ c (t : List Event), joinContent rest ≠ .content c :: t := by
    intro c t hc
    cases rest with
    | nil => cases hc
    | cons x r =>
      rw [joinContent_other r (hrest x r rfl)] at hc
      cases hc
      exact absurd (hrest _ r rfl) (by simp [Event.isContent])
  by_cases hps : ps = [] <;> by_cases hpieces : pieces = []
  · subst hps hpieces
    simp only [ite_true, List.nil_append] at h
    exact ⟨[], by rw [eq_of_joinContent_eq ht h], rfl, by simp⟩
  · subst hps
    simp only [ite_true, List.nil_append, hpieces, ite_false, List.cons_append] at h
    exact absurd h (hstart _ _)
  · subst hpieces
    simp only [hps, ite_false, ite_true, List.nil_append, List.cons_append] at h
    have := ht _ (by rw [← h]; exact List.mem_cons_self)
    simp [Event.isContent] at this
  · simp only [hps, hpieces, ite_false, List.cons_append, List.nil_append, List.cons.injEq,
      Event.content.injEq] at h
    exact ⟨ps, by rw [eq_of_joinContent_eq ht h.2], h.1, hne⟩

/-! ## `EventsGrow` -/

theorem EventsGrow.refl (evs : List Event) : EventsGrow evs evs := ⟨[], by simp⟩

/-- The earlier exact-prefix form of `streams` implies the present one. -/
theorem eventsGrow_of_prefix {old new : List Event} (h : old <+: new) : EventsGrow old new := by
  obtain ⟨more, rfl⟩ := h
  exact ⟨more, rfl⟩

theorem EventsGrow.trans {a b c : List Event} (h1 : EventsGrow a b) (h2 : EventsGrow b c) :
    EventsGrow a c := by
  obtain ⟨m1, e1⟩ := h1
  obtain ⟨m2, e2⟩ := h2
  refine ⟨m1 ++ m2, ?_⟩
  rw [← List.append_assoc, ← e2]
  exact joinContent_append_congr e1 rfl

/-- Reports equal up to content cuts grow into the same reports. -/
theorem EventsGrow.congr {a a' b b' : List Event} (ha : joinContent a = joinContent a')
    (hb : joinContent b = joinContent b') (h : EventsGrow a b) : EventsGrow a' b' := by
  obtain ⟨m, e⟩ := h
  exact ⟨m, (joinContent_append_congr ha.symm rfl).trans (e.trans hb)⟩

/-- A report whose last content event got more octets has grown. -/
theorem eventsGrow_recut (pre : List Event) (a b : Bytes) :
    EventsGrow (pre ++ [.content a]) (pre ++ [.content (a ++ b)]) :=
  ⟨[.content b], by
    rw [List.append_assoc]
    exact (joinContent_split pre a b []).symm⟩

/-- It is not an exact prefix when octets were added. -/
theorem recut_not_prefix (pre : List Event) (a b : Bytes) (hb : b ≠ []) :
    ¬ pre ++ [.content a] <+: pre ++ [.content (a ++ b)] := by
  intro h
  have h' := (List.prefix_append_right_inj pre).mp h
  obtain ⟨t, ht⟩ := h'
  simp only [List.cons_append, List.nil_append, List.cons.injEq, Event.content.injEq] at ht
  have hlen := congrArg List.length ht.1
  simp only [List.length_append] at hlen
  exact hb (List.length_eq_zero_iff.mp (by omega))

/-! ## The exact-prefix form and a reader it rejects -/

/-- The earlier form of `CodecObligations.streams`: an exact prefix of the
event list. -/
def StreamsExact (dec : Decoder) (cfg : DecoderConfig) : Prop :=
  ∀ side input more conn, (dec.read cfg side input .open).stop = none →
    (dec.read cfg side input .open).events <+: (dec.read cfg side (input ++ more) conn).events

/-- The present form. -/
def StreamsGrow (dec : Decoder) (cfg : DecoderConfig) : Prop :=
  ∀ side input more conn, (dec.read cfg side input .open).stop = none →
    EventsGrow (dec.read cfg side input .open).events
      (dec.read cfg side (input ++ more) conn).events

theorem StreamsExact.grow {dec : Decoder} {cfg : DecoderConfig} (h : StreamsExact dec cfg) :
    StreamsGrow dec cfg :=
  fun side input more conn hs => eventsGrow_of_prefix (h side input more conn hs)

/-- How a reader fed whole segments reports a body: the head `h`, then the
content received so far as one event. It stands for the reporting behavior
only; it is not a codec. -/
def segmentReader (h : Event) : Decoder where
  read _ _ input _ := ⟨h :: (if input = [] then [] else [.content input]), none⟩

/-- `EventsGrow` admits that reader. -/
theorem segmentReader_grows (h : Event) (cfg : DecoderConfig) :
    StreamsGrow (segmentReader h) cfg := by
  intro side input more conn _
  show EventsGrow (h :: (if input = [] then [] else [.content input]))
    (h :: (if input ++ more = [] then [] else [.content (input ++ more)]))
  by_cases hi : input = []
  · subst hi
    exact eventsGrow_of_prefix ⟨_, rfl⟩
  · have him : input ++ more ≠ [] := fun hc => hi (List.append_eq_nil_iff.mp hc).1
    rw [ite_eq_right hi, ite_eq_right him]
    exact eventsGrow_recut [h] input more

/-- The exact-prefix form rejects it: after one more octet the single content
event is longer, so the earlier report is no prefix of the later one. -/
theorem exact_prefix_rejects_recut (h : Event) (cfg : DecoderConfig) :
    ¬ StreamsExact (segmentReader h) cfg := by
  intro hs
  have := hs .request [0] [0] .open rfl
  exact recut_not_prefix [h] [0] [0] (by simp) this

#print axioms joinContent_idem
#print axioms joinContent_append_congr
#print axioms recut_pieces
#print axioms ContentEvents.joinContent
#print axioms eventsGrow_of_prefix
#print axioms EventsGrow.trans
#print axioms segmentReader_grows
#print axioms exact_prefix_rejects_recut

end Http1Spec.Interface
