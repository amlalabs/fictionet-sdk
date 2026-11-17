import Http1Satisfiable.Feeds

/-!
# Where the lower layer is in the current message

`Fed` interleaves the lower layer's inputs with every other input. The
invariant `Inv` ties the engine's read state to the inputs given since the
current message started (`Wire.taken`): at a head, only empty lines so far, or
a complete message; in a body, empty lines, the head, then content; while
paused (a server's pending CONNECT), nothing or a complete message. From it and
the codec obligations, `next_of_offered` lists what the lower layer can offer
next.
-/

namespace HttpSpec.Interface

open Http1Spec.Interface

set_option autoImplicit false

/-! ## Messages taken so far -/

/-- The head input of a message read on this side, with its kind. -/
def HeadIn : Bool → Input → BodyKind → Prop
  | true, .requestHead _ k, kind => k = kind
  | true, .rejectedRequest _ k _, kind => k = kind
  | false, .responseHead _ k, kind => k = kind
  | _, _, _ => False

/-- A complete message: a head of a kind with no body, or a body read to its end. -/
def Done (server : Bool) (taken : List Input) : Prop :=
  ∃ k hd kind, HeadIn server hd kind ∧
    ((taken = Blanks k ++ [hd] ∧ headOnly kind = true) ∨
     ∃ (pieces : List Bytes) (t : List Field),
       taken = Blanks k ++ hd :: (pieces.map Input.content ++ [.endBody t]))

/-- A body being read, with `rd` counting its content so far. -/
def InBody (server : Bool) (taken : List Input) (rd : Receiving) : Prop :=
  ∃ k hd pieces, HeadIn server hd rd.kind ∧ taken = Blanks k ++ hd :: pieces.map Input.content ∧
    rd.count = (Http1Spec.concat pieces).length ∧ headOnly rd.kind = false ∧
    (server = true → closeDelimited rd.kind = false)

/-- The engine's state and the lower layer's position agree. -/
structure Inv (s : State) (w : Wire) : Prop where
  stop : s.live = true → s.server = true → s.read = .head → s.stopRequests = false
  head : s.live = true → s.read = .head →
    (∃ k, w.taken = Blanks k ∧ (0 < k → w.side = DecoderSide s)) ∨ Done s.server w.taken
  body : s.live = true → ∀ rd, s.read = .body rd → InBody s.server w.taken rd
  paused : s.live = true → s.server = true → s.read = .paused → w.taken = [] ∨ Done true w.taken
  sideS : s.server = true → w.taken ≠ [] → w.side = some .request
  sideC : s.live = true → s.server = false → (s.read = .head ∨ ∃ rd, s.read = .body rd) →
    w.taken ≠ [] → ∃ m fs, w.side = some (.response m fs)

/-! ## Lists -/

theorem headIn_ne_blank {server : Bool} {hd : Input} {kind : BodyKind} (h : HeadIn server hd kind) :
    hd ≠ .blank := by
  rintro rfl; cases server <;> exact h

theorem headIn_ne_content {server : Bool} {hd : Input} {kind : BodyKind} (h : HeadIn server hd kind)
    (d : Bytes) : hd ≠ .content d := by
  rintro rfl; cases server <;> exact h

theorem cons_prefix_cons' {a b : Input} {as bs : List Input} :
    a :: as <+: b :: bs ↔ a = b ∧ as <+: bs := List.cons_prefix_cons

theorem prefix_blanks {k b : Nat} {x : Input} {xs ys : List Input} (hy : NoBlank ys)
    (hx : x ≠ .blank) (h : Blanks k ++ x :: xs <+: Blanks b ++ ys) : k = b ∧ x :: xs <+: ys := by
  induction k generalizing b with
  | zero =>
    cases b with
    | zero => exact ⟨rfl, by simpa [Blanks] using h⟩
    | succ b =>
      simp only [Blanks, List.replicate_succ, List.replicate_zero, List.nil_append,
        List.cons_append] at h
      exact absurd (cons_prefix_cons'.mp h).1 hx
  | succ k ih =>
    cases b with
    | zero =>
      simp only [Blanks, List.replicate_succ, List.replicate_zero, List.nil_append,
        List.cons_append] at h
      cases ys with
      | nil => exact absurd h (by simp)
      | cons y ys' =>
        exact absurd (cons_prefix_cons'.mp h).1.symm (hy y List.mem_cons_self)
    | succ b =>
      simp only [Blanks, List.replicate_succ, List.cons_append] at h
      obtain ⟨hb, hr⟩ := ih (cons_prefix_cons'.mp h).2
      exact ⟨by rw [hb], hr⟩

theorem prefix_single {i : Input} {ys : List Input} (h : [i] <+: ys) : ∃ r, ys = i :: r := by
  cases ys with
  | nil => exact absurd h (by simp)
  | cons y r => exact ⟨r, by rw [(cons_prefix_cons'.mp h).1]⟩

theorem content_ne_eof {d : Bytes} {c l : Bool} : (Input.content d) ≠ .eof c l := by simp

/-- The next input after some content pieces of a body. -/
theorem prefix_contents {P Q : List Bytes} {X : List Input} {i : Input}
    (hX : ∀ x ∈ X, ∀ d, x ≠ .content d)
    (h : P.map Input.content ++ [i] <+: Q.map Input.content ++ X) :
    (∃ d, i = .content d ∧ P ++ [d] <+: Q) ∨ (P = Q ∧ [i] <+: X) := by
  induction P generalizing Q with
  | nil =>
    cases Q with
    | nil => exact .inr ⟨rfl, by simpa using h⟩
    | cons q Q' =>
      simp only [List.map_nil, List.nil_append, List.map_cons, List.cons_append] at h
      obtain ⟨rfl, _⟩ := cons_prefix_cons'.mp h
      exact .inl ⟨q, rfl, by simp⟩
  | cons p P' ih =>
    cases Q with
    | nil =>
      simp only [List.map_cons, List.cons_append, List.map_nil, List.nil_append] at h
      cases X with
      | nil => exact absurd h (by simp)
      | cons x X' => exact absurd (cons_prefix_cons'.mp h).1.symm (hX x List.mem_cons_self p)
    | cons q Q' =>
      simp only [List.map_cons, List.cons_append] at h
      obtain ⟨hpq, hr⟩ := cons_prefix_cons'.mp h
      cases hpq
      rcases ih hr with ⟨d, rfl, hd⟩ | ⟨rfl, hi⟩
      · exact .inl ⟨d, rfl, by simpa using hd⟩
      · exact .inr ⟨rfl, hi⟩

/-- After an end of the body there is no further content. -/
theorem prefix_contents_end {P Q : List Bytes} {t : List Field} {X : List Input} {i : Input}
    (hX : ∀ x ∈ X, ∀ d, x ≠ .content d)
    (h : P.map Input.content ++ [.endBody t, i] <+: Q.map Input.content ++ X) :
    P = Q ∧ [.endBody t, i] <+: X := by
  induction P generalizing Q with
  | nil =>
    cases Q with
    | nil => exact ⟨rfl, by simpa using h⟩
    | cons q Q' =>
      simp only [List.map_nil, List.nil_append, List.map_cons, List.cons_append] at h
      exact absurd (cons_prefix_cons'.mp h).1 (by simp)
  | cons p P' ih =>
    cases Q with
    | nil =>
      simp only [List.map_cons, List.cons_append, List.map_nil, List.nil_append] at h
      cases X with
      | nil => exact absurd h (by simp)
      | cons x X' => exact absurd (cons_prefix_cons'.mp h).1.symm (hX x List.mem_cons_self p)
    | cons q Q' =>
      simp only [List.map_cons, List.cons_append] at h
      obtain ⟨hpq, hr⟩ := cons_prefix_cons'.mp h
      cases hpq
      obtain ⟨rfl, hi⟩ := ih hr
      exact ⟨rfl, hi⟩

/-! ## What follows a head -/


theorem prefix_cons_head {a : Input} {as ys : List Input} (h : a :: as <+: ys) :
    ∃ r, ys = a :: r := by
  cases ys with
  | nil => exact absurd h (by simp)
  | cons y r => exact ⟨r, by rw [(cons_prefix_cons'.mp h).1]⟩

theorem headIn_unique {server : Bool} {hd : Input} {a b : BodyKind} (ha : HeadIn server hd a)
    (hb : HeadIn server hd b) : a = b := by
  cases server <;> cases hd <;> simp_all [HeadIn]

theorem headIn_ne_eof {server : Bool} {hd : Input} {kind : BodyKind} (h : HeadIn server hd kind)
    (c l : Bool) : hd ≠ .eof c l := by
  rintro rfl; cases server <;> exact h

theorem headIn_ne_rejectedHead {server : Bool} {hd : Input} {kind : BodyKind}
    (h : HeadIn server hd kind) (x : Error) (m : Bytes) : hd ≠ .rejectedHead x m := by
  rintro rfl; cases server <;> exact h

/-- The tail of a body shape, without its side conditions. -/
theorem bodyShape_tail {kind : BodyKind} {pieces : List Bytes}
    {tail : List Input}
    (ht : tail = [] ∨ (∃ t, tail = [.endBody t] ∧ CanEnd kind (Http1Spec.concat pieces).length t) ∨
      ((∃ x, tail = [.brokenBody x]) ∧ headOnly kind = false)) :
    ∀ x ∈ tail, ∀ d, x ≠ .content d := by
  rcases ht with rfl | ⟨t, rfl, _⟩ | ⟨⟨x, rfl⟩, _⟩ <;> simp

theorem eofs_noContent {eofs evIns : List Input}
    (h : eofs = [] ∨ ∃ c l, eofs = [.eof c l] ∧ (evIns ≠ [] → l = false)) :
    ∀ x ∈ eofs, ∀ d, x ≠ .content d := by
  rcases h with rfl | ⟨c, l, rfl, _⟩ <;> simp

/-- The shape of a message's events after a head, on either side. -/
def HeadForm (server : Bool) (stop : Option Http1Spec.After) (evIns : List Input) : Prop :=
  evIns = [] ∨ (∃ hd kind bodyIns, evIns = hd :: bodyIns ∧ HeadIn server hd kind ∧
    BodyShape kind stop bodyIns) ∨ (∃ x m, evIns = [.rejectedHead x m])

/-! ## What the lower layer offers next -/

/-- The lower layer can give the engine the next input `i`. -/
inductive Next (s : State) (w : Wire) : Input → Prop where
  | blank : s.read = .head → (∃ k, w.taken = Blanks k) →
      (s.server = false → ∃ m fs, w.sideIn s = some (.response m fs)) → Next s w .blank
  | requestHead (r : Request) (kind : BodyKind) : s.server = true → s.read = .head →
      (∃ k, w.taken = Blanks k) → r.content = [] → r.trailers = [] → ReqKind kind →
      Next s w (.requestHead r kind)
  | rejectedRequest (r : Request) (kind : BodyKind) (x : Error) : s.server = true →
      s.read = .head → (∃ k, w.taken = Blanks k) → ReqKind kind →
      Next s w (.rejectedRequest r kind x)
  | serverRejected (x : Error) (m : Bytes) : s.server = true → s.read = .head →
      Next s w (.rejectedHead x m)
  | responseHead (e : Exchange) (rest : List Exchange) (r : Response) (kind : BodyKind) :
      s.server = false → s.read = .head → (∃ k, w.taken = Blanks k) → s.pending = e :: rest →
      w.sideIn s = some (.response e.request.method e.request.headers) →
      r.content = [] → r.trailers = [] → RespKind e r kind → Next s w (.responseHead r kind)
  | clientRejected (e : Exchange) (rest : List Exchange) (x : Error) (m : Bytes) :
      s.server = false → s.read = .head → s.pending = e :: rest → Next s w (.rejectedHead x m)
  | extra (d : Bytes) : s.server = false → s.read = .head → s.pending = [] → Next s w (.extra d)
  | eofHead (c l : Bool) : s.read = .head → Next s w (.eof c l)
  | content (rd : Receiving) (d : Bytes) : s.read = .body rd →
      CanTakeData rd.kind rd.count d.length →
      InBody s.server (w.taken ++ [.content d]) { rd with count := rd.count + d.length } →
      Next s w (.content d)
  | endBody (rd : Receiving) (t : List Field) : s.read = .body rd → CanEnd rd.kind rd.count t →
      Done s.server (w.taken ++ [.endBody t]) → Next s w (.endBody t)
  | broken (rd : Receiving) (x : Error) : s.read = .body rd → Next s w (.brokenBody x)
  | eofBody (rd : Receiving) (c : Bool) : s.read = .body rd → Next s w (.eof c false)
  | discardContent (d : Bytes) : s.read = .discard → Next s w (.content d)
  | discardEof (c l : Bool) : s.read = .discard → Next s w (.eof c l)
  | pausedEof (c l : Bool) : s.read = .paused → Next s w (.eof c l)

theorem canTakeData_of {kind : BodyKind} {pieces0 pieces : List Bytes} {d : Bytes}
    (hho : headOnly kind = false) (hne : ∀ p ∈ pieces, p ≠ [])
    (hb : ∀ n, kind = .length n → (Http1Spec.concat pieces).length ≤ n)
    (hp : pieces0 ++ [d] <+: pieces) :
    CanTakeData kind (Http1Spec.concat pieces0).length d.length := by
  have hd : d ≠ [] := hne d (hp.subset (by simp))
  have hlen := concat_prefix_length hp
  rw [concat_append] at hlen
  simp only [Http1Spec.concat, List.foldr_cons, List.foldr_nil, List.append_nil,
    List.length_append] at hlen
  refine ⟨List.length_pos_iff.mpr hd, ?_⟩
  cases kind with
  | length n =>
    have := hb n rfl
    simp only [Http1Spec.concat] at this ⊢
    omega
  | chunked _ => trivial
  | untilClose _ => trivial
  | untilCloseOpaque => trivial
  | none => cases hho
  | tunnel => cases hho
  | switched => cases hho

/-- In a body: the next content piece, the end of the body, a body error, or
the end of the stream. -/
theorem next_body {s : State} {w : Wire} {i : Input} {server : Bool} {rd : Receiving}
    {b : Nat} {evIns eofs : List Input} {stop : Option Http1Spec.After}
    (hform : HeadForm server stop evIns)
    (heofs : eofs = [] ∨ ∃ c l, eofs = [.eof c l] ∧ (evIns ≠ [] → l = false))
    (hnb : NoBlank (evIns ++ eofs)) (hs : s.server = server) (hr : s.read = .body rd)
    (hib : InBody server w.taken rd) (hp : w.taken ++ [i] <+: Blanks b ++ evIns ++ eofs) :
    Next s w i := by
  subst hs
  obtain ⟨k, hd, pieces0, hhd, htk, hcount, hho, hcd⟩ := hib
  rw [htk] at hp
  simp only [List.append_assoc, List.cons_append] at hp
  obtain ⟨_, hp1⟩ := prefix_blanks hnb (headIn_ne_blank hhd) hp
  rcases hform with rfl | ⟨hd', kind, bodyIns, rfl, hhd', hbs⟩ | ⟨x, m, rfl⟩
  · obtain ⟨r, hr'⟩ := prefix_cons_head hp1
    rcases heofs with rfl | ⟨c, l, rfl, _⟩
    · cases hr'
    · cases hr'; exact absurd rfl (headIn_ne_eof hhd c l)
  · rw [List.cons_append] at hp1
    obtain ⟨hhe, hp2⟩ := cons_prefix_cons'.mp hp1
    subst hhe
    have hk := headIn_unique hhd hhd'
    subst hk
    obtain ⟨pieces, tail, rfl, hne, hb, _, ht, _⟩ := hbs
    rw [List.append_assoc] at hp2
    have hX : ∀ x ∈ tail ++ eofs, ∀ d, x ≠ .content d := by
      intro x hx d
      rcases List.mem_append.mp hx with hx | hx
      · exact bodyShape_tail ht x hx d
      · exact eofs_noContent heofs x hx d
    rcases prefix_contents hX hp2 with ⟨d, rfl, hpd⟩ | ⟨rfl, hpi⟩
    · refine .content rd d hr ?_ ?_
      · rw [hcount]; exact canTakeData_of hho hne hb hpd
      · refine ⟨k, hd, pieces0 ++ [d], hhd, by simp [htk], ?_, hho, hcd⟩
        simp only [concat_append, List.length_append, hcount]
        simp [Http1Spec.concat]
    · rcases ht with rfl | ⟨t, rfl, hce⟩ | ⟨⟨x, rfl⟩, _⟩
      · obtain ⟨r, hr'⟩ := prefix_single hpi
        rcases heofs with rfl | ⟨c, l, rfl, hl⟩
        · cases hr'
        · cases hr'
          rw [hl (by simp)]
          exact .eofBody rd c hr
      · obtain ⟨r, hr'⟩ := prefix_single hpi
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hr'
        obtain ⟨rfl, _⟩ := hr'
        refine .endBody rd t hr (by rw [hcount]; exact hce) ?_
        exact ⟨k, hd, rd.kind, hhd, .inr ⟨pieces0, t, by simp [htk]⟩⟩
      · obtain ⟨r, hr'⟩ := prefix_single hpi
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hr'
        obtain ⟨rfl, _⟩ := hr'
        exact .broken rd x hr
  · obtain ⟨r, hr'⟩ := prefix_cons_head hp1
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hr'
    exact absurd hr'.1.symm (headIn_ne_rejectedHead hhd x m)


/-- After a complete message only the end of the stream can follow. -/
theorem next_done {s : State} {w : Wire} {i : Input} {server : Bool}
    {b : Nat} {evIns eofs : List Input} {stop : Option Http1Spec.After}
    (hform : HeadForm server stop evIns)
    (heofs : eofs = [] ∨ ∃ c l, eofs = [.eof c l] ∧ (evIns ≠ [] → l = false))
    (hnb : NoBlank (evIns ++ eofs)) (hr : s.read = .head)
    (hdone : Done server w.taken) (hp : w.taken ++ [i] <+: Blanks b ++ evIns ++ eofs) :
    Next s w i := by
  have heof : ∀ ys : List Input, [i] <+: ys → (∀ x ∈ ys, x ∈ eofs) → Next s w i := by
    intro ys hy hsub
    obtain ⟨r, rfl⟩ := prefix_single hy
    have hi := hsub i List.mem_cons_self
    rcases heofs with rfl | ⟨c, l, rfl, _⟩
    · cases hi
    · simp at hi; subst hi; exact .eofHead c l hr
  obtain ⟨k, hd, kind, hhd, ⟨htk, hho⟩ | ⟨pieces0, t, htk⟩⟩ := hdone
  · rw [htk] at hp
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hp
    obtain ⟨_, hp1⟩ := prefix_blanks hnb (headIn_ne_blank hhd) hp
    rcases hform with rfl | ⟨hd', kind', bodyIns, rfl, hhd', hbs⟩ | ⟨x, m, rfl⟩
    · obtain ⟨r, hr'⟩ := prefix_cons_head hp1
      rcases heofs with rfl | ⟨c, l, rfl, _⟩
      · cases hr'
      · cases hr'; exact absurd rfl (headIn_ne_eof hhd c l)
    · rw [List.cons_append] at hp1
      obtain ⟨hhe, hp2⟩ := cons_prefix_cons'.mp hp1
      subst hhe
      have hk := headIn_unique hhd hhd'
      subst hk
      obtain ⟨pieces, tail, rfl, _, _, hh, _, _⟩ := hbs
      obtain ⟨rfl, rfl⟩ := hh hho
      exact heof _ hp2 (fun x hx => by simpa using hx)
    · obtain ⟨r, hr'⟩ := prefix_cons_head hp1
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hr'
      exact absurd hr'.1.symm (headIn_ne_rejectedHead hhd x m)
  · rw [htk] at hp
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hp
    obtain ⟨_, hp1⟩ := prefix_blanks hnb (headIn_ne_blank hhd) hp
    rcases hform with rfl | ⟨hd', kind', bodyIns, rfl, hhd', hbs⟩ | ⟨x, m, rfl⟩
    · obtain ⟨r, hr'⟩ := prefix_cons_head hp1
      rcases heofs with rfl | ⟨c, l, rfl, _⟩
      · cases hr'
      · cases hr'; exact absurd rfl (headIn_ne_eof hhd c l)
    · rw [List.cons_append] at hp1
      obtain ⟨hhe, hp2⟩ := cons_prefix_cons'.mp hp1
      subst hhe
      obtain ⟨pieces, tail, rfl, _, _, _, ht, _⟩ := hbs
      have hX : ∀ x ∈ tail ++ eofs, ∀ d, x ≠ .content d := by
        intro x hx d
        rcases List.mem_append.mp hx with hx | hx
        · exact bodyShape_tail ht x hx d
        · exact eofs_noContent heofs x hx d
      rw [List.append_assoc] at hp2
      simp only [← List.append_assoc] at hp2
      have hp3 : pieces0.map Input.content ++ [.endBody t, i] <+:
          pieces.map Input.content ++ (tail ++ eofs) := by
        simpa [List.append_assoc] using hp2
      obtain ⟨rfl, hp4⟩ := prefix_contents_end hX hp3
      rcases ht with rfl | ⟨t', rfl, _⟩ | ⟨⟨x, rfl⟩, _⟩
      · obtain ⟨r, hr'⟩ := prefix_cons_head hp4
        rcases heofs with rfl | ⟨c, l, rfl, _⟩
        · cases hr'
        · simp at hr'
      · rw [List.cons_append, List.cons_prefix_cons] at hp4
        exact heof _ hp4.2 (fun x hx => by simpa using hx)
      · rw [List.cons_append, List.cons_prefix_cons] at hp4
        cases hp4.1
    · obtain ⟨r, hr'⟩ := prefix_cons_head hp1
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hr'
      exact absurd hr'.1.symm (headIn_ne_rejectedHead hhd x m)

theorem eofInput_eof {conn : Http1Spec.ConnEnd} {l : Bool} {i : Input} (h : EofInput conn l i) :
    ∃ c, i = .eof c l := by
  cases h <;> exact ⟨_, rfl⟩

theorem serverForm {stop : Option Http1Spec.After} {evIns : List Input}
    (h : evIns = [] ∨
       (∃ r kind bodyIns, evIns = .requestHead r kind :: bodyIns ∧ r.content = [] ∧
          r.trailers = [] ∧ ReqKind kind ∧ BodyShape kind stop bodyIns) ∨
       (∃ r kind x bodyIns, evIns = .rejectedRequest r kind x :: bodyIns ∧ ReqKind kind ∧
          BodyShape kind stop bodyIns) ∨
       (∃ x m, evIns = [.rejectedHead x m] ∧ stop = some .close)) :
    HeadForm true stop evIns := by
  rcases h with h | ⟨r, kind, bodyIns, rfl, _, _, _, hb⟩ | ⟨r, kind, x, bodyIns, rfl, _, hb⟩ |
      ⟨x, m, rfl, _⟩
  · exact .inl h
  · exact .inr (.inl ⟨_, kind, bodyIns, rfl, rfl, hb⟩)
  · exact .inr (.inl ⟨_, kind, bodyIns, rfl, rfl, hb⟩)
  · exact .inr (.inr ⟨x, m, rfl⟩)

theorem clientForm {stop : Option Http1Spec.After} {evIns : List Input} {m : Bytes}
    {P : Response → BodyKind → Prop}
    (h : evIns = [] ∨
       (∃ r kind bodyIns, evIns = .responseHead r kind :: bodyIns ∧ r.content = [] ∧
          r.trailers = [] ∧ P r kind ∧ BodyShape kind stop bodyIns) ∨
       (∃ x, evIns = [.rejectedHead x m])) :
    HeadForm false stop evIns := by
  rcases h with h | ⟨r, kind, bodyIns, rfl, _, _, _, hb⟩ | ⟨x, rfl⟩
  · exact .inl h
  · exact .inr (.inl ⟨_, kind, bodyIns, rfl, rfl, hb⟩)
  · exact .inr (.inr ⟨x, m, rfl⟩)

/-- At the start of a request: an empty line, a head, a rejection, or the end
of the stream. -/
theorem next_server_start {dcfg : DecoderConfig} {dec : Decoder} {ε : Type} {enc : Encoder ε}
    {s : State} {w : Wire} {i : Input} {k : Nat} {ins : List Input}
    (hco : CodecObligations dec dcfg true enc) (hs : s.server = true) (hr : s.read = .head)
    (htk : w.taken = Blanks k)
    (hins : CodecFeeds dcfg dec true (some .request) w.input w.conn ins)
    (hp : w.taken ++ [i] <+: ins) : Next s w i := by
  obtain ⟨b, evIns, eofs, rfl, hnb, heofs, _, hform⟩ := server_feeds hco hins
  by_cases hb : i = .blank
  · subst hb
    exact .blank hr ⟨k, htk⟩ (fun h => by rw [hs] at h; cases h)
  rw [htk, List.append_assoc] at hp
  obtain ⟨_, hp1⟩ := prefix_blanks (xs := []) hnb hb hp
  obtain ⟨rest, hrest⟩ := prefix_single hp1
  rcases hform with rfl | ⟨r, kind, bodyIns, rfl, hc, ht, hk, _⟩ |
      ⟨r, kind, x, bodyIns, rfl, hk, _⟩ | ⟨x, m, rfl, _⟩
  · rcases heofs with rfl | ⟨c, l, rfl, _⟩
    · cases hrest
    · simp at hrest; rw [← hrest.1]; exact .eofHead c l hr
  · simp at hrest; rw [← hrest.1]; exact .requestHead r kind hs hr ⟨k, htk⟩ hc ht hk
  · simp at hrest; rw [← hrest.1]; exact .rejectedRequest r kind x hs hr ⟨k, htk⟩ hk
  · simp at hrest; rw [← hrest.1]; exact .serverRejected x m hs hr

/-- At the start of a response: an empty line, a head, a rejection, the end of
the stream, or octets with no request outstanding. -/
theorem next_client_start {dcfg : DecoderConfig} {dec : Decoder} {ε : Type} {enc : Encoder ε}
    {s : State} {w : Wire} {i : Input} {k : Nat} {ins : List Input}
    (hco : CodecObligations dec dcfg false enc) (hs : s.server = false) (hr : s.read = .head)
    (htk : w.taken = Blanks k) (hside : w.sideIn s = DecoderSide s)
    (hins : CodecFeeds dcfg dec false (w.sideIn s) w.input w.conn ins)
    (hp : w.taken ++ [i] <+: ins) : Next s w i := by
  cases hpend : s.pending with
  | nil =>
    have hd : DecoderSide s = none := by unfold DecoderSide; rw [hs, hpend]; rfl
    rw [hside, hd] at hins
    unfold CodecFeeds at hins
    have hone : ∀ x, ins = [x] → x ≠ .blank → i = x := by
      intro x hx hxb
      rw [hx, htk] at hp
      cases k with
      | zero => simpa [Blanks] using hp
      | succ k =>
        simp only [Blanks, List.replicate_succ, List.cons_append] at hp
        exact absurd (cons_prefix_cons'.mp hp).1.symm hxb
    rcases hins with ⟨_, hx⟩ | ⟨_, _, i', hi', hx⟩
    · rw [hone _ hx (by simp)]; exact .extra _ hs hr hpend
    · obtain ⟨c, rfl⟩ := eofInput_eof hi'
      rw [hone _ hx (by simp)]; exact .eofHead _ _ hr
  | cons e rest =>
    have hd : DecoderSide s = some (.response e.request.method e.request.headers) := by
      unfold DecoderSide; rw [hs, hpend]; rfl
    rw [hside, hd] at hins
    obtain ⟨b, evIns, eofs, rfl, hnb, heofs, _, hform⟩ := client_feeds hco hins
    by_cases hb : i = .blank
    · subst hb
      exact .blank hr ⟨k, htk⟩ (fun _ => ⟨_, _, by rw [hside, hd]⟩)
    rw [htk, List.append_assoc] at hp
    obtain ⟨_, hp1⟩ := prefix_blanks (xs := []) hnb hb hp
    obtain ⟨r', hrest⟩ := prefix_single hp1
    rcases hform with rfl | ⟨r, kind, bodyIns, rfl, hc, ht, hk, _⟩ | ⟨x, rfl⟩
    · rcases heofs with rfl | ⟨c, l, rfl, _⟩
      · cases hrest
      · simp at hrest; rw [← hrest.1]; exact .eofHead c l hr
    · simp at hrest; rw [← hrest.1]
      exact .responseHead e rest r kind hs hr ⟨k, htk⟩ hpend (by rw [hside, hd]) hc ht (hk e rfl)
    · simp at hrest; rw [← hrest.1]; exact .clientRejected e rest x _ hs hr hpend

theorem done_ne_nil {server : Bool} {taken : List Input} (h : Done server taken) : taken ≠ [] := by
  obtain ⟨k, hd, _, _, ⟨rfl, _⟩ | ⟨_, _, rfl⟩⟩ := h <;> simp

theorem inBody_ne_nil {server : Bool} {taken : List Input} {rd : Receiving}
    (h : InBody server taken rd) : taken ≠ [] := by
  obtain ⟨k, hd, _, _, rfl, _⟩ := h; simp

theorem sideIn_of_ne {w : Wire} {s : State} (h : w.taken ≠ []) : w.sideIn s = w.side := by
  unfold Wire.sideIn; rw [ite_eq_right h]

/-- Everything the lower layer offers in a live state is one of `Next`. -/
theorem next_of_offered {dcfg : DecoderConfig} {dec : Decoder} {ε : Type} {enc : Encoder ε}
    {s : State} {w : Wire} {i : Input}
    (hco : CodecObligations dec dcfg s.server enc) (hinv : Inv s w) (hl : s.live = true)
    (ho : Offered dcfg dec s w i) : Next s w i := by
  unfold Offered at ho
  cases hrd : s.read with
  | head =>
    rw [hrd] at ho
    obtain ⟨ins, hins, hp⟩ := ho
    rcases hinv.head hl hrd with ⟨k, htk, hk⟩ | hdone
    · have hside : w.sideIn s = DecoderSide s := by
        unfold Wire.sideIn
        split
        · rfl
        · rename_i hne
          refine hk (Nat.pos_of_ne_zero ?_)
          rintro rfl; exact hne (by rw [htk]; rfl)
      cases hsv : s.server
      · rw [hsv] at hco hins
        exact next_client_start hco hsv hrd htk hside hins hp
      · rw [hsv] at hco hins
        have hd : DecoderSide s = some .request := by unfold DecoderSide; rw [hsv]; rfl
        rw [hside, hd] at hins
        exact next_server_start hco hsv hrd htk hins hp
    · have hne := done_ne_nil hdone
      rw [sideIn_of_ne hne] at hins
      cases hsv : s.server
      · rw [hsv] at hco hins hdone
        obtain ⟨m, fs, hw⟩ := hinv.sideC hl hsv (.inl hrd) hne
        rw [hw] at hins
        obtain ⟨b, evIns, eofs, rfl, hnb, heofs, _, hform⟩ := client_feeds hco hins
        exact next_done (clientForm hform) heofs hnb hrd hdone hp
      · rw [hsv] at hco hins hdone
        rw [hinv.sideS hsv hne] at hins
        obtain ⟨b, evIns, eofs, rfl, hnb, heofs, _, hform⟩ := server_feeds hco hins
        exact next_done (serverForm hform) heofs hnb hrd hdone hp
  | body rd =>
    rw [hrd] at ho
    obtain ⟨ins, hins, hp⟩ := ho
    have hib := hinv.body hl rd hrd
    have hne := inBody_ne_nil hib
    rw [sideIn_of_ne hne] at hins
    cases hsv : s.server
    · rw [hsv] at hco hins hib
      obtain ⟨m, fs, hw⟩ := hinv.sideC hl hsv (.inr ⟨rd, hrd⟩) hne
      rw [hw] at hins
      obtain ⟨b, evIns, eofs, rfl, hnb, heofs, _, hform⟩ := client_feeds hco hins
      exact next_body (clientForm hform) heofs hnb hsv hrd hib hp
    · rw [hsv] at hco hins hib
      rw [hinv.sideS hsv hne] at hins
      obtain ⟨b, evIns, eofs, rfl, hnb, heofs, _, hform⟩ := server_feeds hco hins
      exact next_body (serverForm hform) heofs hnb hsv hrd hib hp
  | discard =>
    rw [hrd] at ho
    rcases ho with ⟨d, _, _, rfl⟩ | ⟨_, l, hi⟩
    · exact .discardContent d hrd
    · obtain ⟨c, rfl⟩ := eofInput_eof hi; exact .discardEof _ _ hrd
  | paused =>
    rw [hrd] at ho
    obtain ⟨_, l, hi⟩ := ho
    obtain ⟨c, rfl⟩ := eofInput_eof hi; exact .pausedEof _ _ hrd
  | ended =>
    rw [hrd] at ho
    exact ho.elim

end HttpSpec.Interface
