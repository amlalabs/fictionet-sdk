import Http1Reference.Client
import Http1ContentCuts

/-!
# The client report when more octets follow

Helpers for `responseOpen_stop_append` and `responseOpen_grows` of
`ClientOk.lean`: a response that ended stays the same response, and an
unfinished one only gains events.
-/

namespace Http1Spec.Ref

open Interface

set_option autoImplicit false

namespace ClientFacts

/-! ## Content events -/

theorem contentEvents_nil : contentEvents [] = [] := rfl

theorem contentEvents_ne {c : Bytes} (h : c ≠ []) : contentEvents c = [.content c] := by
  cases c with
  | nil => exact absurd rfl h
  | cons x c => rfl

/-- Two content reports in a row join to the report of both. -/
theorem joinContent_contentEvents_append (c d : Bytes) :
    joinContent (contentEvents c ++ contentEvents d) = joinContent (contentEvents (c ++ d)) := by
  cases c with
  | nil => simp [contentEvents_nil]
  | cons x c =>
    cases d with
    | nil => simp [contentEvents_nil]
    | cons y d => simp [contentEvents, joinContent]

/-- A head and the content so far grow into the head, more content, and
whatever follows. -/
theorem grow_content {c c' : Bytes} (hp : c <+: c') (head : Event) (tail : List Event) :
    EventsGrow (head :: contentEvents c) (head :: contentEvents c' ++ tail) := by
  obtain ⟨d, rfl⟩ := hp
  refine ⟨contentEvents d ++ tail, ?_⟩
  have e : joinContent ([head] ++ (contentEvents c ++ contentEvents d)) =
      joinContent ([head] ++ contentEvents (c ++ d)) :=
    joinContent_append_congr rfl (joinContent_contentEvents_append c d)
  have := joinContent_append_congr e (rfl : joinContent tail = joinContent tail)
  simpa [List.append_assoc] using this

/-! ## What follows a message -/

theorem afterMessage_append (ch : Choices) (sl : StatusLine) (fs : List Field)
    (rest more : Bytes) :
    afterMessage ch sl fs (rest ++ more) = afterAppend more (afterMessage ch sl fs rest) := by
  unfold afterMessage
  by_cases h1 : faultyFramingB sl fs = true
  · simp [h1, afterAppend]
  · by_cases h2 : persistsB ch sl.version fs = true
    · simp [h1, h2, afterAppend]
    · simp [h1, h2, afterAppend]

/-! ## The body -/

/-- A body that ended stays the same body when more octets follow. -/
theorem responseBody_stop_append (cfg : DecoderConfig) (sl : StatusLine) (fs : List Field)
    (head : Event) (kind : BodyKind) (ah more : Bytes) (a : After)
    (h : (responseBody cfg sl fs head kind ah).stop = some a) (ha : a ≠ .close) :
    responseBody cfg sl fs head kind (ah ++ more) =
      ⟨(responseBody cfg sl fs head kind ah).events, some (afterAppend more a)⟩ := by
  cases kind with
  | none =>
    simp only [responseBody, Option.some.injEq] at h ⊢
    subst h
    rw [afterMessage_append]
  | tunnel =>
    simp only [responseBody, Option.some.injEq] at h ⊢
    subst h
    by_cases hf : faultyFramingB sl fs = true <;> simp [hf, afterAppend]
  | switched =>
    simp only [responseBody, Option.some.injEq] at h ⊢
    subst h
    by_cases hf : faultyFramingB sl fs = true <;> simp [hf, afterAppend]
  | length n =>
    simp only [responseBody] at h ⊢
    by_cases h0 : (n == 0) = true
    · simp only [h0, ↓reduceIte, Option.some.injEq] at h ⊢
      subst h
      rw [afterMessage_append]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases hn : n ≤ ah.length
      · have hn' : n ≤ (ah ++ more).length := by
          simp only [List.length_append]; omega
        simp only [hn, hn', ↓reduceIte, Option.some.injEq] at h ⊢
        subst h
        rw [List.take_append_of_le_length hn, List.drop_append_of_le_length hn,
          afterMessage_append]
      · simp [hn] at h
  | chunked o =>
    simp only [responseBody] at h ⊢
    cases hr : chunkedRun false (clientBodyLimits cfg) ah with
    | done c ts rest =>
      rw [hr] at h
      simp only [Option.some.injEq] at h
      subst h
      rw [chunkedRun_done_append false (clientBodyLimits cfg) ah c rest more ts hr]
      simp only [afterMessage_append]
    | more c => rw [hr] at h; simp at h
    | broken c e =>
      rw [hr] at h
      have hc : a = .close := by
        by_cases he : e = .badChunked
        · simpa [he] using h.symm
        · simpa [he] using h.symm
      exact absurd hc ha
  | untilClose tcs => simp [responseBody] at h
  | untilCloseOpaque => simp [responseBody] at h

/-- An unfinished body only gains events when more octets follow. -/
theorem responseBody_grows (cfg : DecoderConfig) (sl : StatusLine) (fs : List Field)
    (head : Event) (kind : BodyKind) (ah more : Bytes)
    (h : (responseBody cfg sl fs head kind ah).stop = none) :
    EventsGrow (responseBody cfg sl fs head kind ah).events
      (responseBody cfg sl fs head kind (ah ++ more)).events := by
  cases kind with
  | none => simp [responseBody] at h
  | tunnel => simp [responseBody] at h
  | switched => simp [responseBody] at h
  | length n =>
    simp only [responseBody] at h ⊢
    by_cases h0 : (n == 0) = true
    · simp [h0] at h
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases hn : n ≤ ah.length
      · simp [hn] at h
      · simp only [hn, ↓reduceIte]
        by_cases hn' : n ≤ (ah ++ more).length
        · simp only [hn', ↓reduceIte]
          have hpre : ah <+: (ah ++ more).take n := by
            rw [List.take_append]
            exact ⟨_, by rw [List.take_of_length_le (by omega)]⟩
          have hne : (ah ++ more).take n ≠ [] := by
            intro he
            have hl := congrArg List.length he
            simp only [List.length_take, List.length_nil] at hl
            have : n ≠ 0 := by simpa using h0
            omega
          have := grow_content hpre head [.endBody []]
          rw [contentEvents_ne hne] at this
          exact this
        · simp only [hn', ↓reduceIte]
          have := grow_content (List.prefix_append ah more) head []
          simpa using this
  | chunked o =>
    simp only [responseBody] at h ⊢
    cases hr : chunkedRun false (clientBodyLimits cfg) ah with
    | done c ts rest => rw [hr] at h; simp at h
    | broken c e => rw [hr] at h; by_cases he : e = .badChunked <;> simp [he] at h
    | more c =>
      have hp := chunkedRun_more_append false (clientBodyLimits cfg) ah c more hr
      cases hr' : chunkedRun false (clientBodyLimits cfg) (ah ++ more) with
      | done c' ts rest =>
        rw [hr'] at hp
        simp only [ChunkRun.content] at hp
        simpa using grow_content hp head [.endBody ts]
      | more c' =>
        rw [hr'] at hp
        simp only [ChunkRun.content] at hp
        simpa using grow_content hp head []
      | broken c' e =>
        rw [hr'] at hp
        simp only [ChunkRun.content] at hp
        by_cases he : e = .badChunked
        · simpa [he] using grow_content hp head [.brokenBody .badChunked]
        · simpa [he] using grow_content hp head []
  | untilClose tcs =>
    simp only [responseBody]
    simpa using grow_content (List.prefix_append ah more) head []
  | untilCloseOpaque =>
    simp only [responseBody]
    simpa using grow_content (List.prefix_append ah more) head []

/-! ## The report -/

/-- The report on a complete head. -/
theorem responseOpen_complete (cfg : DecoderConfig) (method p start : Bytes)
    (fls : List Bytes) (ah : Bytes)
    (hh : headOf cfg.choices false p = .complete start fls ah) :
    responseOpen cfg method p =
      match parseStatusLine start, parseFieldsFold fls with
      | some sl, some fs =>
        match framingF cfg.choices ⟨false, method, sl.code, fs⟩ with
        | .error e => ⟨[.rejectedResponse (some e)], some .close⟩
        | .ok kind =>
          if overCountB kind then gaveUp
          else responseBody cfg sl fs (.responseHead (deliverResponse sl fs kind) kind)
            kind ah
      | _, _ => ⟨[.rejectedResponse none], some .close⟩ := by
  simp only [responseOpen, hh]
  rfl

/-- The report on a head that decodes and frames, with a length the client counts. -/
theorem responseOpen_framed (cfg : DecoderConfig) (method p start : Bytes)
    (fls : List Bytes) (ah : Bytes) (sl : StatusLine) (fs : List Field) (kind : BodyKind)
    (hh : headOf cfg.choices false p = .complete start fls ah)
    (hs : parseStatusLine start = some sl) (hf : parseFieldsFold fls = some fs)
    (hk : framingF cfg.choices ⟨false, method, sl.code, fs⟩ = .ok kind)
    (ho : overCountB kind = false) :
    responseOpen cfg method p =
      responseBody cfg sl fs (.responseHead (deliverResponse sl fs kind) kind) kind ah := by
  rw [responseOpen_complete cfg method p start fls ah hh]
  simp only [hs, hf, hk, ho, Bool.false_eq_true, ↓reduceIte]

/-- The report on a head that decodes and frames a length the client cannot count. -/
theorem responseOpen_overCount (cfg : DecoderConfig) (method p start : Bytes)
    (fls : List Bytes) (ah : Bytes) (sl : StatusLine) (fs : List Field) (kind : BodyKind)
    (hh : headOf cfg.choices false p = .complete start fls ah)
    (hs : parseStatusLine start = some sl) (hf : parseFieldsFold fls = some fs)
    (hk : framingF cfg.choices ⟨false, method, sl.code, fs⟩ = .ok kind)
    (ho : overCountB kind = true) : responseOpen cfg method p = gaveUp := by
  rw [responseOpen_complete cfg method p start fls ah hh]
  simp only [hs, hf, hk, ho, ↓reduceIte]

/-- The report on a head that decodes and has a framing error. -/
theorem responseOpen_framingError (cfg : DecoderConfig) (method p start : Bytes)
    (fls : List Bytes) (ah : Bytes) (sl : StatusLine) (fs : List Field) (e : FramingError)
    (hh : headOf cfg.choices false p = .complete start fls ah)
    (hs : parseStatusLine start = some sl) (hf : parseFieldsFold fls = some fs)
    (hk : framingF cfg.choices ⟨false, method, sl.code, fs⟩ = .error e) :
    responseOpen cfg method p = ⟨[.rejectedResponse (some e)], some .close⟩ := by
  rw [responseOpen_complete cfg method p start fls ah hh]
  simp only [hs, hf, hk]

/-- The report on a complete head that does not decode. -/
theorem responseOpen_undecodable (cfg : DecoderConfig) (method p start : Bytes)
    (fls : List Bytes) (ah : Bytes)
    (hh : headOf cfg.choices false p = .complete start fls ah)
    (hn : parseStatusLine start = none ∨ parseFieldsFold fls = none) :
    responseOpen cfg method p = ⟨[.rejectedResponse none], some .close⟩ := by
  rw [responseOpen_complete cfg method p start fls ah hh]
  rcases hn with hn | hn
  · simp only [hn]
  · cases hs : parseStatusLine start <;> simp only [hn]

/-- The report on an unfinished head: the client gives up on an LF with no CR
before it and on a head longer than it holds, else it waits. -/
theorem responseOpen_unfinished (cfg : DecoderConfig) (method p : Bytes)
    (hh : ∀ start fls ah, headOf cfg.choices false p ≠ .complete start fls ah) :
    responseOpen cfg method p =
      if headOf cfg.choices false p = .bareLF ∨ p.length > cfg.limits.maxHeader then gaveUp
      else ⟨[], none⟩ := by
  unfold responseOpen
  cases hs : headOf cfg.choices false p with
  | complete start fls ah => exact absurd hs (hh start fls ah)
  | inFields start lines tail =>
    simp only [hs]
    by_cases hl : p.length > cfg.limits.maxHeader <;> simp [hl]
  | inStart tail =>
    simp only [hs]
    by_cases hl : p.length > cfg.limits.maxHeader <;> simp [hl]
  | bareLF => simp [hs]

/-- The cases of a report, by the head the octets hold. -/
theorem responseOpen_cases (cfg : DecoderConfig) (method p : Bytes) :
    (∃ start fls ah sl fs kind, headOf cfg.choices false p = .complete start fls ah ∧
      parseStatusLine start = some sl ∧ parseFieldsFold fls = some fs ∧
      framingF cfg.choices ⟨false, method, sl.code, fs⟩ = .ok kind ∧ overCountB kind = false ∧
      responseOpen cfg method p = responseBody cfg sl fs
        (.responseHead (deliverResponse sl fs kind) kind) kind ah) ∨
    (∃ start fls ah sl fs e, headOf cfg.choices false p = .complete start fls ah ∧
      parseStatusLine start = some sl ∧ parseFieldsFold fls = some fs ∧
      framingF cfg.choices ⟨false, method, sl.code, fs⟩ = .error e ∧
      responseOpen cfg method p = ⟨[.rejectedResponse (some e)], some .close⟩) ∨
    (∃ start fls ah, headOf cfg.choices false p = .complete start fls ah ∧
      (parseStatusLine start = none ∨ parseFieldsFold fls = none) ∧
      responseOpen cfg method p = ⟨[.rejectedResponse none], some .close⟩) ∨
    ((∀ start fls ah, headOf cfg.choices false p ≠ .complete start fls ah) ∧
      responseOpen cfg method p =
        if headOf cfg.choices false p = .bareLF ∨ p.length > cfg.limits.maxHeader then gaveUp
        else ⟨[], none⟩) ∨
    (∃ start fls ah sl fs kind, headOf cfg.choices false p = .complete start fls ah ∧
      parseStatusLine start = some sl ∧ parseFieldsFold fls = some fs ∧
      framingF cfg.choices ⟨false, method, sl.code, fs⟩ = .ok kind ∧ overCountB kind = true ∧
      responseOpen cfg method p = gaveUp) := by
  by_cases hc : ∃ start fls ah, headOf cfg.choices false p = .complete start fls ah
  · obtain ⟨start, fls, ah, hh⟩ := hc
    cases hs : parseStatusLine start with
    | none =>
      exact Or.inr (Or.inr (Or.inl ⟨start, fls, ah, hh, Or.inl hs,
        responseOpen_undecodable cfg method p start fls ah hh (Or.inl hs)⟩))
    | some sl =>
      cases hf : parseFieldsFold fls with
      | none =>
        exact Or.inr (Or.inr (Or.inl ⟨start, fls, ah, hh, Or.inr hf,
          responseOpen_undecodable cfg method p start fls ah hh (Or.inr hf)⟩))
      | some fs =>
        cases hk : framingF cfg.choices ⟨false, method, sl.code, fs⟩ with
        | error e =>
          exact Or.inr (Or.inl ⟨start, fls, ah, sl, fs, e, hh, hs, hf, hk,
            responseOpen_framingError cfg method p start fls ah sl fs e hh hs hf hk⟩)
        | ok kind =>
          cases ho : overCountB kind with
          | false =>
            exact Or.inl ⟨start, fls, ah, sl, fs, kind, hh, hs, hf, hk, ho,
              responseOpen_framed cfg method p start fls ah sl fs kind hh hs hf hk ho⟩
          | true =>
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨start, fls, ah, sl, fs, kind, hh, hs, hf, hk, ho,
              responseOpen_overCount cfg method p start fls ah sl fs kind hh hs hf hk ho⟩)))
  · have hne : ∀ start fls ah, headOf cfg.choices false p ≠ .complete start fls ah :=
      fun start fls ah h => hc ⟨start, fls, ah, h⟩
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hne, responseOpen_unfinished cfg method p hne⟩)))

theorem gaveUp_stop : gaveUp.stop = some .close := rfl

theorem responseOpen_stop_append' (cfg : DecoderConfig) (method : Bytes) (p more : Bytes)
    (a : After) (h : (responseOpen cfg method p).stop = some a) (ha : a ≠ .close) :
    responseOpen cfg method (p ++ more) =
      ⟨(responseOpen cfg method p).events, some (afterAppend more a)⟩ := by
  rcases responseOpen_cases cfg method p with
    ⟨start, fls, ah, sl, fs, kind, hh, hs, hf, hk, ho, hr⟩ |
    ⟨_, _, _, _, _, e, _, _, _, _, hr⟩ | ⟨_, _, _, _, _, hr⟩ | ⟨_, hr⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, hr⟩
  · have hh' := headOf_complete_append cfg.choices false p more start fls ah hh
    rw [responseOpen_framed cfg method (p ++ more) start fls (ah ++ more) sl fs kind hh' hs hf hk
      ho, hr]
    rw [hr] at h
    exact responseBody_stop_append cfg sl fs _ kind ah more a h ha
  · rw [hr] at h
    simp only [Option.some.injEq] at h
    exact absurd h.symm ha
  · rw [hr] at h
    simp only [Option.some.injEq] at h
    exact absurd h.symm ha
  · rw [hr] at h
    by_cases hl : headOf cfg.choices false p = .bareLF ∨ p.length > cfg.limits.maxHeader
    · simp only [hl, ↓reduceIte, gaveUp_stop, Option.some.injEq] at h
      exact absurd h.symm ha
    · simp [hl] at h
  · rw [hr, gaveUp_stop] at h
    simp only [Option.some.injEq] at h
    exact absurd h.symm ha

theorem responseOpen_grows' (cfg : DecoderConfig) (method : Bytes) (p more : Bytes)
    (h : (responseOpen cfg method p).stop = none) :
    EventsGrow (responseOpen cfg method p).events (responseOpen cfg method (p ++ more)).events := by
  rcases responseOpen_cases cfg method p with
    ⟨start, fls, ah, sl, fs, kind, hh, hs, hf, hk, ho, hr⟩ |
    ⟨_, _, _, _, _, e, _, _, _, _, hr⟩ | ⟨_, _, _, _, _, hr⟩ | ⟨_, hr⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, hr⟩
  · have hh' := headOf_complete_append cfg.choices false p more start fls ah hh
    rw [responseOpen_framed cfg method (p ++ more) start fls (ah ++ more) sl fs kind hh' hs hf hk
      ho, hr]
    rw [hr] at h
    exact responseBody_grows cfg sl fs _ kind ah more h
  · rw [hr] at h; simp at h
  · rw [hr] at h; simp at h
  · rw [hr] at h ⊢
    by_cases hl : headOf cfg.choices false p = .bareLF ∨ p.length > cfg.limits.maxHeader
    · simp [hl, gaveUp_stop] at h
    · simp only [hl, ↓reduceIte]
      exact ⟨_, by rw [List.nil_append]⟩
  · rw [hr, gaveUp_stop] at h; simp at h

end ClientFacts

end Http1Spec.Ref
