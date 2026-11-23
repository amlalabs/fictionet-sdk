import Http1Properties.NeverStuck

/-! # `ClientTraceOk`, one event at a time

`ClientTraceOk` judges each event with the events before it and the events
after it. `ClientStepOk` is the same rule looking back only: the two clauses
that name the next event ("the client closes after this response") are read at
that next event (`ClientEvent.closeDue`). The two are the same rule
(`clientTraceOk_iff_steps`), so a run that adds one event at a time meets
`ClientTraceOk` exactly when each event meets `ClientStepOk` after the events
so far (`clientTraceOk_snoc`).
-/

namespace Http1Spec

set_option autoImplicit false

/-- The last event is a response the client closes after (the close
`ClientEvent.owes` names). -/
def ClientEvent.closeDue (ch : Choices) (es : List ClientEvent) : Prop :=
  ∃ pre m s v fs t, es = pre ++ [.recvResponse m s v fs t] ∧
    (responseClosesAfter ch s v fs t ∨
      ((∃ m', ClientEvent.sendRequest m' true ∈ pre) ∧ isInformational s = false ∧
        sends pre = finals pre + 1))

theorem ClientEvent.owes_iff (ch : Choices) (es : List ClientEvent) :
    ClientEvent.owes ch es ↔ ClientEvent.close ∉ es ∧ ClientEvent.closeDue ch es := Iff.rfl

/-- What `ClientTraceOk` asks of event `e` after the events `pre`. -/
def ClientStepOk (ch : Choices) (retry persistent : Bool) (pre : List ClientEvent)
    (e : ClientEvent) : Prop :=
  ClientEvent.close ∉ pre ∧
  ((∃ m s v fs t, ClientEvent.recvResponse m s v fs t ∈ pre ∧
    (s = 101 ∨ (m = str "CONNECT" ∧ isSuccessful s = true))) → e = .close) ∧
  (∀ m c, e = .sendRequest m c →
    (∀ m', ¬ (ClientEvent.sendRequest m' true ∈ pre)) ∧
    (∀ m' s v fs t, ClientEvent.recvResponse m' s v fs t ∈ pre → ¬ responseEnds ch v fs t) ∧
    (retry = true → sends pre ≥ 1 → finals pre ≥ 1) ∧
    (persistent = false → c = true)) ∧
  (e = .deliverUnsolicited → False) ∧
  (∀ m s v fs t, e = .recvResponse m s v fs t → (outstandingMethods pre).head? = some m) ∧
  (ClientEvent.closeDue ch pre → e = .close)

theorem clientTraceOk_iff_steps (ch : Choices) (retry persistent : Bool) (es : List ClientEvent) :
    ClientTraceOk ch retry persistent es ↔
      ∀ pre e post, es = pre ++ e :: post → ClientStepOk ch retry persistent pre e := by
  constructor
  · intro h pre e post hs
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := h pre e post hs
    refine ⟨h1, h2, h3, h4, fun m s v fs t he => (h5 m s v fs t he).1, ?_⟩
    rintro ⟨q, m, s, v, fs, t, rfl, hd⟩
    have hq := h q (.recvResponse m s v fs t) (e :: post) (by simp [hs])
    have : (e :: post).head? = some .close ∨ e :: post = [] := by
      rcases hd with hd | ⟨⟨m', hm'⟩, hi, hn⟩
      · exact (hq.2.2.2.2.1 m s v fs t rfl).2 hd
      · exact hq.2.2.2.2.2 m' m s v fs t hm' rfl hi hn
    simpa using this
  · intro h pre e post hs
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := h pre e post hs
    have next : ClientEvent.closeDue ch (pre ++ [e]) → post.head? = some .close ∨ post = [] := by
      intro hd
      cases post with
      | nil => exact Or.inr rfl
      | cons x rest =>
        have := (h (pre ++ [e]) x rest (by simp [hs])).2.2.2.2.2 hd
        exact Or.inl (by simp [this])
    exact ⟨h1, h2, h3, h4,
      fun m s v fs t he => ⟨h5 m s v fs t he,
        fun hc => next ⟨pre, m, s, v, fs, t, by rw [he], Or.inl hc⟩⟩,
      fun m m' s v fs t hm he hi hn =>
        next ⟨pre, m', s, v, fs, t, by rw [he], Or.inr ⟨⟨m, hm⟩, hi, hn⟩⟩⟩

theorem clientTraceOk_nil (ch : Choices) (retry persistent : Bool) :
    ClientTraceOk ch retry persistent [] := by
  intro pre e post h
  cases pre <;> cases h

/-- A run grows by one event: the rule holds after it exactly when it held
before and the new event meets the rule after the events so far. -/
theorem clientTraceOk_snoc (ch : Choices) (retry persistent : Bool) (es : List ClientEvent)
    (e : ClientEvent) :
    ClientTraceOk ch retry persistent (es ++ [e]) ↔
      ClientTraceOk ch retry persistent es ∧ ClientStepOk ch retry persistent es e := by
  rw [clientTraceOk_iff_steps, clientTraceOk_iff_steps]
  constructor
  · intro h
    refine ⟨fun pre x post hs => h pre x (post ++ [e]) (by simp [hs]), h es e [] rfl⟩
  · rintro ⟨h, he⟩ pre x post hs
    rcases Properties.snoc_split hs with ⟨post0, hes, -⟩ | ⟨rfl, rfl, -⟩
    · exact h pre x post0 hes
    · exact he

/-- The client may stop exactly where every event met the rule and no close is
due. -/
theorem clientStopOk_iff (ch : Choices) (retry persistent : Bool) (es : List ClientEvent) :
    ClientStopOk ch retry persistent es ↔
      ClientTraceOk ch retry persistent es ∧
        ¬ (ClientEvent.close ∉ es ∧ ClientEvent.closeDue ch es) := Iff.rfl

end Http1Spec
