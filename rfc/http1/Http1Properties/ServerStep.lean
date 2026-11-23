import Http1Properties.NeverStuck

/-! # `ServerTraceOk`, one event at a time

`ServerStepOk` is `ServerTraceOk` looking back only: the clause that names the
next event ("the server closes after this response") is read at that next
event (`ServerEvent.closeDue`). The two are the same rule
(`serverTraceOk_iff_steps`), so a run that adds one event at a time meets
`ServerTraceOk` exactly when each event meets `ServerStepOk` after the events
so far (`serverTraceOk_snoc`).
-/

namespace Http1Spec

set_option autoImplicit false

/-- The last event is a response the server closes after (the first duty of
`ServerEvent.owes`). -/
def ServerEvent.closeDue (ch : Choices) (es : List ServerEvent) : Prop :=
  ∃ pre i s c, es = pre ++ [.sendResponse i s c] ∧
    (c = true ∨ (isInformational s = false ∧
      (ServerEvent.reqCloses pre i ∨ ServerEvent.reqMustClose ch pre i)))

/-- What `ServerTraceOk` asks of event `e` after the events `pre`. -/
def ServerStepOk (ch : Choices) (persistent : Bool) (safe : Bytes → Bool)
    (pre : List ServerEvent) (e : ServerEvent) : Prop :=
  (ServerEvent.close ∈ pre → e = .peerClosed ∧ ServerEvent.peerClosed ∉ pre) ∧
  ((∃ i s c, ServerEvent.sendResponse i s c ∈ pre ∧
    ServerEvent.switchesAt pre i s) → e = .close) ∧
  (∀ i s c, e = .sendResponse i s c →
    (∃ m v fs, ServerEvent.recvRequest i m v fs ∈ pre) ∧
    ¬ ServerEvent.answered pre i ∧
    (∀ j, j < i → ∃ s' c', ServerEvent.sendResponse j s' c' ∈ pre ∧ isInformational s' = false) ∧
    (isInformational s = true → ∀ m v fs, ServerEvent.recvRequest i m v fs ∈ pre → v ≠ http10) ∧
    (isInformational s = true → ¬ ServerEvent.answered pre i) ∧
    (persistent = false → isInformational s = false → c = true) ∧
    (s = 101 → ∀ m v fs, ServerEvent.recvRequest i m v fs ∈ pre →
      countOf fs (str "Upgrade") > 0 → hasExpect100 fs →
      ∃ c', ServerEvent.sendResponse i 100 c' ∈ pre) ∧
    ¬ ServerEvent.switchedBefore pre i) ∧
  (∀ j m v fs, e = .recvRequest j m v fs →
    j = (pre.filter (fun ev => match ev with | .recvRequest .. => true | _ => false)).length ∧
    ¬ ServerEvent.switchedBefore pre j) ∧
  (∀ i, e = .process i →
    (∃ m v fs, ServerEvent.recvRequest i m v fs ∈ pre) ∧
    ServerEvent.process i ∉ pre ∧ ¬ ServerEvent.answered pre i ∧
    (∀ j, j < i → ¬ ServerEvent.reqCloses pre j) ∧
    (∀ j s, ¬ ServerEvent.sendResponse j s true ∈ pre) ∧
    ¬ ServerEvent.switchedBefore pre i ∧
    (∀ j, ServerEvent.processing pre j →
      ∀ k m, (k = j ∨ k = i) → ServerEvent.methodOf pre k m →
        safeMethodKnown safe m = true)) ∧
  (∀ i, e = .finishProcessing i → ServerEvent.process i ∈ pre ∧
    ServerEvent.finishProcessing i ∉ pre) ∧
  (ServerEvent.closeDue ch pre → e = .close) ∧
  (∀ i, ServerEvent.continueDue ch pre i →
    (∃ s c, e = .sendResponse i s c ∧ (s = 100 ∨ isInformational s = false)) ∨
    e = .process i ∨ e = .finishProcessing i ∨ e = .recvContent i ∨
    (∃ j m v fs, e = .recvRequest j m v fs) ∨ e = .close ∨ e = .peerClosed)

theorem serverTraceOk_iff_steps (ch : Choices) (persistent : Bool) (safe : Bytes → Bool)
    (es : List ServerEvent) :
    ServerTraceOk ch persistent safe es ↔
      ∀ pre e post, es = pre ++ e :: post → ServerStepOk ch persistent safe pre e := by
  constructor
  · intro h pre e post hs
    obtain ⟨h1, h2, h3, h4, h5, h6, -, h8⟩ := h pre e post hs
    refine ⟨h1, h2, h3, h4, h5, h6, ?_, h8⟩
    rintro ⟨q, i, s, c, rfl, hd⟩
    have hq := (h q (.sendResponse i s c) (e :: post) (by simp [hs])).2.2.2.2.2.2.1 i s c rfl hd
    simpa using hq
  · intro h pre e post hs
    obtain ⟨h1, h2, h3, h4, h5, h6, -, h8⟩ := h pre e post hs
    refine ⟨h1, h2, h3, h4, h5, h6, ?_, h8⟩
    intro i s c he hd
    cases post with
    | nil => exact Or.inr rfl
    | cons x rest =>
      have := (h (pre ++ [e]) x rest (by simp [hs])).2.2.2.2.2.2.1 ⟨pre, i, s, c, by rw [he], hd⟩
      exact Or.inl (by simp [this])

theorem serverTraceOk_nil (ch : Choices) (persistent : Bool) (safe : Bytes → Bool) :
    ServerTraceOk ch persistent safe [] := by
  intro pre e post h
  cases pre <;> cases h

/-- A run grows by one event: the rule holds after it exactly when it held
before and the new event meets the rule after the events so far. -/
theorem serverTraceOk_snoc (ch : Choices) (persistent : Bool) (safe : Bytes → Bool)
    (es : List ServerEvent) (e : ServerEvent) :
    ServerTraceOk ch persistent safe (es ++ [e]) ↔
      ServerTraceOk ch persistent safe es ∧ ServerStepOk ch persistent safe es e := by
  rw [serverTraceOk_iff_steps, serverTraceOk_iff_steps]
  constructor
  · intro h
    refine ⟨fun pre x post hs => h pre x (post ++ [e]) (by simp [hs]), h es e [] rfl⟩
  · rintro ⟨h, he⟩ pre x post hs
    rcases Properties.snoc_split hs with ⟨post0, hes, -⟩ | ⟨rfl, rfl, -⟩
    · exact h pre x post0 hes
    · exact he

end Http1Spec
