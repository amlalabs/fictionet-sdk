import Http1Properties.Witness

/-! # The connection rules never leave an endpoint stuck

From every run the rules allow, either the endpoint has closed or it can take
a step the rules allow, and a step that leaves it owing nothing: closing,
which RFC 9112 9.5 allows at any time ("A client, server, or proxy MAY close
the transport connection at any time"). A server owed an immediate answer to a
100-continue request can also give it without closing.
-/

namespace Http1Spec.Properties

theorem snoc_split {α : Type} {es pre post : List α} {e x : α}
    (h : es ++ [x] = pre ++ e :: post) :
    (∃ post0, es = pre ++ e :: post0 ∧ post = post0 ++ [x]) ∨ (pre = es ∧ e = x ∧ post = []) := by
  induction es generalizing pre with
  | nil =>
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      exact Or.inr ⟨rfl, h.1.symm, h.2.symm⟩
    | cons y ys =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      have := h.2
      cases ys <;> simp at this
  | cons a as ih =>
    cases pre with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inl ⟨as, by simp, rfl⟩
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      rcases ih h with ⟨post0, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact Or.inl ⟨post0, by simp, rfl⟩
      · exact Or.inr ⟨rfl, rfl, rfl⟩

theorem head_close_snoc {α : Type} {post : List α} {x : α}
    (h : post.head? = some x ∨ post = []) : (post ++ [x]).head? = some x ∨ post ++ [x] = [] := by
  rcases h with h | rfl
  · left
    cases post with
    | nil => cases h
    | cons a as => simpa using h
  · simp

/-- A server that has not closed may close, and then owes nothing. -/
theorem server_close_step {ch : Choices} {persistent : Bool} {safe : Bytes → Bool}
    {es : List ServerEvent} (h : ServerTraceOk ch persistent safe es)
    (hc : ServerEvent.close ∉ es) : ServerStopOk ch persistent safe (es ++ [.close]) := by
  refine ⟨fun pre e post hs => ?_, fun ho => ho.1 (by simp)⟩
  rcases snoc_split hs with ⟨post0, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h pre e post0 rfl
    exact ⟨h1, h2, h3, h4, h5, h6, fun i s c he hcl => head_close_snoc (h7 i s c he hcl), h8⟩
  · exact ⟨fun h => absurd h hc, fun _ => rfl, fun _ _ _ he => (by cases he),
      fun _ _ _ _ he => (by cases he),
      fun _ he => (by cases he), fun _ he => (by cases he), fun _ _ _ he => (by cases he),
      fun _ _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩

/-- A client that has not closed may close, and then owes nothing. -/
theorem client_close_step {ch : Choices} {retry persistent : Bool} {es : List ClientEvent}
    (h : ClientTraceOk ch retry persistent es) (hc : ClientEvent.close ∉ es) :
    ClientStopOk ch retry persistent (es ++ [.close]) := by
  refine ⟨fun pre e post hs => ?_, fun ho => ho.1 (by simp)⟩
  rcases snoc_split hs with ⟨post0, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h pre e post0 rfl
    exact ⟨h1, h2, h3, h4, fun m s v fs t he => ⟨(h5 m s v fs t he).1,
      fun hr => head_close_snoc ((h5 m s v fs t he).2 hr)⟩,
      fun m m' s v fs t hm he hi hn => head_close_snoc (h6 m m' s v fs t hm he hi hn)⟩
  · exact ⟨hc, fun _ => rfl, fun _ _ he => (by cases he), fun he => (by cases he),
      fun _ _ _ _ _ he => (by cases he), fun _ _ _ _ _ _ _ he => (by cases he)⟩

/-! ## Answering a 100-continue request without closing -/

/-- A request number is received once: every `recvRequest` carries the number
of the requests before it (`ServerTraceOk`). -/
theorem recvRequest_event_unique {ch : Choices} {persistent : Bool} {safe : Bytes → Bool}
    {es : List ServerEvent} (h : ServerTraceOk ch persistent safe es) {i : Nat}
    {m m' : Bytes} {v v' : Version} {fs fs' : List Field}
    (h1 : ServerEvent.recvRequest i m v fs ∈ es) (h2 : ServerEvent.recvRequest i m' v' fs' ∈ es) :
    m = m' ∧ v = v' ∧ fs = fs' := by
  -- positions of the two events
  obtain ⟨p1, s1, rfl⟩ := List.append_of_mem h1
  have hn1 := ((h p1 _ s1 rfl).2.2.2.1 i m v fs rfl).1
  rcases List.mem_append.mp h2 with h2 | h2
  · obtain ⟨q, r, rfl⟩ := List.append_of_mem h2
    have hn2 := ((h q _ (r ++ ServerEvent.recvRequest i m v fs :: s1) (by simp)).2.2.2.1
      i m' v' fs' rfl).1
    simp only [List.filter_append, List.length_append, List.filter_cons, ite_true,
      List.length_cons] at hn1
    omega
  · rcases List.mem_cons.mp h2 with h2 | h2
    · cases h2
      exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨q, r, rfl⟩ := List.append_of_mem h2
      have hn2 := ((h (p1 ++ ServerEvent.recvRequest i m v fs :: q) _ r (by simp)).2.2.2.1
        i m' v' fs' rfl).1
      simp only [List.filter_append, List.length_append, List.filter_cons, ite_true,
        List.length_cons] at hn2
      omega

/-- Two requests owed an immediate answer at once are the same request: each
is the first one without a final response. -/
theorem continueDue_unique {ch : Choices} {es : List ServerEvent} {i j : Nat}
    (hi : ServerEvent.continueDue ch es i) (hj : ServerEvent.continueDue ch es j) : i = j := by
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact absurd (hj.2.2.2.2 i h) hi.2.2.2.1
  · exact h
  · exact absurd (hi.2.2.2.2 j h) hj.2.2.2.1

/-- The response after which `ServerTraceOk` makes closing the next event. -/
def ServerEvent.closeNext (ch : Choices) (pre : List ServerEvent) : ServerEvent → Prop
  | .sendResponse i s c => c = true ∨ (isInformational s = false ∧
      (ServerEvent.reqCloses pre i ∨ ServerEvent.reqMustClose ch pre i))
  | _ => False

/-- A server owed an immediate answer to a 100-continue request may send the
100 (Continue), unless the rules make closing its next event: after a response
that ends the connection, or after a protocol switch (RFC 9110 7.8, 9.3.6). -/
theorem server_continue_step {ch : Choices} {persistent : Bool} {safe : Bytes → Bool}
    {es : List ServerEvent} {i : Nat} (h : ServerTraceOk ch persistent safe es)
    (hd : ServerEvent.continueDue ch es i) (hc : ServerEvent.close ∉ es)
    (hsw : ¬ ∃ j s c, ServerEvent.sendResponse j s c ∈ es ∧ ServerEvent.switchesAt es j s)
    (hlast : ¬ ∃ pre e, es = pre ++ [e] ∧ ServerEvent.closeNext ch pre e) :
    ServerTraceOk ch persistent safe (es ++ [.sendResponse i 100 false]) := by
  intro pre e post hs
  rcases snoc_split hs with ⟨post0, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h pre e post0 rfl
    refine ⟨h1, h2, h3, h4, h5, h6, fun i' s c he hcl => ?_, h8⟩
    rcases h7 i' s c he hcl with h7 | rfl
    · left
      cases post0 with
      | nil => cases h7
      | cons a as => simpa using h7
    · exact absurd ⟨pre, e, by simp, by subst he; exact hcl⟩ hlast
  · obtain ⟨⟨m, v, fs, k, hm, h11, _⟩, hnc, hn100, hna, hall⟩ := hd
    refine ⟨fun h => absurd h hc, fun hs' => absurd hs' hsw, fun i' s c he => ?_,
      fun _ _ _ _ he => (by cases he),
      fun _ he => (by cases he), fun _ he => (by cases he), fun i' s c he hcl => ?_,
      fun i' hd' => ?_⟩
    · cases he
      refine ⟨⟨m, v, fs, hm⟩, hna, fun j hj => hall j hj, fun _ m' v' fs' hm' => ?_,
        fun _ => hna, fun _ hf => (by cases hf), fun h101 => (by cases h101), ?_⟩
      · obtain ⟨_, rfl, _⟩ := recvRequest_event_unique h hm hm'
        intro hv
        subst hv
        cases h11
      · rintro ⟨j, s, c, _, hj, hsj⟩
        exact hsw ⟨j, s, c, hj, hsj⟩
    · cases he
      rcases hcl with h | ⟨h, _⟩ <;> cases h
    · have := continueDue_unique hd' ⟨⟨m, v, fs, k, hm, h11, by assumption⟩, hnc, hn100, hna, hall⟩
      subst this
      exact Or.inl ⟨100, false, rfl, Or.inl rfl⟩

end Http1Spec.Properties
