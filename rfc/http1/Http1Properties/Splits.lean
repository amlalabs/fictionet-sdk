import Http1Connection

/-! # Rules over every split of a trace

`ClientTraceOk`, `ServerTraceOk` and `TlsTraceOk` judge each event `e` of a
trace with the events `pre` before it and `post` after it. `allSplits` states
the same thing by walking the list, so a rule over a concrete trace unfolds into
one statement per event.
-/

namespace Http1Spec.Properties

/-- `P pre e post` for every event `e` of `es`, where `pre` is `acc` followed by
the events before `e`. -/
def allSplits {α : Type} (P : List α → α → List α → Prop) : List α → List α → Prop
  | _, [] => True
  | acc, e :: post => P acc e post ∧ allSplits P (acc ++ [e]) post

theorem allSplits_iff {α : Type} (P : List α → α → List α → Prop) :
    ∀ (es acc : List α),
      allSplits P acc es ↔ ∀ pre e post, es = pre ++ e :: post → P (acc ++ pre) e post
  | [], acc => by
    simp only [allSplits, true_iff]
    intro pre e post h
    cases pre <;> cases h
  | x :: xs, acc => by
    simp only [allSplits]
    rw [allSplits_iff P xs (acc ++ [x])]
    constructor
    · rintro ⟨h0, hs⟩ pre e post h
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simpa using h0
      | cons y ys =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, h⟩ := h
        simpa using hs ys e post h
    · intro h
      refine ⟨by simpa using h [] x xs rfl, fun pre e post hp => ?_⟩
      have := h (x :: pre) e post (by simp [hp])
      simpa using this

/-- The form the trace rules take. -/
theorem splits_iff {α : Type} (P : List α → α → List α → Prop) (es : List α) :
    (∀ pre e post, es = pre ++ e :: post → P pre e post) ↔ allSplits P [] es := by
  rw [allSplits_iff P es []]
  simp

/-- A rule over every split holds on a prefix of a trace when it holds on
the trace, for rules whose verdict on an event does not look past the next
event: here, rules that never look at `post`. -/
theorem splits_prefix {α : Type} {P : List α → α → Prop} {es more : List α}
    (h : ∀ pre e post, es ++ more = pre ++ e :: post → P pre e) :
    ∀ pre e post, es = pre ++ e :: post → P pre e := by
  intro pre e post hs
  exact h pre e (post ++ more) (by simp [hs])

end Http1Spec.Properties
