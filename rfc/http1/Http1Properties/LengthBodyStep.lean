import Http1Properties.NeverStuck

/-! # Reading a length-delimited body never gets stuck

From every run `LengthBodyTraceOk` allows, either the recipient has closed or
it can take an allowed step: recording the message incomplete when the body
was cut short, then closing (RFC 9112 6.3 item 6), and otherwise closing
(RFC 9112 9.5).
-/

namespace Http1Spec.Properties

/-- A cut that binds the recipient: the sender closed or the recipient timed
out before the declared octets, with the message not taken as complete. -/
def Binding (n : Nat) (q : List LengthBodyEvent) (x : LengthBodyEvent) : Prop :=
  (x = .senderClosed ∨ x = .timedOut) ∧ LengthBodyEvent.complete ∉ q ∧
    LengthBodyEvent.received q < n

/-- After a binding cut, the run holds at most "incomplete, close". -/
theorem after_binding {n : Nat} {es q r : List LengthBodyEvent} {x : LengthBodyEvent}
    (h : LengthBodyTraceOk n es) (hs : es = q ++ x :: r) (hb : Binding n q x) :
    r = [] ∨ r = [.incomplete] ∨ r = [.incomplete, .close] := by
  obtain ⟨hx, hq, hlt⟩ := hb
  match r, hs with
  | [], _ => exact Or.inl rfl
  | [a], hs =>
    have ha := (h.2 (q ++ [x]) a [] (by simp [hs])).2 q x [] rfl hx hq hlt
    rw [ha.1 rfl]
    exact Or.inr (Or.inl rfl)
  | [a, b], hs =>
    have ha := (h.2 (q ++ [x]) a [b] (by simp [hs])).2 q x [] rfl hx hq hlt
    have hb := (h.2 (q ++ [x, a]) b [] (by simp [hs])).2 q x [a] rfl hx hq hlt
    have h1 : a = .incomplete := ha.1 rfl
    subst h1
    rw [(hb.2 (by simp)).2]
    exact Or.inr (Or.inr rfl)
  | a :: b :: c :: rest, hs =>
    have ha := (h.2 (q ++ [x]) a (b :: c :: rest) (by simp [hs])).2 q x [] rfl hx hq hlt
    have h1 : a = .incomplete := ha.1 rfl
    subst h1
    have hc := (h.2 (q ++ [x, .incomplete, b]) c rest (by simp [hs])).2 q x [.incomplete, b] rfl
      hx hq hlt
    have := (hc.2 (by simp)).1
    simp at this

/-- From every allowed run, the recipient has closed, or some step is
allowed: "incomplete" right after a binding cut, "close" otherwise. -/
theorem lengthBody_never_stuck {n : Nat} {es : List LengthBodyEvent}
    (h : LengthBodyTraceOk n es) :
    LengthBodyEvent.close ∈ es ∨ ∃ e, LengthBodyTraceOk n (es ++ [e]) := by
  classical
  by_cases hc : LengthBodyEvent.close ∈ es
  · exact Or.inl hc
  right
  have hne : es ≠ [] := fun he => by rw [he] at h; cases h.1
  -- a rule about the new last event, given the rule for every binding cut
  have extend : ∀ e, e ≠ .complete →
      (∀ q x r, es = q ++ x :: r → Binding n q x →
        (r = [] → e = .incomplete) ∧ (r ≠ [] → r = [.incomplete] ∧ e = .close)) →
      LengthBodyTraceOk n (es ++ [e]) := by
    intro e hnc hcut
    refine ⟨?_, ?_⟩
    · cases es with
      | nil => exact absurd rfl hne
      | cons a as => exact h.1
    intro pre e' post hs
    rcases snoc_split hs with ⟨post0, hs0, _⟩ | ⟨rfl, rfl, rfl⟩
    · exact h.2 pre e' post0 hs0
    · exact ⟨fun he => absurd he hnc, fun q x r hs hx hq hlt => hcut q x r hs ⟨hx, hq, hlt⟩⟩
  have lastOf : ∀ {q : List LengthBodyEvent} {x : LengthBodyEvent} {r : List LengthBodyEvent},
      es = q ++ x :: r → es.getLast? = (x :: r).getLast? := by
    intro q x r hs
    subst hs
    rw [List.getLast?_append, List.getLast?_eq_some_getLast (List.cons_ne_nil x r)]
    rfl
  by_cases hP : ∃ q x, es = q ++ [x] ∧ Binding n q x
  · obtain ⟨q0, x0, hs0, hb0⟩ := hP
    refine ⟨.incomplete, extend _ (by decide) fun q x r hs hb => ?_⟩
    rcases after_binding h hs hb with rfl | rfl | rfl
    · exact ⟨fun _ => rfl, fun h => absurd rfl h⟩
    · have := (lastOf hs0).symm.trans (lastOf hs)
      simp only [List.getLast?_singleton, List.getLast?_cons_cons, Option.some.injEq] at this
      rcases hb0.1 with rfl | rfl <;> cases this
    · exact absurd (by rw [hs]; simp) hc
  · refine ⟨.close, extend _ (by decide) fun q x r hs hb => ?_⟩
    rcases after_binding h hs hb with rfl | rfl | rfl
    · exact absurd ⟨q, x, hs, hb⟩ hP
    · exact ⟨fun h => (by cases h), fun _ => ⟨rfl, rfl⟩⟩
    · exact absurd (by rw [hs]; simp) hc

end Http1Spec.Properties
