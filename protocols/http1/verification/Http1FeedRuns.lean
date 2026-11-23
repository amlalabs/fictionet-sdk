import Feed

/-! # Every run of a reader over a stream cut anywhere, by one call at a time

`Feed.Feeds` is every run of a reader fed the segments of a stream as its
user feeds them. Two facts make a theorem about one call a theorem about
every run:

* `Feed.Feeds.ends`: when every call from a state the reader can be in
  returns, and a call that does not stop takes all it was given unless it
  reports something, and then takes at least one octet, a run exists for
  every cut of the stream into segments.
* `Feed.Feeds.holds`: what holds of every call holds of every run. A
  property `Inv` of the reader's state, of whether a call is owed, of the
  octets taken so far and of what the answers gave so far, kept by every call
  that does not stop, holds at the end of a run that does not stop, after
  the whole stream; a run that stops ends with a call that does what `Q`
  says, given the octets taken before it and the octets it was given.

Nothing here is about a protocol. -/

open Aeneas Aeneas.Std Result

namespace Feed

set_option autoImplicit false

variable {S O : Type}

/-- The octets the answers took, in order. -/
def taken (took : O → Nat) (outs : List (List U8 × O × S)) : List U8 :=
  (outs.map fun a => a.1.take (took a.2.1)).flatten

/-- What the answers give, in order, `cont x o` for an answer `o` to a call
on the octets `x`. -/
def gathered (cont : List U8 → O → List U8) (outs : List (List U8 × O × S)) : List U8 :=
  (outs.map fun a => cont a.1 a.2.1).flatten

@[simp] theorem taken_nil (took : O → Nat) : taken took ([] : List (List U8 × O × S)) = [] := rfl

@[simp] theorem taken_cons (took : O → Nat) (a : List U8 × O × S) (outs : List (List U8 × O × S)) :
    taken took (a :: outs) = a.1.take (took a.2.1) ++ taken took outs := rfl

@[simp] theorem gathered_nil (cont : List U8 → O → List U8) :
    gathered cont ([] : List (List U8 × O × S)) = [] := rfl

@[simp] theorem gathered_cons (cont : List U8 → O → List U8) (a : List U8 × O × S)
    (outs : List (List U8 × O × S)) :
    gathered cont (a :: outs) = cont a.1 a.2.1 ++ gathered cont outs := rfl

@[simp] theorem taken_append (took : O → Nat) (a b : List (List U8 × O × S)) :
    taken took (a ++ b) = taken took a ++ taken took b := by
  simp [taken]

@[simp] theorem gathered_append (cont : List U8 → O → List U8) (a b : List (List U8 × O × S)) :
    gathered cont (a ++ b) = gathered cont a ++ gathered cont b := by
  simp [gathered]

variable {call : S → Slice U8 → Result (O × S)} {took : O → Nat} {again stopped : O → Bool}

/-- What holds of every call holds of every run: a run that does not stop
has taken the whole stream and ends where `Inv` holds with no call owed; a
run that stops ends with a call that does what `Q` says. Every call is on at
most `M` octets when what is held and every segment are. -/
theorem Feeds.holds (Inv : S → Bool → List U8 → List U8 → Prop)
    (Q : List U8 → List U8 → List U8 → O → S → Prop) (cont : List U8 → O → List U8) (M : Nat)
    (hs : ∀ s owed P C (x : Slice U8) o s1, Inv s owed P C → x.val.length ≤ M →
      call s x = ok (o, s1) →
      (stopped o = true → Q P C x.val o s1) ∧
      (stopped o = false → took o ≤ x.length ∧
        Inv s1 (again o) (P ++ x.val.take (took o)) (C ++ cont x.val o)))
    {s s' : S} {owed : Bool} {held : List U8} {segs : List (List U8)}
    {outs : List (List U8 × O × S)} (h : Feeds call took again stopped s owed held segs outs s')
    (hh : held.length ≤ M) (hsg : ∀ seg ∈ segs, seg.length ≤ M)
    {P C : List U8} (hI : Inv s owed P C) :
    (∃ pre x o y, outs = pre ++ [(x, o, s')] ∧ stopped o = true ∧
        Q (P ++ taken took pre) (C ++ gathered cont pre) x o s' ∧
        taken took pre ++ x ++ y = held ++ segs.flatten) ∨
    ((∀ a ∈ outs, stopped a.2.1 = false) ∧
      Inv s' false (P ++ taken took outs) (C ++ gathered cont outs) ∧
      taken took outs = held ++ segs.flatten) := by
  induction h generalizing P C with
  | idle s => exact Or.inr ⟨by simp, by simpa using hI, by simp⟩
  | @arrive s s' seg segs outs _ ih =>
    rcases ih (hsg seg (by simp)) (fun g hg => hsg g (by simp [hg])) hI with
      ⟨pre, x, o, y, h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨pre, x, o, y, h1, h2, h3, by simpa using h4⟩
    · exact Or.inr ⟨h1, h2, by simpa using h3⟩
  | @stop s s₁ owed held segs x o hn hx hc hst =>
    refine Or.inl ⟨[], held, o, segs.flatten, by simp, hst, ?_, by simp⟩
    have := (hs s owed P C x o s₁ hI (by rw [hx]; exact hh) hc).1 hst
    rw [hx] at this
    simpa using this
  | @step s s₁ s' owed held segs x o outs hn hx hc hst _ ih =>
    obtain ⟨hle, hI1⟩ := (hs s owed P C x o s₁ hI (by rw [hx]; exact hh) hc).2 hst
    rw [hx] at hI1
    have hsplit : held.take (took o) ++ held.drop (took o) = held := List.take_append_drop _ _
    rcases ih (by simp; omega) hsg hI1 with ⟨pre, x', o', y, h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
    · refine Or.inl ⟨(held, o, s₁) :: pre, x', o', y, by simp [h1], h2, ?_, ?_⟩
      · simpa [List.append_assoc] using h3
      · simp only [taken_cons, List.append_assoc]
        rw [List.append_assoc] at h4
        rw [h4, ← List.append_assoc, hsplit]
    · refine Or.inr ⟨?_, by simpa [List.append_assoc] using h2, ?_⟩
      · intro a ha
        simp only [List.mem_cons] at ha
        rcases ha with rfl | ha
        · exact hst
        · exact h1 a ha
      · simp only [taken_cons]
        rw [h3, ← List.append_assoc, hsplit]

/-- A run exists for every cut of the stream into segments of at most `M`
octets, `M` within a slice, when every call on at most `M` octets returns, a
call that does not stop takes everything it was given unless it asks to be
called again, and then takes at least one octet. -/
theorem Feeds.ends (Inv : S → Bool → List U8 → List U8 → Prop) (cont : List U8 → O → List U8)
    (M : Nat) (hM : M ≤ Usize.max)
    (hs : ∀ s owed P C (x : Slice U8), Inv s owed P C → x.val.length ≤ M →
      (x.val ≠ [] ∨ owed = true) →
      ∃ o s1, call s x = ok (o, s1) ∧
        (stopped o = false → took o ≤ x.length ∧
          Inv s1 (again o) (P ++ x.val.take (took o)) (C ++ cont x.val o) ∧
          (again o = true → 0 < took o) ∧ (again o = false → took o = x.length))) :
    ∀ (n : Nat) (s : S) (owed : Bool) (held : List U8) (segs : List (List U8)) (P C : List U8),
      2 * (held.length + (segs.map List.length).sum) + segs.length + (if owed then 1 else 0) ≤ n →
      held.length ≤ M → (∀ seg ∈ segs, seg.length ≤ M) → Inv s owed P C →
      ∃ outs s', Feeds call took again stopped s owed held segs outs s'
  | 0, s, owed, held, segs, P, C, hn, hh, hsg, hI => by
    have h1 : held = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h2 : segs = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h3 : owed = false := by cases owed <;> simp_all
    subst h1 h2 h3
    exact ⟨[], s, Feeds.idle s⟩
  | n + 1, s, owed, held, segs, P, C, hn, hh, hsg, hI => by
    by_cases hgo : held ≠ [] ∨ owed = true
    · have hhm : held.length ≤ Usize.max := by omega
      have hv : (Slice.from held hhm).val = held := Slice.from_val held hhm
      obtain ⟨o, s1, hc, hpost⟩ := hs s owed P C (Slice.from held hhm) hI (by rw [hv]; exact hh)
        (by rw [hv]; exact hgo)
      rw [hv] at hpost
      cases hso : stopped o with
      | true => exact ⟨_, _, Feeds.stop hgo hv hc hso⟩
      | false =>
        obtain ⟨hle, hI1, hpos, hall⟩ := hpost hso
        have hle' : took o ≤ held.length := by simpa [Slice.length, hv] using hle
        have hlen : (held.drop (took o)).length = held.length - took o := List.length_drop ..
        have hmeas : 2 * ((held.drop (took o)).length + (segs.map List.length).sum) +
            segs.length + (if again o then 1 else 0) ≤ n := by
          rw [hlen]
          cases ha : again o with
          | true =>
            have := hpos ha
            simp only [↓reduceIte]
            split at hn <;> omega
          | false =>
            have := hall ha
            have hz : held.length - took o = 0 := by
              have : took o = held.length := by simpa [Slice.length, hv] using this
              omega
            simp only [hz, Bool.false_eq_true, ↓reduceIte]
            rcases hgo with hne | hown
            · have : 0 < held.length := List.length_pos_iff.mpr hne
              split at hn <;> omega
            · rw [hown] at hn
              simp only [↓reduceIte] at hn
              omega
        obtain ⟨outs, s', hf⟩ := Feeds.ends Inv cont M hM hs n s1 (again o) (held.drop (took o))
          segs _ _ hmeas (by rw [hlen]; omega) hsg hI1
        exact ⟨_, _, Feeds.step hgo hv hc hso hf⟩
    · have h1 : held = [] := by
        by_contra hne
        exact hgo (Or.inl hne)
      have h3 : owed = false := by
        cases owed with
        | false => rfl
        | true => exact absurd (Or.inr rfl) hgo
      subst h1 h3
      cases segs with
      | nil => exact ⟨[], s, Feeds.idle s⟩
      | cons seg segs =>
        have hmeas : 2 * (seg.length + (segs.map List.length).sum) + segs.length +
            (if false = true then 1 else 0) ≤ n := by
          simp only [List.length_nil, List.map_cons, List.sum_cons, List.length_cons,
            Bool.false_eq_true, ↓reduceIte] at hn ⊢
          omega
        obtain ⟨outs, s', hf⟩ := Feeds.ends Inv cont M hM hs n s false seg segs P C hmeas
          (hsg seg (by simp)) (fun g hg => hsg g (by simp [hg])) hI
        exact ⟨outs, s', Feeds.arrive hf⟩

end Feed
