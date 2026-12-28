/-! # Moving a run of octets in their ring

The octets of `was` from some place to `tail` go `gap` further on, from the
last one to the first (`MovedFrom`), or `gap` back, from the first one to the
last (`MovedBack`). Each says what the ring holds on the way. -/

set_option autoImplicit false

namespace UdpRing

/-- What moving the octets from `head` to `tail` up by `gap`, from the last
one to the first, leaves in `now` of `was` when those from `at'` on have
moved. -/
structure MovedFrom {α : Type} (gap tail at' : Nat) (was now : List α) : Prop where
  /-- As many octets. -/
  length : now.length = was.length
  /-- The ones before `at'` are where they were. -/
  before : ∀ i, i < at' → now[i]? = was[i]?
  /-- The ones from `at'` to the tail are `gap` further on. -/
  after : ∀ i, at' ≤ i → i < tail → now[i + gap]? = was[i]?
  /-- The ones past where the last goes are where they were. -/
  past : ∀ i, tail + gap ≤ i → now[i]? = was[i]?

/-- One step of the move: the `n` octets that end at `at'`, no more than
`gap` of them or none, are written `gap` further on. -/
theorem MovedFrom.step {α : Type} {gap tail at' n : Nat} {was now : List α}
    (h : MovedFrom gap tail at' was now) (hn : n ≤ at') (inside : at' ≤ tail) (room : at' + gap ≤ was.length) :
    MovedFrom gap tail (at' - n) was
      (now.take (at' - n + gap) ++ (now.drop (at' - n)).take n ++ now.drop (at' + gap)) := by
  have len := h.length
  have l1 : (now.take (at' - n + gap)).length = at' - n + gap := by simp; omega
  have l2 : ((now.drop (at' - n)).take n).length = n := by simp; omega
  refine ⟨by simp only [List.length_append, l1, l2, List.length_drop]; omega, fun i hi => ?_, fun i hi ht => ?_, fun i hi => ?_⟩
  · rw [List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_take_of_lt (by omega)]
    exact h.before i (by omega)
  · by_cases old : at' ≤ i
    · rw [List.getElem?_append_right (by simp only [List.length_append, l1, l2]; omega), List.getElem?_drop]
      simp only [List.length_append, l1, l2]
      rw [← h.after i old ht]
      congr 1
      omega
    · rw [List.append_assoc, List.getElem?_append_right (by omega), l1,
        List.getElem?_append_left (by omega), List.getElem?_take_of_lt (by omega), List.getElem?_drop,
        ← h.before i (by omega)]
      congr 1
      omega
  · rw [List.getElem?_append_right (by simp only [List.length_append, l1, l2]; omega), List.getElem?_drop]
    simp only [List.length_append, l1, l2]
    rw [← h.past i hi]
    congr 1
    omega

/-- A run of the ring that lies between where the move ended and the tail
holds, `gap` further on, what it held. -/
theorem MovedFrom.run {α : Type} {gap tail at' o n : Nat} {was now : List α}
    (h : MovedFrom gap tail at' was now) (lo : at' ≤ o) (hi : o + n ≤ tail) :
    (now.drop (o + gap)).take n = (was.drop o).take n := by
  apply List.ext_getElem?
  intro i
  by_cases inside : i < n
  · rw [List.getElem?_take_of_lt inside, List.getElem?_take_of_lt inside, List.getElem?_drop, List.getElem?_drop,
      ← h.after (o + i) (by omega) (by omega)]
    congr 1
    omega
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

/-- A run of the ring that lies outside the octets that moved, and outside
where they went, holds what it held. -/
theorem MovedFrom.outside {α : Type} {gap tail at' o n : Nat} {was now : List α}
    (h : MovedFrom gap tail at' was now) (away : tail + gap ≤ o ∨ o + n ≤ at') :
    (now.drop o).take n = (was.drop o).take n := by
  apply List.ext_getElem?
  intro i
  by_cases inside : i < n
  · rw [List.getElem?_take_of_lt inside, List.getElem?_take_of_lt inside, List.getElem?_drop, List.getElem?_drop]
    rcases away with away | away
    · exact h.past _ (by omega)
    · exact h.before _ (by omega)
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

/-- What lies before where the move ended is as it was. -/
theorem MovedFrom.front {α : Type} {gap tail at' n : Nat} {was now : List α}
    (h : MovedFrom gap tail at' was now) (hi : n ≤ at') : now.take n = was.take n := by
  apply List.ext_getElem?
  intro i
  by_cases inside : i < n
  · rw [List.getElem?_take_of_lt inside, List.getElem?_take_of_lt inside, h.before i (by omega)]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

/-- What moving the octets from `head` on back by `gap`, from the first one to
the last, leaves in `now` of `was` when those before `at'` have moved. -/
structure MovedBack {α : Type} (gap head at' : Nat) (was now : List α) : Prop where
  /-- As many octets. -/
  length : now.length = was.length
  /-- The ones before where the first goes, and from `at'` on, are where they
  were. -/
  outside : ∀ i, i + gap < head ∨ at' ≤ i → now[i]? = was[i]?
  /-- The ones from `head` to `at'` are `gap` further back. -/
  back : ∀ i, head ≤ i → i < at' → now[i - gap]? = was[i]?

/-- One step of the move: the `n` octets from `at'` on, no more than `gap` of
them, are written `gap` further back. -/
theorem MovedBack.step {α : Type} {gap head at' n : Nat} {was now : List α}
    (h : MovedBack gap head at' was now) (low : gap ≤ head) (past : head ≤ at')
    (room : at' + n ≤ was.length) :
    MovedBack gap head (at' + n) was
      (now.take (at' - gap) ++ (now.drop at').take n ++ now.drop (at' - gap + n)) := by
  have len := h.length
  have l1 : (now.take (at' - gap)).length = at' - gap := by simp; omega
  have l2 : ((now.drop at').take n).length = n := by simp; omega
  refine ⟨by simp only [List.length_append, l1, l2, List.length_drop]; omega, fun i hi => ?_, fun i lo hi => ?_⟩
  · by_cases front : i < at' - gap
    · rw [List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_take_of_lt front]
      exact h.outside i (by omega)
    · rw [List.getElem?_append_right (by simp only [List.length_append, l1, l2]; omega), List.getElem?_drop]
      simp only [List.length_append, l1, l2]
      rw [← h.outside i (by omega)]
      congr 1
      omega
  · by_cases old : i < at'
    · rw [List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_take_of_lt (by omega)]
      exact h.back i lo old
    · rw [List.append_assoc, List.getElem?_append_right (by omega), l1,
        List.getElem?_append_left (by omega), List.getElem?_take_of_lt (by omega), List.getElem?_drop,
        ← h.outside i (by omega)]
      congr 1
      omega

/-- A run of the ring among the octets that moved holds, `gap` further back,
what it held. -/
theorem MovedBack.run {α : Type} {gap head at' o n : Nat} {was now : List α}
    (h : MovedBack gap head at' was now) (low : gap ≤ head) (lo : head ≤ o) (hi : o + n ≤ at') :
    (now.drop (o - gap)).take n = (was.drop o).take n := by
  apply List.ext_getElem?
  intro i
  by_cases inside : i < n
  · rw [List.getElem?_take_of_lt inside, List.getElem?_take_of_lt inside, List.getElem?_drop, List.getElem?_drop,
      ← h.back (o + i) (by omega) (by omega)]
    congr 1
    omega
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

/-- A run of the ring that lies outside the octets that moved, and outside
where they went, holds what it held. -/
theorem MovedBack.away {α : Type} {gap head at' o n : Nat} {was now : List α}
    (h : MovedBack gap head at' was now) (away : o + n + gap ≤ head ∨ at' ≤ o) :
    (now.drop o).take n = (was.drop o).take n := by
  apply List.ext_getElem?
  intro i
  by_cases inside : i < n
  · rw [List.getElem?_take_of_lt inside, List.getElem?_take_of_lt inside, List.getElem?_drop, List.getElem?_drop]
    exact h.outside _ (by omega)
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

end UdpRing
