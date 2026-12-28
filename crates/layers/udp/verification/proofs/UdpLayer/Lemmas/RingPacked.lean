import UdpLayer.Lemmas.QueueOctets
import UdpLayer.Top.RunsPacked

/-! # A send queue leaves no octets free behind a wrap

`Queue::reserve` moves the runs of a send queue to the end of its ring of octets before it puts a run at the front. So each
run starts where the one before it ends, or that one ends at the end of the ring (`Packed`), and the free octets are one
run.

* `packed_place`: the run `place` chooses keeps it.
* `packed_room`: where there is no place, the free octets are fewer than twice the ones asked for. -/

namespace UdpRing

theorem packed_of_contig {cap : Nat} : ∀ {rs : List (Nat × Nat)}, Contig rs → Packed cap rs
  | [], _ | [_], _ => trivial
  | _ :: _ :: _, contig => ⟨.inl contig.1, packed_of_contig contig.2⟩

theorem lastEnd_append (x : Nat × Nat) (w : List (Nat × Nat)) : ∀ u, lastEnd (u ++ x :: w) = lastEnd (x :: w)
  | [] => rfl
  | [_] => rfl
  | _ :: b :: u => lastEnd_append x w (b :: u)

/-- A row of runs is packed when its two parts are and they meet, or the first ends at the end of the ring. -/
theorem packed_append {cap : Nat} : ∀ (xs ys : List (Nat × Nat)),
    Packed cap (xs ++ ys) ↔ Packed cap xs ∧ Packed cap ys ∧ (xs ≠ [] → ∀ y ∈ ys.head?, y.1 = lastEnd xs ∨ lastEnd xs = cap)
  | [], ys => by simp [Packed]
  | [a], [] => by simp [Packed]
  | [a], y :: ys => by simp [Packed, lastEnd, and_comm]
  | a :: b :: rest, ys => by
    have ih := packed_append (cap := cap) (b :: rest) ys
    simp only [List.cons_append, Packed, lastEnd] at ih ⊢
    rw [ih]
    simp [and_assoc]

/-- The tail is where the last run ends. -/
theorem layout_lastEnd {cap t : Nat} {rs : List (Nat × Nat)} (layout : Layout cap t rs) : lastEnd rs = t := by
  cases rs with
  | nil => exact layout.symm
  | cons r rest =>
    obtain ⟨u, w, segments⟩ := layout
    rw [segments.split]
    rcases segments.tail with one | ⟨x, w', two⟩
    · rw [one.empty, List.append_nil, one.tail]
    · rw [two.tail, two.cons, lastEnd_append]

/-- Runs that end at the end of the ring have not wrapped. -/
theorem packed_of_end {cap : Nat} {rs : List (Nat × Nat)} (layout : Layout cap cap rs) : Packed cap rs := by
  cases rs with
  | nil => trivial
  | cons r rest =>
    have inside := layout_bounds layout r List.mem_cons_self
    obtain ⟨u, w, segments⟩ := layout
    rcases segments.tail with one | ⟨x, w', two⟩
    · rw [segments.split, one.empty, List.append_nil]
      exact packed_of_contig segments.contig
    · have := two.before_first
      omega

/-- The run `place` chooses keeps the runs packed, where the ones before a run at the front end at the end of the ring. -/
theorem packed_place {cap t len at' : Nat} {rs : List (Nat × Nat)} (layout : Layout cap t rs) (packed : Packed cap rs)
    (placed : Placed cap t len ((rs.head?.map Prod.fst).getD 0) (!rs.isEmpty) at') (front : at' < t → t = cap) :
    Packed cap (rs ++ [(at', len)]) := by
  refine (packed_append _ _).2 ⟨packed, trivial, fun some_ y is => ?_⟩
  obtain rfl := Option.some.inj is
  rw [layout_lastEnd layout]
  rcases placed with first | after | wraps | wrapped
  · exact absurd first.empty (by simp [some_])
  · exact .inl after.at_tail
  · have := wraps.at_zero
    have := wraps.before_first
    have := wraps.unwrapped
    exact .inr (front (by omega))
  · exact .inl wrapped.at_tail

/-- Where no run of `len` octets is free, the free octets are fewer than twice as many. -/
theorem packed_room {cap t len : Nat} {r : Nat × Nat} {rest : List (Nat × Nat)} (layout : Layout cap t (r :: rest))
    (packed : Packed cap (r :: rest))
    (none_ : if r.1 ≤ t then cap < t + len ∧ r.1 ≤ len else r.1 ≤ t + len) :
    cap < ((r :: rest).map (·.2)).sum + 2 * len := by
  obtain ⟨u, w, segments⟩ := layout
  obtain ⟨a, us, rfl⟩ := List.exists_cons_of_ne_nil segments.nonempty
  obtain ⟨rfl, -⟩ := List.cons.inj segments.split
  have first := lastEnd_sum r us segments.contig
  rw [segments.split, List.map_append, List.sum_append]
  rcases segments.tail with one | ⟨x, w', two⟩
  · have := one.tail
    rw [one.empty, List.map_nil, List.sum_nil]
    split at none_ <;> omega
  · obtain rfl := two.cons
    have second := lastEnd_sum x w' two.contig
    have := two.tail
    have := two.at_zero
    have := two.before_first
    rw [segments.split] at packed
    have := ((packed_append _ _).1 packed).2.2 (by simp) x rfl
    rw [ite_eq_right (by omega)] at none_
    omega

end UdpRing
