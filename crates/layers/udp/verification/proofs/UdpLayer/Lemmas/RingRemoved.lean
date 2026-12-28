import UdpLayer.Lemmas.RingPacked

/-! # Taking a run out of the middle of a UDP queue

`Queue::remove` closes the hole that a run `g` leaves between older and newer
runs. Behind the newest run there is none: the tail goes back to the end of the
run before it (`drop_last`). Not wrapped before `g`, the older runs move up over
it (`close_up`); wrapped before `g`, the newer runs move down over it and the
tail with them (`close_down`). These two say what lies outside the octets that
move, that the shape of the ring is kept, and that packed runs stay packed. -/

namespace UdpRing

/-- A row of runs is contiguous when its two parts are and they meet. -/
theorem contig_append : ∀ (xs ys : List (Nat × Nat)),
    Contig (xs ++ ys) ↔ Contig xs ∧ Contig ys ∧ (xs ≠ [] → ∀ y ∈ ys.head?, y.1 = lastEnd xs)
  | [], ys => by simp [Contig]
  | [a], [] => by simp [Contig]
  | [a], y :: ys => by simp [Contig, lastEnd, and_comm]
  | a :: b :: rest, ys => by
    have ih := contig_append (b :: rest) ys
    simp only [List.cons_append, Contig, lastEnd] at ih ⊢
    rw [ih]
    simp [and_assoc]

/-- Moving every run of a contiguous row down by no more than the octets
before the first one keeps it contiguous. -/
theorem contig_lowered (g : Nat) : ∀ rs : List (Nat × Nat), Contig rs → (∀ x ∈ rs.head?, g ≤ x.1) →
    Contig (rs.map fun x => (x.1 - g, x.2)) ∧
      (rs ≠ [] → lastEnd (rs.map fun x => (x.1 - g, x.2)) = lastEnd rs - g)
  | [], _, _ => ⟨trivial, fun h => absurd rfl h⟩
  | [a], _, h => ⟨trivial, fun _ => by have := h a rfl; simp only [List.map_cons, List.map_nil, lastEnd]; omega⟩
  | a :: b :: rest, h, low => by
    have first := low a rfl
    have next := h.1
    obtain ⟨c, e⟩ := contig_lowered g (b :: rest) h.2 (by simp; omega)
    exact ⟨⟨by simp only; omega, c⟩, fun _ => e (by simp)⟩

/-- No run holds the octet at `k`. -/
def Free (rs : List (Nat × Nat)) (k : Nat) : Prop := ∀ x ∈ rs, k < x.1 ∨ x.1 + x.2 ≤ k

/-- An octet that no run of a contiguous row holds lies before the row or past it. -/
theorem free_contig {k : Nat} : ∀ (a : Nat × Nat) (rs : List (Nat × Nat)), Contig (a :: rs) → Free (a :: rs) k →
    k < a.1 ∨ lastEnd (a :: rs) ≤ k
  | a, [], _, free => free a List.mem_cons_self
  | a, b :: rest, contig, free => by
    have here := free a List.mem_cons_self
    have later := free_contig b rest contig.2 fun x hx => free x (List.mem_cons_of_mem _ hx)
    have := contig.1
    rw [lastEnd_cons]
    omega

/-- Without its newest run `g` the row keeps the shape, its tail where the run
before `g` ends. -/
theorem drop_last {cap t : Nat} {r g : Nat × Nat} {olds : List (Nat × Nat)} (hl : Layout cap t ((r :: olds) ++ [g])) :
    Layout cap (lastEnd (r :: olds)) (r :: olds) := by
  obtain ⟨u, w, hs⟩ := hl
  have split : (r :: olds) ++ [g] = u ++ w := hs.split
  have fits := hs.fits
  rcases w.eq_nil_or_concat with rfl | ⟨w, last, rfl⟩
  · rw [List.append_nil] at split
    obtain ⟨before, -, meets⟩ := (contig_append _ _).1 (split ▸ hs.contig)
    have next := meets (by simp) g rfl
    rw [← split, lastEnd_append] at fits
    simp only [lastEnd] at fits
    exact ⟨r :: olds, [], {
      split := by simp, nonempty := by simp, contig := before, fits := by omega,
      tail := Or.inl { empty := rfl, tail := rfl } }⟩
  · rw [List.concat_eq_append, ← List.append_assoc] at split
    obtain ⟨older, same⟩ := List.append_inj' split rfl
    obtain rfl := (List.cons.inj same).1
    refine ⟨u, w, { split := older, nonempty := hs.nonempty, contig := hs.contig, fits := fits, tail := ?_ }⟩
    cases w with
    | nil => exact Or.inl { empty := rfl, tail := by rw [older, List.append_nil] }
    | cons x w =>
      obtain ⟨y, w', hy⟩ := hs.tail.resolve_left fun hu => by simpa using hu.empty
      have cons := hy.cons
      have tail := hy.tail
      have low := hy.before_first
      have contig := hy.contig
      rw [List.concat_eq_append] at cons tail contig
      obtain ⟨before, -, meets⟩ := (contig_append _ _).1 contig
      have next := meets (by simp) g rfl
      rw [lastEnd_append] at tail
      simp only [lastEnd] at tail
      obtain rfl := (List.cons.inj cons).1
      exact Or.inr ⟨x, w, {
        cons := rfl, at_zero := hy.at_zero, contig := before, tail := by rw [older, lastEnd_append],
        before_first := by rw [older, lastEnd_append]; omega }⟩

/-- The run `g` after the oldest one `r`, with nothing wrapped between the
two: the runs before it lie between the oldest one and `g`, the runs after it
outside, and moved up over `g` they keep the shape. An octet that no run held is
not among those that move, and no run holds it after. -/
theorem close_up {cap t : Nat} {r g : Nat × Nat} {olds news : List (Nat × Nat)}
    (hl : Layout cap t ((r :: olds) ++ g :: news)) (up : r.1 ≤ g.1) :
    (∀ x ∈ r :: olds, r.1 ≤ x.1 ∧ x.1 + x.2 ≤ g.1) ∧ g.1 + g.2 ≤ cap ∧
      (∀ x ∈ news, g.1 + g.2 ≤ x.1 ∨ x.1 + x.2 ≤ r.1) ∧
      Layout cap t ((r :: olds).map (fun x => (x.1 + g.2, x.2)) ++ news) ∧
      (Packed cap ((r :: olds) ++ g :: news) → Packed cap ((r :: olds).map (fun x => (x.1 + g.2, x.2)) ++ news)) ∧
      ∀ k, Free ((r :: olds) ++ g :: news) k →
        (k < r.1 ∨ g.1 + g.2 ≤ k) ∧ Free ((r :: olds).map (fun x => (x.1 + g.2, x.2)) ++ news) k := by
  obtain ⟨u, w, hs⟩ := hl
  have split : (r :: olds) ++ g :: news = u ++ w := hs.split
  have inFront : ∀ x ∈ w, x.1 + x.2 < r.1 := by
    intro x hx
    rcases hs.tail with hu | ⟨y, w', hy⟩
    · rw [hu.empty] at hx; cases hx
    · obtain rfl := hy.cons
      have := (contig_bounds y w' hy.contig x hx).2
      have := hy.tail
      have := hy.before_first
      omega
  have notFront : g ∉ w := fun h => by have := inFront g h; omega
  obtain ⟨more, rfl, rfl⟩ : ∃ more, u = (r :: olds) ++ g :: more ∧ news = more ++ w := by
    rcases List.append_eq_append_iff.1 split with ⟨a, ha, hb⟩ | ⟨a, ha, hb⟩
    · cases a with
      | nil => exact absurd (by rw [← List.nil_append w, ← hb]; simp) notFront
      | cons b a =>
        simp only [List.cons_append, List.cons.injEq] at hb
        exact ⟨a, by rw [ha, hb.1], hb.2⟩
    · exact absurd (by rw [hb]; simp) notFront
  obtain ⟨before, rest, meets⟩ := (contig_append _ _).1 hs.contig
  have at_ : g.1 = lastEnd (r :: olds) := meets (by simp) g rfl
  have ends : lastEnd ((r :: olds) ++ g :: more) = lastEnd (g :: more) := lastEnd_append _ _ _
  have fits := hs.fits
  have bounds := contig_bounds r olds before
  have after := contig_bounds g more rest
  have moved := lastEnd_moved g.2 (r :: olds) (by simp)
  have last : lastEnd ((r :: olds).map (fun x => (x.1 + g.2, x.2)) ++ more) = lastEnd (g :: more) := by
    cases more with
    | nil => rw [List.append_nil, moved, ← at_]; rfl
    | cons b more => rw [lastEnd_append]; rfl
  have here := (after g List.mem_cons_self).2
  refine ⟨fun x hx => by have := bounds x hx; omega, by omega, fun x hx => ?_, ?_, fun packed => ?_, fun k free => ?_⟩
  · rcases List.mem_append.1 hx with hx | hx
    · refine Or.inl ?_
      cases more with
      | nil => cases hx
      | cons b more =>
        have := (contig_bounds b more rest.2 x hx).1
        have := rest.1
        omega
    · exact Or.inr (Nat.le_of_lt (inFront x hx))
  · refine ⟨(r :: olds).map (fun x => (x.1 + g.2, x.2)) ++ more, w, {
      split := by simp, nonempty := by simp,
      contig := (contig_append _ _).2 ⟨contig_moved _ _ before, contig_tail g more rest, fun _ y hy => ?_⟩,
      fits := by omega, tail := ?_ }⟩
    · rw [moved, ← at_]
      cases more with
      | nil => cases hy
      | cons b more =>
        obtain rfl : b = y := by simpa using hy
        exact rest.1
    · rcases hs.tail with hu | ⟨y, w', hy⟩
      · exact Or.inl { empty := hu.empty, tail := by rw [hu.tail, last, ends] }
      · exact Or.inr ⟨y, w', { hy with before_first := by have := hy.before_first; show t < r.1 + g.2; omega }⟩
  · obtain ⟨-, newer, -⟩ := (packed_append _ _).1 packed
    obtain ⟨-, newer, next⟩ := (packed_append [g] _).1 newer
    refine (packed_append _ _).2 ⟨packed_of_contig (contig_moved _ _ before), newer, fun _ y hy => ?_⟩
    rw [moved, ← at_]
    exact next (by simp) y hy
  · have joined : Contig ((r :: olds) ++ [g]) := (contig_append _ _).2 ⟨before, trivial, fun _ y hy => by
      obtain rfl := Option.some.inj hy
      exact at_⟩
    have out := free_contig r (olds ++ [g]) joined fun x hx => free x (by simp at hx ⊢; tauto)
    rw [← List.cons_append, lastEnd_append] at out
    refine ⟨out, fun x hx => ?_⟩
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      have := bounds y hy
      simp only [lastEnd] at out ⊢
      omega
    · exact free x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))

/-- The run `g` lies before the oldest one `r`, in the wrapped segment, and
`b` after it: the runs after it lie between it and the tail, the runs before it
outside, and moved down over `g`, the tail with them, they keep the shape. An
octet that no run held is not among those that move, and no run holds it after. -/
theorem close_down {cap t : Nat} {r g b : Nat × Nat} {olds more : List (Nat × Nat)}
    (hl : Layout cap t ((r :: olds) ++ g :: b :: more)) (down : g.1 < r.1) :
    (∀ x ∈ b :: more, g.1 + g.2 ≤ x.1 ∧ x.1 + x.2 ≤ t) ∧ g.1 + g.2 ≤ t ∧
      (∀ x ∈ r :: olds, x.1 + x.2 ≤ g.1 ∨ t ≤ x.1) ∧
      Layout cap (t - g.2) ((r :: olds) ++ (b :: more).map fun x => (x.1 - g.2, x.2)) ∧
      (Packed cap ((r :: olds) ++ g :: b :: more) →
        Packed cap ((r :: olds) ++ (b :: more).map fun x => (x.1 - g.2, x.2))) ∧
      ∀ k, Free ((r :: olds) ++ g :: b :: more) k →
        (k < g.1 ∨ t ≤ k) ∧ Free ((r :: olds) ++ (b :: more).map fun x => (x.1 - g.2, x.2)) k := by
  obtain ⟨u, w, hs⟩ := hl
  obtain ⟨a, us, rfl⟩ := List.exists_cons_of_ne_nil hs.nonempty
  have split : (r :: olds) ++ g :: b :: more = (a :: us) ++ w := hs.split
  obtain rfl : r = a := by simp at split; exact split.1
  have back := contig_bounds r us hs.contig
  have notBack : g ∉ r :: us := fun h => by have := back g h; omega
  obtain ⟨some_, rfl, same⟩ : ∃ some_, w = some_ ++ g :: b :: more ∧ r :: olds = r :: us ++ some_ := by
    rcases List.append_eq_append_iff.1 split with ⟨a, ha, hb⟩ | ⟨a, ha, hb⟩
    · cases a with
      | nil => exact ⟨[], by simpa using hb.symm, by simpa using ha.symm⟩
      | cons c a =>
        simp only [List.cons_append, List.cons.injEq] at hb
        exact absurd (by rw [ha, hb.1]; simp) notBack
    · exact ⟨a, hb, ha⟩
  obtain ⟨y, w', hy⟩ := hs.tail.resolve_left fun hu => by simpa using hu.empty
  obtain ⟨before, rest, meets⟩ := (contig_append _ _).1 hy.contig
  have ends : t = lastEnd (b :: more) := by rw [hy.tail, lastEnd_append]; rfl
  have low := hy.before_first
  have next : b.1 = g.1 + g.2 := rest.1
  have after := contig_bounds b more rest.2
  have front : ∀ x ∈ some_, x.1 + x.2 ≤ g.1 := by
    cases some_ with
    | nil => simp
    | cons c rest =>
      intro x hx
      have := (contig_bounds c rest before x hx).2
      have := meets (by simp) g rfl
      omega
  obtain ⟨lowered, last⟩ := contig_lowered g.2 (b :: more) rest.2 (by simp; omega)
  have last := last (by simp)
  have here := after b List.mem_cons_self
  refine ⟨fun x hx => ?_, by omega, fun x hx => ?_, ?_, fun packed => ?_, fun k free => ?_⟩
  · have := after x hx
    omega
  · rw [same] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact Or.inr (by have := (back x hx).1; omega)
    · exact Or.inl (front x hx)
  · have contig : Contig (some_ ++ (b :: more).map fun x => (x.1 - g.2, x.2)) :=
      (contig_append _ _).2 ⟨before, lowered, fun held y hy => by
        obtain rfl := Option.some.inj hy
        have := meets held g rfl
        simp only
        omega⟩
    have tail : t - g.2 = lastEnd (some_ ++ (b :: more).map fun x => (x.1 - g.2, x.2)) := by
      rw [List.map_cons, lastEnd_append, ends]
      exact last.symm
    refine ⟨r :: us, some_ ++ (b :: more).map fun x => (x.1 - g.2, x.2), {
      split := by show (r :: olds) ++ _ = _; rw [same, List.append_assoc], nonempty := by simp, contig := hs.contig,
      fits := hs.fits, tail := Or.inr ?_ }⟩
    cases some_ with
    | nil =>
      obtain rfl := (List.cons.inj hy.cons).1
      exact ⟨_, _, {
        cons := rfl, at_zero := by have := hy.at_zero; simp only; omega, contig, tail, before_first := by omega }⟩
    | cons c rest =>
      obtain rfl := (List.cons.inj hy.cons).1
      exact ⟨_, _, { cons := rfl, at_zero := hy.at_zero, contig, tail, before_first := by omega }⟩
  · obtain ⟨older, -, joins⟩ := (packed_append _ _).1 packed
    refine (packed_append _ _).2 ⟨older, packed_of_contig lowered, fun held y hy => ?_⟩
    obtain rfl := Option.some.inj hy
    have := joins held g rfl
    simp only
    omega
  · have out := free_contig g (b :: more) rest fun x hx => free x (List.mem_append_right _ hx)
    rw [lastEnd_cons, ← ends] at out
    refine ⟨out, fun x hx => ?_⟩
    rcases List.mem_append.1 hx with hx | hx
    · exact free x (List.mem_append_left _ hx)
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      have := after y hy
      simp only
      omega

end UdpRing
