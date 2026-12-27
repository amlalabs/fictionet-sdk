

/-! # How a UDP queue lays its runs out in its ring of octets

A queue of `crates/layers/udp` keeps each entry's octets in one run of its ring of
octets (`Queue.place`): while the runs have not wrapped, the next run goes
right after the last one if it fits before the end, else at the start if it
ends before the first run; once wrapped, the next run goes right after the
last one if it ends before the first run. `Layout cap t rs` is that shape of
the live runs `rs` (offset and length, oldest first) in `cap` octets with the
tail at `t`: an unwrapped segment of contiguous runs from the oldest one,
then, if wrapped, a segment of contiguous runs from offset zero that ends
strictly before the oldest run.

* `place_layout`: the run `place` chooses is disjoint from every live run,
  and appending it keeps the shape.
* `pop_layout`: dropping the oldest run keeps the shape.
* `moved_layout`: moving every run of a ring that has not wrapped to its end
  keeps the shape.
* `layout_bounds`: every live run lies inside the ring. -/

namespace UdpRing

/-- Each run starts where the one before it ends. -/
def Contig : List (Nat × Nat) → Prop
  | a :: b :: rest => b.1 = a.1 + a.2 ∧ Contig (b :: rest)
  | _ => True

/-- Where the last run ends; zero for none. -/
def lastEnd : List (Nat × Nat) → Nat
  | [] => 0
  | [a] => a.1 + a.2
  | _ :: b :: rest => lastEnd (b :: rest)

/-- The wrapped segment `w` of a layout: `x` then `w'`, from offset zero,
contiguous, the tail `t` where it ends, strictly before the oldest run's
offset `first`. -/
structure Wrapped (t first : Nat) (w : List (Nat × Nat)) (x : Nat × Nat)
    (w' : List (Nat × Nat)) : Prop where
  /-- The segment is `x` then `w'`. -/
  cons : w = x :: w'
  /-- Its first run starts at offset zero. -/
  at_zero : x.1 = 0
  /-- Its runs are contiguous. -/
  contig : Contig w
  /-- The tail is where its last run ends. -/
  tail : t = lastEnd w
  /-- The tail lies before the oldest run. -/
  before_first : t < first

/-- The unwrapped shape's tail: no wrapped segment `w`, and the tail `t`
where the unwrapped segment `u` ends. -/
structure Unwrapped (t : Nat) (u w : List (Nat × Nat)) : Prop where
  /-- No wrapped segment. -/
  empty : w = []
  /-- The tail is where the unwrapped segment ends. -/
  tail : t = lastEnd u

/-- The live runs `rs` as an unwrapped segment `u` from the oldest run, then
a wrapped segment `w` (see the module doc); `first` is the oldest run's
offset. -/
structure Segments (cap t first : Nat) (rs u w : List (Nat × Nat)) : Prop where
  /-- The live runs are the unwrapped segment then the wrapped one. -/
  split : rs = u ++ w
  /-- The unwrapped segment holds the oldest run. -/
  nonempty : u ≠ []
  /-- Its runs are contiguous. -/
  contig : Contig u
  /-- It ends inside the ring. -/
  fits : lastEnd u ≤ cap
  /-- Unwrapped, the tail is where it ends; wrapped, `Wrapped`. -/
  tail : Unwrapped t u w ∨ (∃ x w', Wrapped t first w x w')

/-- The shape the queue keeps its live runs in (see the module doc). -/
def Layout (cap t : Nat) : List (Nat × Nat) → Prop
  | [] => t = 0
  | r :: rest => ∃ u w, Segments cap t r.1 (r :: rest) u w

/-- Two runs share no octet. -/
def Disjoint (a b : Nat × Nat) : Prop := a.1 + a.2 ≤ b.1 ∨ b.1 + b.2 ≤ a.1

theorem contig_bounds : ∀ (a : Nat × Nat) (rs : List (Nat × Nat)), Contig (a :: rs) →
    ∀ x ∈ a :: rs, a.1 ≤ x.1 ∧ x.1 + x.2 ≤ lastEnd (a :: rs)
  | a, [], _, x, hx => by
    simp only [List.mem_singleton] at hx; subst hx; simp [lastEnd]
  | a, b :: rest, h, x, hx => by
    obtain ⟨hb, hc⟩ := h
    have ih := contig_bounds b rest hc
    rcases List.mem_cons.1 hx with rfl | hx
    · have := (ih b List.mem_cons_self).2
      simp only [lastEnd]
      omega
    · obtain ⟨h1, h2⟩ := ih x hx
      simp only [lastEnd]
      omega

theorem lastEnd_ge (a : Nat × Nat) (rs : List (Nat × Nat)) (h : Contig (a :: rs)) :
    a.1 + a.2 ≤ lastEnd (a :: rs) :=
  (contig_bounds a rs h a List.mem_cons_self).2

theorem contig_snoc : ∀ (rs : List (Nat × Nat)) (l : Nat), rs ≠ [] → Contig rs →
    Contig (rs ++ [(lastEnd rs, l)]) ∧ lastEnd (rs ++ [(lastEnd rs, l)]) = lastEnd rs + l
  | [], _, h, _ => absurd rfl h
  | [a], l, _, _ => by simp [Contig, lastEnd]
  | a :: b :: rest, l, _, h => by
    obtain ⟨hb, hc⟩ := h
    obtain ⟨c', e'⟩ := contig_snoc (b :: rest) l (by simp) hc
    refine ⟨?_, ?_⟩
    · show Contig (a :: (b :: rest ++ [(lastEnd (a :: b :: rest), l)]))
      simp only [List.cons_append] at c' ⊢
      exact ⟨hb, by simpa [lastEnd] using c'⟩
    · simp only [List.cons_append] at e' ⊢
      simpa [lastEnd] using e'

theorem contig_tail : ∀ (a : Nat × Nat) (rs : List (Nat × Nat)), Contig (a :: rs) → Contig rs
  | _, [], _ => trivial
  | _, _ :: _, h => h.2

theorem lastEnd_cons (a b : Nat × Nat) (rs : List (Nat × Nat)) :
    lastEnd (a :: b :: rs) = lastEnd (b :: rs) := rfl

/-- Every live run lies inside the ring. -/
theorem layout_bounds {cap t : Nat} {rs : List (Nat × Nat)} (h : Layout cap t rs) :
    ∀ x ∈ rs, x.1 + x.2 ≤ cap := by
  cases rs with
  | nil => intro x hx; cases hx
  | cons r rest =>
    obtain ⟨u, w, hs⟩ := h
    have he := hs.split
    have eu := hs.fits
    intro x hx
    rw [he] at hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨a, us, rfl⟩ := List.exists_cons_of_ne_nil hs.nonempty
      have := (contig_bounds a us hs.contig x hx).2
      omega
    · rcases hs.tail with hu | ⟨y, w', hy⟩
      · obtain rfl := hu.empty
        cases hx
      · obtain rfl := hy.cons
        have ht := hy.tail
        have hlt := hy.before_first
        have := (contig_bounds y w' hy.contig x hx).2
        obtain ⟨a, us, rfl⟩ := List.exists_cons_of_ne_nil hs.nonempty
        have ha : a = r := by simp at he; exact he.1.symm
        subst ha
        have := lastEnd_ge a us hs.contig
        omega

/-- The runs have not wrapped, the next run does not fit before the end, and
it goes to offset zero, ending before the oldest run at `h`. -/
structure WrapsToStart (cap t len h : Nat) (nonempty : Bool) (at' : Nat) : Prop where
  /-- There is an oldest run. -/
  nonempty : nonempty = true
  /-- The runs have not wrapped. -/
  unwrapped : h ≤ t
  /-- The run does not fit before the end. -/
  past_end : cap < t + len
  /-- It ends before the oldest run. -/
  before_first : len < h
  /-- It goes to offset zero. -/
  at_zero : at' = 0

/-- There is no live run: the run goes to offset zero and fits in the ring. -/
structure PlacedFirst (cap len : Nat) (nonempty : Bool) (at' : Nat) : Prop where
  /-- There is no oldest run. -/
  empty : nonempty = false
  /-- It goes to offset zero. -/
  at_zero : at' = 0
  /-- It fits in the ring. -/
  fits : len ≤ cap

/-- The runs have not wrapped and the run fits before the end: it goes where
the last run ends, the tail `t`. -/
structure PlacedAfter (cap t len h : Nat) (nonempty : Bool) (at' : Nat) : Prop where
  /-- There is an oldest run. -/
  nonempty : nonempty = true
  /-- The runs have not wrapped. -/
  unwrapped : h ≤ t
  /-- The run fits before the end. -/
  fits : t + len ≤ cap
  /-- It goes at the tail. -/
  at_tail : at' = t

/-- The runs have wrapped and the run ends before the oldest run at `h`: it
goes where the last run ends, the tail `t`. -/
structure PlacedWrapped (t len h : Nat) (nonempty : Bool) (at' : Nat) : Prop where
  /-- There is an oldest run. -/
  nonempty : nonempty = true
  /-- The runs have wrapped. -/
  wrapped : t < h
  /-- It ends before the oldest run. -/
  before_first : t + len < h
  /-- It goes at the tail. -/
  at_tail : at' = t

/-- A run at `at` of `len` octets, where `place` puts it, given the oldest
run's offset `h` (when there is one), the tail `t` and the capacity `cap`. -/
def Placed (cap t len h : Nat) (nonempty : Bool) (at' : Nat) : Prop :=
  PlacedFirst cap len nonempty at' ∨ PlacedAfter cap t len h nonempty at' ∨
  WrapsToStart cap t len h nonempty at' ∨ PlacedWrapped t len h nonempty at'

/-- The run `place` chooses shares no octet with a live run, and appending
it keeps the shape, with the tail after it. -/
theorem place_layout {cap t len at' : Nat} {rs : List (Nat × Nat)} (hl : Layout cap t rs)
    (hp : Placed cap t len ((rs.head?.map Prod.fst).getD 0) (!rs.isEmpty) at') :
    (∀ x ∈ rs, Disjoint (at', len) x) ∧ Layout cap (at' + len) (rs ++ [(at', len)]) := by
  cases rs with
  | nil =>
    have hp' : at' = 0 ∧ len ≤ cap := by
      rcases hp with hf | ha | hw | hw'
      · exact ⟨hf.at_zero, hf.fits⟩
      · have h := ha.nonempty
        simp at h
      · have h := hw.nonempty
        simp at h
      · have h := hw'.nonempty
        simp at h
    obtain ⟨rfl, hle⟩ := hp'
    refine ⟨fun x hx => by simp at hx, ?_⟩
    exact ⟨[(0, len)], [], {
      split := by simp, nonempty := by simp, contig := trivial,
      fits := by simp [lastEnd]; omega, tail := Or.inl { empty := rfl, tail := by simp [lastEnd] } }⟩
  | cons r rest =>
    obtain ⟨u, w, hs⟩ := hl
    obtain ⟨a, us, rfl⟩ := List.exists_cons_of_ne_nil hs.nonempty
    have he := hs.split
    simp only [List.cons_append, List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have cu := hs.contig
    have eu := hs.fits
    have hge := lastEnd_ge r us cu
    have hbu := contig_bounds r us cu
    simp only [List.head?_cons, Option.map_some, Option.getD_some, List.isEmpty_cons,
      Bool.not_false] at hp
    rcases hp with hf | ha | hw | hw'
    · have h := hf.empty
      cases h
    · -- unwrapped, after the last run
      have hlt := ha.unwrapped
      have hfit := ha.fits
      have hat := ha.at_tail
      subst at'
      rcases hs.tail with hu | ⟨y, w', hy⟩
      · obtain rfl := hu.empty
        have ht := hu.tail
        rw [List.append_nil]
        refine ⟨fun x hx => ?_, ?_⟩
        · right
          have := (hbu x (by simpa using hx)).2
          simp only; omega
        · obtain ⟨c', e'⟩ := contig_snoc (r :: us) len (by simp) cu
          rw [← ht] at c' e'
          exact ⟨r :: us ++ [(t, len)], [], {
            split := by simp, nonempty := by simp, contig := c',
            fits := by omega, tail := Or.inl { empty := rfl, tail := by rw [e'] } }⟩
      · have := hy.before_first
        omega
    · -- unwrapped, wrapping to the start
      have hlt := hw.unwrapped
      have hover := hw.past_end
      have hsmall := hw.before_first
      have hat := hw.at_zero
      subst at'
      rcases hs.tail with hu | ⟨y, w', hy⟩
      · obtain rfl := hu.empty
        rw [List.append_nil]
        refine ⟨fun x hx => ?_, ?_⟩
        · left
          have := (hbu x (by simpa using hx)).1
          simp only; omega
        · exact ⟨r :: us, [(0, len)], {
            split := by simp, nonempty := by simp, contig := cu,
            fits := eu, tail := Or.inr ⟨(0, len), [], {
              cons := rfl, at_zero := rfl,
              contig := trivial, tail := by simp [lastEnd], before_first := by simp; omega }⟩ }⟩
      · have := hy.before_first
        omega
    · -- wrapped, after the last run
      have hle := hw'.wrapped
      have hfit := hw'.before_first
      have hat := hw'.at_tail
      subst at'
      rcases hs.tail with hu | ⟨y, w', hy⟩
      · have ht := hu.tail
        omega
      · obtain rfl := hy.cons
        have hy0 := hy.at_zero
        have cw := hy.contig
        have ht := hy.tail
        have htlt := hy.before_first
        have hbw := contig_bounds y w' cw
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_append.1 (by simpa using hx : x ∈ r :: us ++ y :: w') with hx | hx
          · left; have := (hbu x hx).1; simp only; omega
          · right; have := (hbw x hx).2; simp only; omega
        · obtain ⟨c', e'⟩ := contig_snoc (y :: w') len (by simp) cw
          rw [← ht] at c' e'
          exact ⟨r :: us, y :: w' ++ [(t, len)], {
            split := by simp, nonempty := by simp,
            contig := cu, fits := eu, tail := Or.inr ⟨y, w' ++ [(t, len)], {
              cons := by simp,
              at_zero := hy0, contig := c', tail := by rw [e'], before_first := by omega }⟩ }⟩

/-- Dropping the oldest run keeps the shape; the tail goes to zero with the
last run. -/
theorem pop_layout {cap t : Nat} {r : Nat × Nat} {rest : List (Nat × Nat)}
    (hl : Layout cap t (r :: rest)) : Layout cap (if rest = [] then 0 else t) rest := by
  obtain ⟨u, w, hs⟩ := hl
  obtain ⟨a, us, rfl⟩ := List.exists_cons_of_ne_nil hs.nonempty
  have he := hs.split
  simp only [List.cons_append, List.cons.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have cu := hs.contig
  have eu := hs.fits
  have hw := hs.tail
  cases us with
  | cons b us =>
    have cu' := contig_tail r (b :: us) cu
    have hb : b.1 = r.1 + r.2 := cu.1
    simp only [List.cons_append, reduceCtorEq, ↓reduceIte]
    refine ⟨b :: us, w, {
      split := by simp, nonempty := by simp, contig := cu',
      fits := by rwa [lastEnd_cons] at eu, tail := ?_ }⟩
    rcases hw with hu | ⟨y, w', hy⟩
    · exact Or.inl { empty := hu.empty, tail := by rw [hu.tail]; rfl }
    · have htlt := hy.before_first
      exact Or.inr ⟨y, w', {
        cons := hy.cons, at_zero := hy.at_zero, contig := hy.contig,
        tail := hy.tail, before_first := by omega }⟩
  | nil =>
    simp only [List.nil_append]
    rcases hw with hu | ⟨y, w', hy⟩
    · obtain rfl := hu.empty
      have ht := hu.tail
      simp [Layout]
    · obtain rfl := hy.cons
      have ht := hy.tail
      have htlt := hy.before_first
      simp only [reduceCtorEq, ↓reduceIte]
      refine ⟨y :: w', [], {
        split := by simp, nonempty := by simp, contig := hy.contig,
        fits := ?_, tail := Or.inl { empty := rfl, tail := ht } }⟩
      simp [lastEnd] at eu
      omega

/-- Where the runs have not wrapped, they lie between the oldest one and the
tail. -/
theorem unwrapped_bounds {cap t : Nat} {r : Nat × Nat} {rest : List (Nat × Nat)}
    (hl : Layout cap t (r :: rest)) (hu : r.1 ≤ t) :
    ∀ x ∈ r :: rest, r.1 ≤ x.1 ∧ x.1 + x.2 ≤ t := by
  obtain ⟨u, w, hs⟩ := hl
  rcases hs.tail with hw | ⟨x, w', hw⟩
  · have he := hs.split
    rw [hw.empty, List.append_nil] at he
    subst he
    rw [hw.tail]
    exact contig_bounds r rest hs.contig
  · have := hw.before_first
    omega

/-- Moving every run of a segment by `g` octets keeps it contiguous. -/
theorem contig_moved (g : Nat) : ∀ rs : List (Nat × Nat), Contig rs →
    Contig (rs.map fun x => (x.1 + g, x.2))
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, h => ⟨by have := h.1; simp only; omega, contig_moved g (b :: rest) h.2⟩

theorem lastEnd_moved (g : Nat) : ∀ rs : List (Nat × Nat), rs ≠ [] →
    lastEnd (rs.map fun x => (x.1 + g, x.2)) = lastEnd rs + g
  | [], h => absurd rfl h
  | [a], _ => by simp only [List.map_cons, List.map_nil, lastEnd]; omega
  | _ :: b :: rest, _ => lastEnd_moved g (b :: rest) (by simp)

/-- Where the runs have not wrapped, the oldest one at or before the tail,
moving them all to the end of the ring keeps the shape. -/
theorem moved_layout {cap t : Nat} {r : Nat × Nat} {rest : List (Nat × Nat)}
    (hl : Layout cap t (r :: rest)) (hu : r.1 ≤ t) :
    Layout cap cap ((r :: rest).map fun x => (x.1 + (cap - t), x.2)) := by
  obtain ⟨u, w, hs⟩ := hl
  have fits := hs.fits
  rcases hs.tail with hw | ⟨x, w', hw⟩
  · have tail := hw.tail
    have he := hs.split
    rw [hw.empty, List.append_nil] at he
    subst he
    have last := lastEnd_moved (cap - t) _ hs.nonempty
    simp only [List.map_cons] at last ⊢
    exact ⟨_, [], {
      split := (List.append_nil _).symm, nonempty := by simp, contig := contig_moved _ _ hs.contig,
      fits := by omega, tail := Or.inl { empty := rfl, tail := by omega } }⟩
  · have := hw.before_first
    omega

end UdpRing
