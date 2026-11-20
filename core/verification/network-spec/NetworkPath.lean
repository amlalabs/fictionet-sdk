module

public import Std

@[expose] public section

/-! # Paths and finite loss

A path is one direction between two machines of one run: what the first
has given by each moment, and what the second has taken. Nothing here names
a machine or a packet format, so the same words serve TCP, QUIC, DNS over UDP
and DHCP.

* `Path.GivenAt p i x`, `Path.TakenAt p j x`: `x` was given at moment `i`,
  taken at moment `j`.
* `Path.FiniteLoss p`: after the last loss, everything given is taken. This
  is the only loss hypothesis a protocol proof uses.
* `Path.fair_channel`: the classic fair channel, "an item given again and
  again is taken again and again", is a corollary.

The places a path runs through (TCP, seam, IP, network, IP, seam, TCP) each
count what they lose. A count is a `Counter`; it `Rises` (never falls), and
under finite loss it `Stops`.

* `Path.Arrives p q R d`: every item given on `p` is matched, by `R`, by an
  item taken on `q`, or the counter `d` counts a drop at that moment or
  later.
* `Path.Feeds q r S d`: every item taken on `q` is given on `r`, matched by
  `S`, or `d` counts a drop. This is a relay: a seam, or IP.
* `Path.Counted p d`: `Arrives p p Eq d`, one hop that counts its drops.
* `Path.Arrives.feed`: a hop that arrives, then a relay, then a counted hop,
  arrives, with the sum of the three counters.
* `Path.Arrives.finiteLoss`: once the counter stops, a path that arrives with
  `Eq` has finite loss.
* `Counter.stops_add`, `Counter.Stops.left`, `Counter.Stops.right`: the sum
  of counters that rise stops exactly when each stops.

A run in which some place drops forever is a run with no finite loss, and
the theorems over `FiniteLoss` say nothing about it.
-/

namespace Machines

/-- A drop count at each moment of a run. -/
abbrev Counter := Nat → Nat

namespace Counter

/-- Two counts added moment by moment: the drops of two places. -/
def sum (d e : Counter) : Counter := fun i => d i + e i

/-- The count never falls. -/
def Rises (d : Counter) : Prop := ∀ i, d i ≤ d (i + 1)

/-- From some moment on, the count does not change. -/
def Stops (d : Counter) : Prop := ∃ n₀, ∀ i, n₀ ≤ i → d (i + 1) = d i

/-- The count went up from moment `j` to moment `j + 1`. -/
def DropAt (d : Counter) (j : Nat) : Prop := d j < d (j + 1)

theorem Rises.add {d e : Counter} (hd : d.Rises) (he : e.Rises) : Rises (sum d e) := by
  intro i
  have := hd i
  have := he i
  show d i + e i ≤ d (i + 1) + e (i + 1)
  omega

theorem Rises.dropAt_left {d e : Counter} (he : e.Rises) {j : Nat} (h : d.DropAt j) :
    DropAt (sum d e) j := by
  have := he j
  unfold DropAt at h ⊢
  show d j + e j < d (j + 1) + e (j + 1)
  omega

theorem Rises.dropAt_right {d e : Counter} (hd : d.Rises) {j : Nat} (h : e.DropAt j) :
    DropAt (sum d e) j := by
  have := hd j
  unfold DropAt at h ⊢
  show d j + e j < d (j + 1) + e (j + 1)
  omega

theorem Stops.no_drop {d : Counter} {n₀ : Nat} (stops : ∀ i, n₀ ≤ i → d (i + 1) = d i)
    {j : Nat} (late : n₀ ≤ j) : ¬ d.DropAt j := by
  have := stops j late
  unfold DropAt
  omega

theorem stops_add {d e : Counter} (hd : d.Stops) (he : e.Stops) : Stops (sum d e) := by
  obtain ⟨n, hn⟩ := hd
  obtain ⟨m, hm⟩ := he
  refine ⟨max n m, fun i le => ?_⟩
  have := hn i (by omega)
  have := hm i (by omega)
  show d (i + 1) + e (i + 1) = d i + e i
  omega

theorem Stops.left {d e : Counter} (hd : d.Rises) (he : e.Rises) (h : Stops (sum d e)) :
    d.Stops := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, fun i le => ?_⟩
  have both : d (i + 1) + e (i + 1) = d i + e i := hn i le
  have := hd i
  have := he i
  omega

theorem Stops.right {d e : Counter} (hd : d.Rises) (he : e.Rises) (h : Stops (sum d e)) :
    e.Stops := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, fun i le => ?_⟩
  have both : d (i + 1) + e (i + 1) = d i + e i := hn i le
  have := hd i
  have := he i
  omega

end Counter

/-- A one-way path between two machines of one run: what the first has given
by each moment, and what the second has taken. -/
structure Path (α : Type) where
  sent : Nat → List α
  got : Nat → List α

namespace Path

variable {α β γ : Type}

/-- `x` was given at moment `i`: it is among the items added to `sent`
between moment `i` and moment `i + 1`. -/
def GivenAt (p : Path α) (i : Nat) (x : α) : Prop :=
  x ∈ (p.sent (i + 1)).drop (p.sent i).length

/-- `x` was taken at moment `j`. -/
def TakenAt (p : Path α) (j : Nat) (x : α) : Prop :=
  x ∈ (p.got (j + 1)).drop (p.got j).length

/-- After the last loss, everything given is taken. -/
def FiniteLoss (p : Path α) : Prop :=
  ∃ n₀, ∀ i, n₀ ≤ i → ∀ x, p.GivenAt i x → ∃ j, i ≤ j ∧ p.TakenAt j x

/-- The classic fair channel: an item given again and again is taken again
and again. It is a corollary of finite loss. It says nothing on a 64-bit
machine, which gives no item infinitely often; `FiniteLoss` is the clause the
proofs use. -/
theorem fair_channel {p : Path α} (loss : p.FiniteLoss) {x : α}
    (often : ∀ i, ∃ j, i ≤ j ∧ p.GivenAt j x) : ∀ i, ∃ j, i ≤ j ∧ p.TakenAt j x := by
  obtain ⟨n₀, late⟩ := loss
  intro i
  obtain ⟨j, le, given⟩ := often (max i n₀)
  obtain ⟨k, jk, taken⟩ := late j (by omega) x given
  exact ⟨k, by omega, taken⟩

/-- Every item given on `p` is matched by `R` by an item taken on `q`, at
that moment or later, or `d` counts a drop then or later. -/
def Arrives (p : Path α) (q : Path β) (R : α → β → Prop) (d : Counter) : Prop :=
  ∀ i x, p.GivenAt i x → ∃ j, i ≤ j ∧ ((∃ y, R x y ∧ q.TakenAt j y) ∨ d.DropAt j)

/-- A relay: every item taken on `q` is given on `r`, matched by `S`, at that
moment or later, or `d` counts a drop then or later. -/
def Feeds (q : Path β) (r : Path γ) (S : β → γ → Prop) (d : Counter) : Prop :=
  ∀ j y, q.TakenAt j y → ∃ k, j ≤ k ∧ ((∃ z, S y z ∧ r.GivenAt k z) ∨ d.DropAt k)

/-- One hop that counts its drops: everything given is taken, or counted. -/
def Counted (p : Path α) (d : Counter) : Prop := Arrives p p Eq d

/-- What one end of `p` gives and the far end of `q` takes. -/
def span (p q : Path α) : Path α := ⟨p.sent, q.got⟩

theorem Arrives.imp {p : Path α} {q : Path β} {R R' : α → β → Prop} {d : Counter}
    (h : Arrives p q R d) (sub : ∀ x y, R x y → R' x y) : Arrives p q R' d := by
  intro i x given
  obtain ⟨j, ij, ⟨y, r, taken⟩ | drop⟩ := h i x given
  · exact ⟨j, ij, .inl ⟨y, sub x y r, taken⟩⟩
  · exact ⟨j, ij, .inr drop⟩

/-- A hop that arrives, a relay, and a counted hop: the whole arrives, with
the sum of the three counters. Each counter must rise, so that a drop
counted in one is a drop of the sum. -/
theorem Arrives.feed {p : Path α} {q : Path β} {r : Path γ} {R : α → β → Prop}
    {S : β → γ → Prop} {d₁ d₂ d₃ : Counter} (h₁ : Arrives p q R d₁) (h₂ : Feeds q r S d₂)
    (h₃ : Counted r d₃) (r₁ : d₁.Rises) (r₂ : d₂.Rises) (r₃ : d₃.Rises) :
    Arrives p r (fun x z => ∃ y, R x y ∧ S y z) (Counter.sum (Counter.sum d₁ d₂) d₃) := by
  intro i x given
  obtain ⟨j, ij, ⟨y, rxy, taken⟩ | drop⟩ := h₁ i x given
  · obtain ⟨k, jk, ⟨z, syz, given'⟩ | drop⟩ := h₂ j y taken
    · obtain ⟨l, kl, ⟨z', same, taken'⟩ | drop⟩ := h₃ k z given'
      · subst same
        exact ⟨l, by omega, .inl ⟨z, ⟨y, rxy, syz⟩, taken'⟩⟩
      · exact ⟨l, by omega, .inr (Counter.Rises.dropAt_right (r₁.add r₂) drop)⟩
    · exact ⟨k, by omega, .inr (Counter.Rises.dropAt_left r₃
        (Counter.Rises.dropAt_right r₁ drop))⟩
  · exact ⟨j, ij, .inr (Counter.Rises.dropAt_left r₃ (Counter.Rises.dropAt_left r₂ drop))⟩

/-- Once the counter stops, every item given is matched by an item taken. -/
theorem Arrives.late {p : Path α} {q : Path β} {R : α → β → Prop} {d : Counter}
    (h : Arrives p q R d) (stops : d.Stops) :
    ∃ n₀, ∀ i, n₀ ≤ i → ∀ x, p.GivenAt i x → ∃ j, i ≤ j ∧ ∃ y, R x y ∧ q.TakenAt j y := by
  obtain ⟨n₀, hn⟩ := stops
  refine ⟨n₀, fun i le x given => ?_⟩
  obtain ⟨j, ij, taken | drop⟩ := h i x given
  · exact ⟨j, ij, taken⟩
  · exact absurd drop (Counter.Stops.no_drop hn (by omega))

/-- Once the counter stops, a path that arrives unchanged has finite loss. -/
theorem Arrives.finiteLoss {p q : Path α} {d : Counter} (h : Arrives p q Eq d)
    (stops : d.Stops) : (span p q).FiniteLoss := by
  obtain ⟨n₀, hn⟩ := h.late stops
  refine ⟨n₀, fun i le x given => ?_⟩
  obtain ⟨j, ij, y, same, taken⟩ := hn i le x given
  subst same
  exact ⟨j, ij, taken⟩

/-- A counted hop whose counter stops has finite loss. -/
theorem Counted.finiteLoss {p : Path α} {d : Counter} (h : p.Counted d) (stops : d.Stops) :
    p.FiniteLoss :=
  Arrives.finiteLoss h stops

/-! ## Paths built moment by moment -/

/-- The items added at each moment before `n`, in order. -/
def upTo (add : Nat → List α) : Nat → List α
  | 0 => []
  | n + 1 => upTo add n ++ add n

/-- A path from what is given and what is taken at each moment. -/
def ofMoments (give take : Nat → List α) : Path α := ⟨upTo give, upTo take⟩

theorem upTo_drop (add : Nat → List α) (n : Nat) :
    (upTo add (n + 1)).drop (upTo add n).length = add n := by
  simp [upTo]

theorem givenAt_ofMoments {give take : Nat → List α} {i : Nat} {x : α} :
    (ofMoments give take).GivenAt i x ↔ x ∈ give i := by
  unfold GivenAt ofMoments
  simp only [upTo_drop]

theorem takenAt_ofMoments {give take : Nat → List α} {j : Nat} {x : α} :
    (ofMoments give take).TakenAt j x ↔ x ∈ take j := by
  unfold TakenAt ofMoments
  simp only [upTo_drop]

end Path

#print axioms Path.fair_channel
#print axioms Path.Arrives.feed
#print axioms Path.Arrives.finiteLoss
#print axioms Counter.Stops.left

end Machines
