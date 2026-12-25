import Ip.Spec.WireSpec

/-! # IPv4 Identifications drawn from counters, as Linux draws them

What a host that draws each non-atomic datagram's Identification from a
counter keeps true of the datagrams it sent (`Ipv4IdCountedHistory`), and the rule it
gives over them (`Ipv4IdentificationCountedSent`). -/

namespace FictionetSpec.Ip

/-- The non-atomic datagrams of `xs` whose counter is `b`. -/
def ipv4IdDraws (counter : BitVec 32 → BitVec 32 → Nat → Nat) (b : Nat)
    (xs : List (Nat × Nat × Ipv4Datagram)) : Nat :=
  (xs.filter fun e => let h := e.2.2.header
    !(h.df && !h.mf && h.fragmentOffset.toNat == 0) && counter h.src h.dst h.protocol.toNat == b).length

/-- The counter `counter` picks for the datagram `d`, by its source, destination
and protocol. -/
def ipv4IdCounterOf (counter : BitVec 32 → BitVec 32 → Nat → Nat) (d : Ipv4Datagram) : Nat :=
  counter d.header.src d.header.dst d.header.protocol.toNat

/-- `Ipv4IdentificationCounted` read over the datagrams sent, each its own draw, in the order sent. -/
def Ipv4IdentificationCountedSent (counter : BitVec 32 → BitVec 32 → Nat → Nat)
    (sent : List (Nat × Nat × Ipv4Datagram)) : Prop :=
  (∀ t l d, (t, l, d) ∈ sent → 0 < l) ∧
  ∀ (i j t1 t2 l1 l2 : Nat) (d1 d2 : Ipv4Datagram), i < j →
    sent[i]? = some (t1, l1, d1) → sent[j]? = some (t2, l2, d2) →
    ¬ Ipv4Atomic d1 → ¬ Ipv4Atomic d2 → t2 < t1 + l1 → SameIpv4Datagram d1 d2 →
    65535 ≤ ipv4IdDraws counter (ipv4IdCounterOf counter d1) ((sent.drop (i + 1)).take (j - (i + 1)))

/-- The last of the datagrams `ds` that drew its Identification from the
counter `b`: a non-atomic one of that counter. -/
def lastDraw4 (counter : BitVec 32 → BitVec 32 → Nat → Nat) (b : Nat) (ds : List Ipv4Datagram) :
    Option Ipv4Datagram :=
  (ds.filter fun d =>
    !(d.header.df && !d.header.mf && d.header.fragmentOffset.toNat == 0) &&
      ipv4IdCounterOf counter d == b).getLast?

/-- The counter `c`, a pair of the time it is held until and its next
Identification, follows the last datagram that drew from it: it gives the
Identification after that one's, and with none it is as it was made. -/
def Ipv4IdFollows (c : Nat × Nat) : Option Ipv4Datagram → Prop
  | none => c = (0, 0)
  | some d => c.2 % 65536 = (d.header.identification.toNat + 1) % 65536

/-- What a host that draws IPv4 Identifications from counters keeps true at
time `now` of the datagrams it sent (`sent`, each with its time of leaving and
its lifetime, in the order sent). `counters b` is counter `b`'s pair: the time
until which an Identification it gave may still be alive, and the next
Identification it gives. The clock never reaches `cap`. -/
structure Ipv4IdCountedHistory (cap : Nat) (counter : BitVec 32 → BitVec 32 → Nat → Nat) (now : Nat)
    (counters : Nat → Nat × Nat) (sent : List (Nat × Nat × Ipv4Datagram)) : Prop where
  /-- The datagrams sent meet the rule of the counters. -/
  counted : Ipv4IdentificationCountedSent counter sent
  /-- Every datagram sent left by now. -/
  past : ∀ t l d, (t, l, d) ∈ sent → t ≤ now
  /-- The datagrams sent are in the order of their times. -/
  ordered : ∀ (i j t1 t2 l1 l2 : Nat) (d1 d2 : Ipv4Datagram), i < j →
    sent[i]? = some (t1, l1, d1) → sent[j]? = some (t2, l2, d2) → t1 ≤ t2
  /-- For a non-atomic datagram still alive, its counter is held at least until
  its lifetime ends (or the clock reaches `cap`), and the counter's next
  Identification is one past its own, plus one for each later non-atomic
  datagram of the same counter, around 65,536. -/
  covered : ∀ i t l d, sent[i]? = some (t, l, d) → ¬ Ipv4Atomic d → now < t + l →
    min (t + l) cap ≤ (counters (ipv4IdCounterOf counter d)).1 ∧
    (counters (ipv4IdCounterOf counter d)).2 % 65536 =
      (d.header.identification.toNat + 1 +
        ipv4IdDraws counter (ipv4IdCounterOf counter d) (sent.drop (i + 1))) % 65536
  /-- Each counter gave Identifications to the datagrams sent alone, however
  long ago they left (`Ipv4IdFollows`). -/
  follows : ∀ b, Ipv4IdFollows (counters b) (lastDraw4 counter b (sent.map (·.2.2)))

/-- The test `ipv4IdDraws` makes of a datagram is that it is not atomic. -/
theorem not_ipv4Atomic_iff (d : Ipv4Datagram) :
    (!(d.header.df && !d.header.mf && d.header.fragmentOffset.toNat == 0)) = true ↔
      ¬ Ipv4Atomic d := by
  cases hdf : d.header.df <;> cases hmf : d.header.mf <;> simp [Ipv4Atomic, hdf, hmf]

/-- An entry of a list with one more at its end: one of the list, or the new one. -/
theorem getElem?_snoc_cases {α : Type} {s : List α} {x y : α} {i : Nat} (h : (s ++ [x])[i]? = some y) :
    (i < s.length ∧ s[i]? = some y) ∨ (i = s.length ∧ x = y) := by
  by_cases lt : i < s.length
  · exact Or.inl ⟨lt, by rwa [List.getElem?_append_left lt] at h⟩
  · have bound := (List.getElem?_eq_some_iff.mp h).1
    simp only [List.length_append, List.length_singleton] at bound
    have eq : i = s.length := by omega
    subst eq
    right
    simpa using h

theorem ipv4IdDraws_append (counter : BitVec 32 → BitVec 32 → Nat → Nat) (b : Nat)
    (xs ys : List (Nat × Nat × Ipv4Datagram)) :
    ipv4IdDraws counter b (xs ++ ys) = ipv4IdDraws counter b xs + ipv4IdDraws counter b ys := by
  simp only [ipv4IdDraws, List.filter_append, List.length_append]

theorem ipv4IdDraws_atomic {counter : BitVec 32 → BitVec 32 → Nat → Nat} {b t l : Nat}
    {d : Ipv4Datagram} (atomic : Ipv4Atomic d) : ipv4IdDraws counter b [(t, l, d)] = 0 := by
  obtain ⟨df, mf, off⟩ := atomic
  simp [ipv4IdDraws, df, mf, off]

theorem ipv4IdDraws_own {counter : BitVec 32 → BitVec 32 → Nat → Nat} {t l : Nat}
    {d : Ipv4Datagram} (nonAtomic : ¬ Ipv4Atomic d) :
    ipv4IdDraws counter (ipv4IdCounterOf counter d) [(t, l, d)] = 1 := by
  have h := (not_ipv4Atomic_iff d).2 nonAtomic
  simp only [ipv4IdDraws, ipv4IdCounterOf, List.filter_cons, List.filter_nil, h, beq_self_eq_true,
    Bool.and_self, ↓reduceIte, List.length_singleton]

theorem ipv4IdDraws_other {counter : BitVec 32 → BitVec 32 → Nat → Nat} {b t l : Nat}
    {d : Ipv4Datagram} (other : ipv4IdCounterOf counter d ≠ b) :
    ipv4IdDraws counter b [(t, l, d)] = 0 := by
  simp only [ipv4IdCounterOf] at other
  simp [ipv4IdDraws, other]

theorem lastDraw4_atomic {counter : BitVec 32 → BitVec 32 → Nat → Nat} {b : Nat}
    {ds : List Ipv4Datagram} {x : Nat × Nat × Ipv4Datagram} (atomic : Ipv4Atomic x.2.2) :
    lastDraw4 counter b (ds ++ [x].map (·.2.2)) = lastDraw4 counter b ds := by
  obtain ⟨df, mf, off⟩ := atomic
  simp [lastDraw4, List.filter_append, df, mf, off]

theorem lastDraw4_own {counter : BitVec 32 → BitVec 32 → Nat → Nat} {ds : List Ipv4Datagram}
    {t l : Nat} {d : Ipv4Datagram} (nonAtomic : ¬ Ipv4Atomic d) :
    lastDraw4 counter (ipv4IdCounterOf counter d) (ds ++ [(t, l, d)].map (·.2.2)) = some d := by
  have h := (not_ipv4Atomic_iff d).2 nonAtomic
  simp only [lastDraw4, List.map_cons, List.map_nil, List.filter_append, List.filter_cons,
    List.filter_nil, h, beq_self_eq_true, Bool.and_self, ↓reduceIte, List.getLast?_append,
    List.getLast?_singleton, Option.some_or]

theorem lastDraw4_other {counter : BitVec 32 → BitVec 32 → Nat → Nat} {b : Nat}
    {ds : List Ipv4Datagram} {t l : Nat} {d : Ipv4Datagram} (other : ipv4IdCounterOf counter d ≠ b) :
    lastDraw4 counter b (ds ++ [(t, l, d)].map (·.2.2)) = lastDraw4 counter b ds := by
  simp [lastDraw4, List.filter_append, other]

private theorem between_snoc {α : Type} {s : List α} {x : α} {i j : Nat} (hj : j ≤ s.length) :
    ((s ++ [x]).drop (i + 1)).take (j - (i + 1)) = (s.drop (i + 1)).take (j - (i + 1)) := by
  by_cases hi : i + 1 ≤ s.length
  · rw [List.drop_append_of_le_length hi, List.take_append_of_le_length (by simp; omega)]
  · have zero : j - (i + 1) = 0 := by omega
    simp [zero]

private theorem between_last {α : Type} {s : List α} {x : α} {i : Nat} :
    ((s ++ [x]).drop (i + 1)).take (s.length - (i + 1)) = s.drop (i + 1) := by
  rw [between_snoc (Nat.le_refl _), List.take_of_length_le (by simp)]

namespace Ipv4IdCountedHistory

variable {cap now : Nat} {counter : BitVec 32 → BitVec 32 → Nat → Nat} {counters : Nat → Nat × Nat}
  {sent : List (Nat × Nat × Ipv4Datagram)}

theorem empty (made : ∀ b, counters b = (0, 0)) : Ipv4IdCountedHistory cap counter now counters [] where
  counted := ⟨by simp, by simp⟩
  past := by simp
  ordered := by simp
  covered := by simp
  follows := made

/-- The clock advances. -/
theorem advance (h : Ipv4IdCountedHistory cap counter now counters sent) {later : Nat} (le : now ≤ later) :
    Ipv4IdCountedHistory cap counter later counters sent where
  counted := h.counted
  past t l d m := Nat.le_trans (h.past t l d m) le
  ordered := h.ordered
  covered i t l d e nonAtomic live := h.covered i t l d e nonAtomic (by omega)
  follows := h.follows

private theorem counted_snoc (h : Ipv4IdCountedHistory cap counter now counters sent) {life : Nat}
    (alive : 0 < life) {d : Ipv4Datagram}
    (last : ∀ i t1 l1 d1, sent[i]? = some (t1, l1, d1) → ¬ Ipv4Atomic d1 → ¬ Ipv4Atomic d →
      now < t1 + l1 → SameIpv4Datagram d1 d →
      65535 ≤ ipv4IdDraws counter (ipv4IdCounterOf counter d1) (sent.drop (i + 1))) :
    Ipv4IdentificationCountedSent counter (sent ++ [(now, life, d)]) := by
  refine ⟨fun t l e m => ?_, fun i j t1 t2 l1 l2 d1 d2 lt hi hj na1 na2 live same => ?_⟩
  · simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at m
    rcases m with m | ⟨-, rfl, -⟩
    · exact h.counted.1 t l e m
    · exact alive
  · rcases getElem?_snoc_cases hj with ⟨jl, hj⟩ | ⟨rfl, hx⟩
    · rcases getElem?_snoc_cases hi with ⟨_, hi⟩ | ⟨rfl, _⟩
      · rw [between_snoc (Nat.le_of_lt jl)]
        exact h.counted.2 i j t1 t2 l1 l2 d1 d2 lt hi hj na1 na2 live same
      · omega
    · rcases getElem?_snoc_cases hi with ⟨_, hi⟩ | ⟨rfl, _⟩
      · obtain ⟨rfl, rfl, rfl⟩ := hx
        rw [between_last]
        exact last i t1 l1 d1 hi na1 na2 live same
      · omega

private theorem past_snoc (h : Ipv4IdCountedHistory cap counter now counters sent) {life : Nat}
    {d : Ipv4Datagram} : ∀ t l e, (t, l, e) ∈ sent ++ [(now, life, d)] → t ≤ now := by
  intro t l e m
  simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at m
  rcases m with m | ⟨rfl, -, -⟩
  · exact h.past _ _ _ m
  · exact Nat.le_refl _

private theorem ordered_snoc (h : Ipv4IdCountedHistory cap counter now counters sent) {life : Nat}
    {d : Ipv4Datagram} : ∀ (i j t1 t2 l1 l2 : Nat) (d1 d2 : Ipv4Datagram), i < j →
      (sent ++ [(now, life, d)])[i]? = some (t1, l1, d1) →
      (sent ++ [(now, life, d)])[j]? = some (t2, l2, d2) → t1 ≤ t2 := by
  intro i j t1 t2 l1 l2 d1 d2 lt hi hj
  rcases getElem?_snoc_cases hj with ⟨_, hj⟩ | ⟨rfl, hx⟩
  · rcases getElem?_snoc_cases hi with ⟨_, hi⟩ | ⟨rfl, _⟩
    · exact h.ordered i j _ _ _ _ _ _ lt hi hj
    · omega
  · rcases getElem?_snoc_cases hi with ⟨_, hi⟩ | ⟨rfl, _⟩
    · obtain ⟨rfl, -, -⟩ := hx
      exact h.past _ _ _ (List.mem_of_getElem? hi)
    · omega

/-- An atomic datagram is sent: it draws nothing. -/
theorem append_atomic (h : Ipv4IdCountedHistory cap counter now counters sent) {life : Nat}
    (alive : 0 < life) {d : Ipv4Datagram} (atomic : Ipv4Atomic d) :
    Ipv4IdCountedHistory cap counter now counters (sent ++ [(now, life, d)]) where
  counted := counted_snoc h alive fun _ _ _ _ _ _ nonAtomic => absurd atomic nonAtomic
  past := past_snoc h
  ordered := ordered_snoc h
  covered i t l e hi nonAtomic live := by
    rcases getElem?_snoc_cases hi with ⟨il, hi⟩ | ⟨rfl, hx⟩
    · rw [List.drop_append_of_le_length (by omega), ipv4IdDraws_append, ipv4IdDraws_atomic atomic,
        Nat.add_zero]
      exact h.covered i t l e hi nonAtomic live
    · obtain ⟨-, -, rfl⟩ := hx
      exact absurd atomic nonAtomic
  follows b := by
    rw [List.map_append, lastDraw4_atomic atomic]
    exact h.follows b

/-- A non-atomic datagram `d` is sent with its Identification drawn from its
counter: the counter's next one while the counter is held (`fresh`), and the
counter then gives the one after it (`written`), held at least as long as
before (`keeps`) and for `d`'s lifetime (`lasts`). The other counters stay. -/
theorem issue (h : Ipv4IdCountedHistory cap counter now counters sent) (early : now < cap)
    {d : Ipv4Datagram} {life : Nat} {next : Nat → Nat × Nat} (alive : 0 < life)
    (nonAtomic : ¬ Ipv4Atomic d)
    (fresh : now < (counters (ipv4IdCounterOf counter d)).1 →
      d.header.identification.toNat = (counters (ipv4IdCounterOf counter d)).2 % 65536)
    (written : (next (ipv4IdCounterOf counter d)).2 % 65536 = (d.header.identification.toNat + 1) % 65536)
    (lasts : min (now + life) cap ≤ (next (ipv4IdCounterOf counter d)).1)
    (keeps : (counters (ipv4IdCounterOf counter d)).1 ≤ (next (ipv4IdCounterOf counter d)).1)
    (other : ∀ b, b ≠ ipv4IdCounterOf counter d → next b = counters b) :
    Ipv4IdCountedHistory cap counter now next (sent ++ [(now, life, d)]) where
  counted := by
    refine counted_snoc h alive fun i t1 l1 d1 hi na1 _ live same => ?_
    have key : ipv4IdCounterOf counter d1 = ipv4IdCounterOf counter d := by
      simp only [ipv4IdCounterOf, same.1, same.2.1, same.2.2.1]
    obtain ⟨held, cyc⟩ := h.covered i t1 l1 d1 hi na1 live
    rw [key] at held cyc ⊢
    have id := fresh (by omega)
    rw [same.2.2.2] at cyc
    have bound := d.header.identification.isLt
    omega
  past := past_snoc h
  ordered := ordered_snoc h
  covered i t l e hi na live := by
    rcases getElem?_snoc_cases hi with ⟨il, hi⟩ | ⟨rfl, hx⟩
    · rw [List.drop_append_of_le_length (by omega), ipv4IdDraws_append]
      obtain ⟨held, cyc⟩ := h.covered i t l e hi na live
      by_cases key : ipv4IdCounterOf counter e = ipv4IdCounterOf counter d
      · rw [key] at held cyc ⊢
        rw [ipv4IdDraws_own nonAtomic]
        have id := fresh (by omega)
        exact ⟨by omega, by omega⟩
      · rw [ipv4IdDraws_other (Ne.symm key), other _ key, Nat.add_zero]
        exact ⟨held, cyc⟩
    · obtain ⟨rfl, rfl, rfl⟩ := hx
      rw [List.drop_eq_nil_of_le (by simp)]
      simp only [ipv4IdDraws, List.filter_nil, List.length_nil, Nat.add_zero]
      exact ⟨lasts, written⟩
  follows b := by
    rw [List.map_append]
    by_cases key : ipv4IdCounterOf counter d = b
    · subst key
      rw [lastDraw4_own nonAtomic]
      exact written
    · rw [lastDraw4_other key, other b (Ne.symm key)]
      exact h.follows b

end Ipv4IdCountedHistory
end FictionetSpec.Ip
