import Ip.Spec.Identification4
import Ip.Spec.WireSpec

/-! # IPv4 Identifications drawn from counters, as Linux draws them

What a host that draws each non-atomic datagram's Identification from a counter keeps true of its draws
(`Ipv4IdCountedDraws`): the rule `Ipv4IdentificationCounted`, and what a counter owes to the datagrams that are
still alive. A datagram draws when it is written. It may leave at once, or wait and leave later, or never leave. So
the history has three parts, as in `Whole.Draws4`: every datagram drawn, the places of those that wait, and those
that left, each with its place. It changes in three ways: a datagram draws and waits (`owe`), one that waits leaves
(`leave`), and some that wait are forgotten (`forget`). One that is sent at once draws and leaves (`send`). -/

namespace FictionetSpec.Ip

/-- The non-atomic datagrams of `ds` whose counter is `b`. -/
def ipv4IdDraws (counter : BitVec 32 → BitVec 32 → Nat → Nat) (b : Nat) (ds : List Ipv4Datagram) : Nat :=
  (ds.filter fun d => let h := d.header
    !(h.df && !h.mf && h.fragmentOffset.toNat == 0) && counter h.src h.dst h.protocol.toNat == b).length

/-- The counter `counter` picks for the datagram `d`, by its source, destination
and protocol. -/
def ipv4IdCounterOf (counter : BitVec 32 → BitVec 32 → Nat → Nat) (d : Ipv4Datagram) : Nat :=
  counter d.header.src d.header.dst d.header.protocol.toNat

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

/-- The datagram drawn at the place `p` waits, or left and may be alive at `now`. -/
def Ipv4IdAlive (now : Nat) (waiting : List (Option Nat)) (sent : List (Nat × Nat × Nat)) (p : Nat) : Prop :=
  some p ∈ waiting ∨ ∃ t l, (t, l, p) ∈ sent ∧ now < t + l

/-- What a host that draws IPv4 Identifications from counters keeps true at time `now`. `drawn` is every datagram
that drew one, in order; `waiting` has the places among them of those that wait to leave; `sent` has those that left,
each with its time of leaving, its lifetime and its place. `counters b` is counter `b`'s pair: a time until which it is
held, 0 before it is used, and the next Identification it gives. `left` is a time until which all of them are held. The
clock never reaches `cap`. -/
structure Ipv4IdCountedDraws (cap : Nat) (counter : BitVec 32 → BitVec 32 → Nat → Nat) (now : Nat)
    (counters : Nat → Nat × Nat) (left : Nat) (drawn : List Ipv4Datagram) (waiting : List (Option Nat))
    (sent : List (Nat × Nat × Nat)) : Prop where
  /-- The datagrams that left meet the rule of the counters. -/
  counted : Ipv4IdentificationCounted counter drawn sent
  /-- Every datagram that left was drawn, and left by now. -/
  past : ∀ t l p, (t, l, p) ∈ sent → t ≤ now ∧ p < drawn.length
  /-- Every datagram that waits was drawn, and has not left. -/
  waits : ∀ p, some p ∈ waiting → p < drawn.length ∧ ∀ t l, (t, l, p) ∉ sent
  /-- No place waits twice. -/
  once : (waiting.filterMap id).Nodup
  /-- A counter that gave an Identification is a used one. -/
  used : ∀ d ∈ drawn, ¬ Ipv4Atomic d → (counters (ipv4IdCounterOf counter d)).1 ≠ 0
  /-- The next Identification of the counter of a datagram that waits or may be alive is one past the datagram's own,
  plus one for each later draw from that counter, around 65,536. -/
  next : ∀ p d, drawn[p]? = some d → ¬ Ipv4Atomic d → Ipv4IdAlive now waiting sent p →
    (counters (ipv4IdCounterOf counter d)).2 % 65536 = (d.header.identification.toNat + 1 +
      ipv4IdDraws counter (ipv4IdCounterOf counter d) (drawn.drop (p + 1))) % 65536
  /-- The counter of a datagram that left is held until the datagram's lifetime ends, or the clock reaches `cap`. -/
  held : ∀ t l p d, (t, l, p) ∈ sent → drawn[p]? = some d → ¬ Ipv4Atomic d → now < t + l →
    min (t + l) cap ≤ max (counters (ipv4IdCounterOf counter d)).1 left
  /-- Each counter gave Identifications to the datagrams drawn alone, however long ago (`Ipv4IdFollows`). -/
  follows : ∀ b, Ipv4IdFollows (counters b) (lastDraw4 counter b drawn)

/-- The counters `after` are those `before` once the datagram `d` drew its Identification at `now`. An atomic one drew
none. Another has its counter's next one if the counter was used and is held, or if messages wait to leave (`waits`);
the counter then gives the one after it, and is held for no less than before. The other counters stay. -/
structure Ipv4IdDrawn (counter : BitVec 32 → BitVec 32 → Nat → Nat) (now left : Nat) (waits : Prop)
    (before after : Nat → Nat × Nat) (d : Ipv4Datagram) : Prop where
  atomic : Ipv4Atomic d → after = before
  given : ¬ Ipv4Atomic d → (before (ipv4IdCounterOf counter d)).1 ≠ 0 →
    (waits ∨ now < (before (ipv4IdCounterOf counter d)).1 ∨ now < left) →
    d.header.identification.toNat = (before (ipv4IdCounterOf counter d)).2 % 65536
  written : ¬ Ipv4Atomic d →
    (after (ipv4IdCounterOf counter d)).2 % 65536 = (d.header.identification.toNat + 1) % 65536
  used : ¬ Ipv4Atomic d → (after (ipv4IdCounterOf counter d)).1 ≠ 0
  keeps : ∀ b, (before b).1 ≤ (after b).1
  other : ¬ Ipv4Atomic d → ∀ b, b ≠ ipv4IdCounterOf counter d → after b = before b

/-- An atomic datagram draws from no counter. -/
theorem Ipv4IdDrawn.of_atomic {counter : BitVec 32 → BitVec 32 → Nat → Nat} {now left : Nat} {waits : Prop}
    {counters : Nat → Nat × Nat} {d : Ipv4Datagram} (atomic : Ipv4Atomic d) :
    Ipv4IdDrawn counter now left waits counters counters d where
  atomic _ := rfl
  given drawn := absurd atomic drawn
  written drawn := absurd atomic drawn
  used drawn := absurd atomic drawn
  keeps _ := le_rfl
  other drawn := absurd atomic drawn

/-- The test `ipv4IdDraws` makes of a datagram is that it is not atomic. -/
theorem not_ipv4Atomic_iff (d : Ipv4Datagram) :
    (!(d.header.df && !d.header.mf && d.header.fragmentOffset.toNat == 0)) = true ↔
      ¬ Ipv4Atomic d := by
  cases hdf : d.header.df <;> cases hmf : d.header.mf <;> simp [Ipv4Atomic, hdf, hmf]

section Draws

variable {counter : BitVec 32 → BitVec 32 → Nat → Nat} {b : Nat} {ds : List Ipv4Datagram} {d : Ipv4Datagram}

theorem ipv4IdDraws_append (xs ys : List Ipv4Datagram) :
    ipv4IdDraws counter b (xs ++ ys) = ipv4IdDraws counter b xs + ipv4IdDraws counter b ys := by
  simp only [ipv4IdDraws, List.filter_append, List.length_append]

theorem ipv4IdDraws_atomic (atomic : Ipv4Atomic d) : ipv4IdDraws counter b [d] = 0 := by
  obtain ⟨df, mf, off⟩ := atomic
  simp [ipv4IdDraws, df, mf, off]

theorem ipv4IdDraws_own (nonAtomic : ¬ Ipv4Atomic d) : ipv4IdDraws counter (ipv4IdCounterOf counter d) [d] = 1 := by
  have h := (not_ipv4Atomic_iff d).2 nonAtomic
  simp only [ipv4IdDraws, ipv4IdCounterOf, List.filter_cons, List.filter_nil, h, beq_self_eq_true,
    Bool.and_self, ↓reduceIte, List.length_singleton]

theorem ipv4IdDraws_other (other : ipv4IdCounterOf counter d ≠ b) : ipv4IdDraws counter b [d] = 0 := by
  simp only [ipv4IdCounterOf] at other
  simp [ipv4IdDraws, other]

theorem lastDraw4_atomic (atomic : Ipv4Atomic d) : lastDraw4 counter b (ds ++ [d]) = lastDraw4 counter b ds := by
  obtain ⟨df, mf, off⟩ := atomic
  simp [lastDraw4, List.filter_append, df, mf, off]

theorem lastDraw4_own (nonAtomic : ¬ Ipv4Atomic d) :
    lastDraw4 counter (ipv4IdCounterOf counter d) (ds ++ [d]) = some d := by
  have h := (not_ipv4Atomic_iff d).2 nonAtomic
  simp only [lastDraw4, List.filter_append, List.filter_cons,
    List.filter_nil, h, beq_self_eq_true, Bool.and_self, ↓reduceIte, List.getLast?_append,
    List.getLast?_singleton, Option.some_or]

theorem lastDraw4_other (other : ipv4IdCounterOf counter d ≠ b) :
    lastDraw4 counter b (ds ++ [d]) = lastDraw4 counter b ds := by
  simp [lastDraw4, List.filter_append, other]

end Draws

/-- An entry of a list with one more at its end: one of the list, or the new one. -/
theorem getElem?_snoc_cases {α : Type} {s : List α} {x y : α} {i : Nat} (h : (s ++ [x])[i]? = some y) :
    (i < s.length ∧ s[i]? = some y) ∨ (i = s.length ∧ x = y) := by
  by_cases lt : i < s.length
  · exact .inl ⟨lt, by rwa [List.getElem?_append_left lt] at h⟩
  · have bound := (List.getElem?_eq_some_iff.mp h).1
    simp only [List.length_append, List.length_singleton] at bound
    obtain rfl : i = s.length := by omega
    exact .inr (by simpa using h)

/-- The rule reads the draws up to the last one that left: more draws do not change it. -/
theorem Ipv4IdentificationCounted.more {counter : BitVec 32 → BitVec 32 → Nat → Nat} {drawn : List Ipv4Datagram}
    {sent : List (Nat × Nat × Nat)} (h : Ipv4IdentificationCounted counter drawn sent)
    (inside : ∀ t l p, (t, l, p) ∈ sent → p < drawn.length) (d : Ipv4Datagram) :
    Ipv4IdentificationCounted counter (drawn ++ [d]) sent := by
  refine ⟨h.1, fun i j t1 t2 l1 l2 p1 p2 d1 d2 ne hi hj hd1 hd2 na1 na2 early live same => ?_⟩
  have in1 := inside _ _ _ (List.mem_of_getElem? hi)
  have in2 := inside _ _ _ (List.mem_of_getElem? hj)
  rw [List.getElem?_append_left in1] at hd1
  rw [List.getElem?_append_left in2] at hd2
  have c := h.2 i j t1 t2 l1 l2 p1 p2 d1 d2 ne hi hj hd1 hd2 na1 na2 early live same
  dsimp only at c ⊢
  rwa [List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp only [List.length_drop]; omega)]

namespace Ipv4IdCountedDraws

variable {cap now left : Nat} {counter : BitVec 32 → BitVec 32 → Nat → Nat} {counters : Nat → Nat × Nat}
  {drawn : List Ipv4Datagram} {waiting : List (Option Nat)} {sent : List (Nat × Nat × Nat)}

/-- A host that drew nothing. -/
theorem empty (made : ∀ b, counters b = (0, 0)) : Ipv4IdCountedDraws cap counter now counters left [] [] [] where
  counted := ⟨by simp, by simp⟩
  past := by simp
  waits := by simp
  once := by simp
  used := by simp
  next := by simp
  held := by simp
  follows := made

/-- The clock advances. -/
theorem advance (h : Ipv4IdCountedDraws cap counter now counters left drawn waiting sent) {later : Nat}
    (le : now ≤ later) : Ipv4IdCountedDraws cap counter later counters left drawn waiting sent :=
  { h with
    past := fun t l p m => ⟨(h.past t l p m).1.trans le, (h.past t l p m).2⟩
    next := fun p d at_ na alive => h.next p d at_ na (alive.imp_right fun ⟨t, l, m, live⟩ => ⟨t, l, m, by omega⟩)
    held := fun t l p d m at_ na live => h.held t l p d m at_ na (by omega) }

/-- Some of the datagrams that wait are forgotten: they never leave. -/
theorem forget (h : Ipv4IdCountedDraws cap counter now counters left drawn waiting sent) {kept : List (Option Nat)}
    (sub : kept.Sublist waiting) : Ipv4IdCountedDraws cap counter now counters left drawn kept sent :=
  { h with
    waits := fun p m => h.waits p (sub.subset m)
    once := h.once.sublist (sub.filterMap _)
    next := fun p d at_ na alive => h.next p d at_ na (alive.imp_left fun m => sub.subset m) }

/-- All the counters are held for longer. -/
theorem hold (h : Ipv4IdCountedDraws cap counter now counters left drawn waiting sent) {later : Nat}
    (more : left ≤ later) : Ipv4IdCountedDraws cap counter now counters later drawn waiting sent :=
  { h with held := fun t l p d m at_ na live => (h.held t l p d m at_ na live).trans (max_le_max_left _ more) }

/-- A message that draws nothing waits. -/
theorem oweNone (h : Ipv4IdCountedDraws cap counter now counters left drawn waiting sent) :
    Ipv4IdCountedDraws cap counter now counters left drawn (waiting ++ [none]) sent :=
  { h with
    waits := fun p m => h.waits p (by simpa using m)
    once := by simpa using h.once
    next := fun p d at_ na alive => h.next p d at_ na (alive.imp_left fun m => by simpa using m) }

/-- A counter that gave an Identification to a datagram that waits or may be alive gives its next one. -/
private theorem given (h : Ipv4IdCountedDraws cap counter now counters left drawn waiting sent) (early : now < cap)
    {waits : Prop} (queued : ∀ p, some p ∈ waiting → waits) {after : Nat → Nat × Nat} {d e : Ipv4Datagram}
    (draw : Ipv4IdDrawn counter now left waits counters after d) (nonAtomic : ¬ Ipv4Atomic d) {p : Nat}
    (at_ : drawn[p]? = some e) (na : ¬ Ipv4Atomic e)
    (alive : Ipv4IdAlive now waiting sent p) (same : ipv4IdCounterOf counter e = ipv4IdCounterOf counter d) :
    d.header.identification.toNat = (counters (ipv4IdCounterOf counter d)).2 % 65536 := by
  refine draw.given nonAtomic (same ▸ h.used e (List.mem_of_getElem? at_) na) ?_
  rcases alive with waits | ⟨t, l, m, live⟩
  · exact .inl (queued p waits)
  · have held := h.held t l p e m at_ na live
    rw [same] at held
    omega

/-- The datagram `d` draws its Identification, if it is not atomic, and waits. -/
theorem owe (h : Ipv4IdCountedDraws cap counter now counters left drawn waiting sent) {waits : Prop}
    (queued : ∀ p, some p ∈ waiting → waits) {after : Nat → Nat × Nat} {d : Ipv4Datagram}
    (early : ¬ Ipv4Atomic d → now < cap) (draw : Ipv4IdDrawn counter now left waits counters after d) :
    Ipv4IdCountedDraws cap counter now after left (drawn ++ [d]) (waiting ++ [some drawn.length]) sent where
  counted := h.counted.more (fun t l p m => (h.past t l p m).2) d
  past t l p m := ⟨(h.past t l p m).1, by have := (h.past t l p m).2; simp; omega⟩
  waits p m := by
    rcases List.mem_append.1 m with m | m
    · exact ⟨by have := (h.waits p m).1; simp; omega, (h.waits p m).2⟩
    · obtain rfl : p = drawn.length := by simpa using m
      exact ⟨by simp, fun t l m => absurd (h.past t l _ m).2 (Nat.lt_irrefl _)⟩
  once := by
    rw [List.filterMap_append]
    refine List.nodup_append.2 ⟨h.once, by simp, fun p m q n same => ?_⟩
    obtain rfl : q = drawn.length := by simpa using n
    exact absurd (h.waits p (by simpa using m)).1 (by omega)
  used e m na := by
    rcases List.mem_append.1 m with m | m
    · exact fun zero => h.used e m na (Nat.le_zero.1 (zero ▸ draw.keeps _))
    · obtain rfl := List.mem_singleton.1 m
      exact draw.used na
  next p e at_ na alive := by
    rcases getElem?_snoc_cases at_ with ⟨inside, at_⟩ | ⟨rfl, rfl⟩
    · have alive : Ipv4IdAlive now waiting sent p :=
        alive.imp_left fun m => (List.mem_append.1 m).elim id fun m => absurd (by simpa using m) (Nat.ne_of_lt inside)
      have was := h.next p e at_ na alive
      rw [List.drop_append_of_le_length (i := p + 1) inside, ipv4IdDraws_append]
      by_cases atomic : Ipv4Atomic d
      · rw [draw.atomic atomic, ipv4IdDraws_atomic atomic]
        exact was
      by_cases same : ipv4IdCounterOf counter e = ipv4IdCounterOf counter d
      · have id_ := h.given (early atomic) queued draw atomic at_ na alive same
        have written := draw.written atomic
        rw [same] at was ⊢
        rw [ipv4IdDraws_own atomic]
        omega
      · rw [draw.other atomic _ same, ipv4IdDraws_other (Ne.symm same)]
        exact was
    · rw [List.drop_eq_nil_of_le (by simp)]
      exact draw.written na
  held t l p e m at_ na live := by
    rw [List.getElem?_append_left (h.past t l p m).2] at at_
    exact (h.held t l p e m at_ na live).trans (max_le_max_right _ (draw.keeps _))
  follows b := by
    by_cases atomic : Ipv4Atomic d
    · rw [draw.atomic atomic, lastDraw4_atomic atomic]
      exact h.follows b
    by_cases same : ipv4IdCounterOf counter d = b
    · subst same
      rw [lastDraw4_own atomic]
      exact draw.written atomic
    · rw [draw.other atomic b (Ne.symm same), lastDraw4_other same]
      exact h.follows b

/-- Two datagrams with one identity that wait or may be alive are a round of their counter apart. -/
private theorem apart (h : Ipv4IdCountedDraws cap counter now counters left drawn waiting sent) {p q : Nat}
    (lt : p < q) {d e : Ipv4Datagram} (atP : drawn[p]? = some d) (atQ : drawn[q]? = some e) (na : ¬ Ipv4Atomic d)
    (na' : ¬ Ipv4Atomic e) (aliveP : Ipv4IdAlive now waiting sent p) (aliveQ : Ipv4IdAlive now waiting sent q)
    (same : SameIpv4Datagram d e) :
    65535 ≤ ipv4IdDraws counter (ipv4IdCounterOf counter d) ((drawn.drop (p + 1)).take (q - (p + 1))) := by
  have key : ipv4IdCounterOf counter e = ipv4IdCounterOf counter d := by
    simp only [ipv4IdCounterOf, same.1, same.2.1, same.2.2.1]
  have nextP := h.next p d atP na aliveP
  have nextQ := h.next q e atQ na' aliveQ
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.1 atQ
  have split : drawn.drop (p + 1) = (drawn.drop (p + 1)).take (q - (p + 1)) ++ [drawn[q]] ++ drawn.drop (q + 1) := by
    rw [List.append_assoc, List.singleton_append, List.getElem_cons_drop]
    conv_lhs => rw [← List.take_append_drop (q - (p + 1)) (drawn.drop (p + 1)), List.drop_drop]
    rw [show p + 1 + (q - (p + 1)) = q by omega]
  rw [split, ipv4IdDraws_append, ipv4IdDraws_append, ← key, ipv4IdDraws_own na', key] at nextP
  rw [key, ← same.2.2.2] at nextQ
  omega

/-- A datagram that waits leaves now, for the lifetime `life`. Its counter is held as long, by its own time or by the
time `later` that holds them all. -/
theorem leave {before after : List (Option Nat)} {p : Nat}
    (h : Ipv4IdCountedDraws cap counter now counters left drawn (before ++ some p :: after) sent) {life later : Nat}
    (alive : 0 < life) (keeps : left ≤ later)
    (held : ∀ d, drawn[p]? = some d → ¬ Ipv4Atomic d →
      min (now + life) cap ≤ max (counters (ipv4IdCounterOf counter d)).1 later) :
    Ipv4IdCountedDraws cap counter now counters later drawn (before ++ after) (sent ++ [(now, life, p)]) := by
  have waited : some p ∈ before ++ some p :: after := by simp
  have old := h.waits p waited
  have unlike : ∀ q, some q ∈ before ++ after → q ≠ p := by
    rintro q m rfl
    have once := h.once
    simp only [List.filterMap_append, List.filterMap_cons_some (rfl : id (some q) = some q)] at once
    have := (List.nodup_cons.1 (List.perm_middle.nodup_iff.1 once)).1
    exact this (by simpa using m)
  have sub : (before ++ after).Sublist (before ++ some p :: after) :=
    (List.Sublist.refl _).append (List.sublist_cons_self _ _)
  have was : ∀ {q}, Ipv4IdAlive now (before ++ after) (sent ++ [(now, life, p)]) q →
      Ipv4IdAlive now (before ++ some p :: after) sent q := by
    rintro q (m | ⟨t, l, m, live⟩)
    · exact .inl (sub.subset m)
    · rcases List.mem_append.1 m with m | m
      · exact .inr ⟨t, l, m, live⟩
      · obtain ⟨-, -, rfl⟩ : t = now ∧ l = life ∧ q = p := by simpa using m
        exact .inl waited
  refine { h with counted := ⟨fun t l q m => ?_, ?_⟩, past := fun t l q m => ?_, waits := fun q m => ?_, once := ?_,
                  next := fun q d at_ na live => h.next q d at_ na (was live), held := fun t l q d m at_ na live => ?_ }
  · rcases List.mem_append.1 m with m | m
    · exact h.counted.1 t l q m
    · obtain ⟨-, rfl, -⟩ : t = now ∧ l = life ∧ q = p := by simpa using m
      exact alive
  · intro i j t1 t2 l1 l2 p1 p2 d1 d2 ne hi hj at1 at2 na1 na2 early live same
    have far : ∀ {t l}, (t, l, p1) ∈ sent ++ [(now, life, p)] → now < t + l →
        ∀ {t' l'}, (t', l', p2) ∈ sent ++ [(now, life, p)] → now < t' + l' → p1 ≠ p2 →
        65535 ≤ ipv4IdDraws counter (ipv4IdCounterOf counter d1)
          ((drawn.drop (min p1 p2 + 1)).take (max p1 p2 - (min p1 p2 + 1))) := by
      intro t l m1 live1 t' l' m2 live2 differ
      have alive1 := was (.inr ⟨t, l, m1, live1⟩)
      have alive2 := was (.inr ⟨t', l', m2, live2⟩)
      rcases Nat.lt_or_gt_of_ne differ with lt | gt
      · rw [Nat.min_eq_left lt.le, Nat.max_eq_right lt.le]
        exact h.apart lt at1 at2 na1 na2 alive1 alive2 same
      · rw [Nat.min_eq_right gt.le, Nat.max_eq_left gt.le]
        have back : SameIpv4Datagram d2 d1 := ⟨same.1.symm, same.2.1.symm, same.2.2.1.symm, same.2.2.2.symm⟩
        have key : ipv4IdCounterOf counter d1 = ipv4IdCounterOf counter d2 := by
          simp only [ipv4IdCounterOf, same.1, same.2.1, same.2.2.1]
        exact key ▸ h.apart gt at2 at1 na2 na1 alive2 alive1 back
    have m1 := List.mem_of_getElem? hi
    have m2 := List.mem_of_getElem? hj
    rcases getElem?_snoc_cases hi with ⟨_, hi⟩ | ⟨rfl, hx⟩ <;> rcases getElem?_snoc_cases hj with ⟨_, hj⟩ | ⟨rfl, hy⟩
    · exact h.counted.2 i j t1 t2 l1 l2 p1 p2 d1 d2 ne hi hj at1 at2 na1 na2 early live same
    · obtain ⟨rfl, rfl, rfl⟩ := hy
      exact far m1 live m2 (by omega) fun eq => old.2 _ _ (eq ▸ List.mem_of_getElem? hi)
    · obtain ⟨rfl, rfl, rfl⟩ := hx
      have m := List.mem_of_getElem? hj
      have positive := h.counted.1 _ _ _ m
      exact far m1 (by omega) m2 (by omega) fun eq => old.2 _ _ (eq ▸ m)
    · exact absurd rfl ne
  · rcases List.mem_append.1 m with m | m
    · exact h.past t l q m
    · obtain ⟨rfl, -, rfl⟩ : t = now ∧ l = life ∧ q = p := by simpa using m
      exact ⟨le_rfl, old.1⟩
  · refine ⟨(h.waits q (sub.subset m)).1, fun t l n => ?_⟩
    rcases List.mem_append.1 n with n | n
    · exact (h.waits q (sub.subset m)).2 t l n
    · exact unlike q m (by simpa using n : t = now ∧ l = life ∧ q = p).2.2
  · exact h.once.sublist (sub.filterMap _)
  · rcases List.mem_append.1 m with m | m
    · exact (h.held t l q d m at_ na live).trans (max_le_max_left _ keeps)
    · obtain ⟨rfl, rfl, rfl⟩ : t = now ∧ l = life ∧ q = p := by simpa using m
      exact held d at_ na

/-- The datagram `d` draws its Identification, if it is not atomic, and leaves at once. -/
theorem send (h : Ipv4IdCountedDraws cap counter now counters left drawn waiting sent) {waits : Prop}
    (queued : ∀ p, some p ∈ waiting → waits) {after : Nat → Nat × Nat} {d : Ipv4Datagram}
    (early : ¬ Ipv4Atomic d → now < cap) (draw : Ipv4IdDrawn counter now left waits counters after d) {life : Nat}
    (alive : 0 < life)
    (held : ¬ Ipv4Atomic d → min (now + life) cap ≤ (after (ipv4IdCounterOf counter d)).1) :
    Ipv4IdCountedDraws cap counter now after left (drawn ++ [d]) waiting (sent ++ [(now, life, drawn.length)]) := by
  have owed := h.owe queued early draw
  have gone := owed.leave (after := []) alive le_rfl fun e at_ na => by
    obtain rfl : d = e := by simpa using at_
    exact (held na).trans (le_max_left _ _)
  rwa [List.append_nil] at gone

end Ipv4IdCountedDraws
end FictionetSpec.Ip
