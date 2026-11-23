import UdpEphemeralSpec

/-!
# The ephemeral port rules, proved about themselves

Properties of the rules in `UdpEphemeralSpec`, from the rules alone.

* Every algorithm stays in the range and tries `num_ephemeral` ports
  (`candidates_length`, `candidates_in_range`). So a port a selection gives is
  in the range and gives unique five-tuples (`selects_some`), and ERROR comes
  only when some port of the range is refused for a reason RFC 6056 2.2 gives
  (`selects_none`).
* The traditional algorithm, Algorithm 1, and Algorithms 3 and 4 while their
  variables do not wrap, try every port of the range once
  (`traditional_covers`, `simple_covers`, `hashPorts_eq_after`): for them,
  ERROR means no port of the range is suitable (`after_none`).
* Satisfiable. `select` is a selection for every algorithm the system may
  use (`select_selects`): from `next_ephemeral`, F(), G() and `random()` all
  zero, the first port of the range that the check accepts.
* The MUST NOT of RFC 6056 5 rules Algorithm 1 out on a system with large
  lists of unavailable ports (`simple_not_selected`).
-/

namespace Udp.Ephemeral

/-! ## Every algorithm stays in the range -/

theorem Range.count_pos (r : Range) : 0 < r.count := by
  unfold Range.count; omega

theorem Range.after_contains (r : Range) (start i : Nat) : r.Contains (r.after start i) := by
  have := Nat.mod_lt (start + i) r.count_pos
  unfold Range.after Range.Contains Range.count at *
  have := r.ordered
  omega

theorem Range.min_mod_contains (r : Range) (x : Nat) : r.Contains (r.min + x % r.count) := by
  have h := r.after_contains x 0
  simpa [Range.after] using h

theorem incrementPorts_length (r : Range) (bits n : Nat) :
    ∀ (next : Nat) (xs : List Nat), (incrementPorts r bits n next xs).length = xs.length
  | _, [] => rfl
  | next, _ :: xs => by
    simp only [incrementPorts, List.length_cons]
    rw [incrementPorts_length r bits n _ xs]

theorem incrementPorts_in_range (r : Range) (bits n : Nat) :
    ∀ (next : Nat) (xs : List Nat), ∀ p ∈ incrementPorts r bits n next xs, r.Contains p
  | _, [] => by simp [incrementPorts]
  | next, _ :: xs => by
    intro p hp
    simp only [incrementPorts, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact r.min_mod_contains _
    · exact incrementPorts_in_range r bits n _ xs p hp

/-- Every algorithm tries `num_ephemeral` ports for any valid draw `d`. -/
theorem candidatesFor_length {f : Facts} {d : Draw} (hd : d.Valid f) :
    (candidatesFor f d).length = f.range.count := by
  unfold candidatesFor
  unfold Draw.Valid at hd
  cases h : f.algorithm <;> rw [h] at hd
  · simp [traditionalPorts]
  · simp [simplePorts]
  · simp [randomPorts, hd.1]
  · simp [hashPorts]
  · simp [doubleHashPorts]
  · rw [incrementPorts_length, hd.2.2.1]

/-- Every algorithm tries `num_ephemeral` ports. -/
theorem candidates_length {f : Facts} {ports : List Nat} (h : Candidates f ports) :
    ports.length = f.range.count := by
  obtain ⟨d, hd, rfl⟩ := h
  exact candidatesFor_length hd

/-- Every port an algorithm tries for a valid draw `d` is in the range. -/
theorem candidatesFor_in_range {f : Facts} {d : Draw} (_hd : d.Valid f) :
    ∀ p ∈ candidatesFor f d, f.range.Contains p := by
  unfold candidatesFor
  cases f.algorithm
  · simp only [traditionalPorts, List.mem_map]
    rintro _ ⟨i, _, rfl⟩; exact f.range.after_contains _ _
  · simp only [simplePorts, List.mem_map]
    rintro _ ⟨i, _, rfl⟩; exact f.range.after_contains _ _
  · simp only [randomPorts, List.mem_map]
    rintro _ ⟨x, _, rfl⟩; exact f.range.min_mod_contains _
  · simp only [hashPorts, List.mem_map]
    rintro _ ⟨i, _, rfl⟩; exact f.range.min_mod_contains _
  · simp only [doubleHashPorts, List.mem_map]
    rintro _ ⟨i, _, rfl⟩; exact f.range.min_mod_contains _
  · exact incrementPorts_in_range _ _ _ _ _

/-- Every port an algorithm tries is in the range. -/
theorem candidates_in_range {f : Facts} {ports : List Nat} (h : Candidates f ports) :
    ∀ p ∈ ports, f.range.Contains p := by
  obtain ⟨d, hd, rfl⟩ := h
  exact candidatesFor_in_range hd

/-! ## What a selection gives -/

/-- A port a draw-driven selection gives is in the range, and the receive port
it makes gives unique five-tuples (RFC 6056 2.2). -/
theorem selectsFor_some {f : Facts} {d : Draw} {unique inUse : Nat → Prop} {port : Nat}
    (h : SelectsFor f d unique inUse (some port)) : f.range.Contains port ∧ unique port := by
  obtain ⟨_, hd, check, hc, hr⟩ := h
  have hf := List.find?_some hr.symm
  have hm := List.mem_of_find?_eq_some hr.symm
  exact ⟨candidatesFor_in_range hd port hm, hc.accepts_unique port hf⟩

/-- A port a selection gives is in the range, and the receive port it makes
gives unique five-tuples (RFC 6056 2.2). -/
theorem selects_some {f : Facts} {unique inUse : Nat → Prop} {port : Nat}
    (h : Selects f unique inUse (some port)) : f.range.Contains port ∧ unique port := by
  obtain ⟨_, hs⟩ := h
  exact selectsFor_some hs

/-- ERROR from a draw-driven selection comes only when some port of the range
is refused for a reason RFC 6056 2.2 gives. -/
theorem selectsFor_none {f : Facts} {d : Draw} {unique inUse : Nat → Prop}
    (h : SelectsFor f d unique inUse none) :
    ∃ port, f.range.Contains port ∧ (¬ unique port ∨ inUse port ∨ port ∈ f.unavailable) := by
  obtain ⟨_, hd, check, hc, hr⟩ := h
  have hl := candidatesFor_length hd
  have hpos := f.range.count_pos
  generalize hp : candidatesFor f d = ports at hl hr
  match ports, hl, hr with
  | p :: rest, _, hr =>
    have hm : p ∈ p :: rest := List.mem_cons_self
    have hn := List.find?_eq_none.1 hr.symm p hm
    refine ⟨p, candidatesFor_in_range hd p (hp ▸ hm), hc.refuses_for_reason p ?_⟩
    simpa using hn

/-- ERROR comes only when some port of the range is refused for a reason RFC
6056 2.2 gives: its five-tuples are not unique, it is in use, or it is on the
host's list. -/
theorem selects_none {f : Facts} {unique inUse : Nat → Prop} (h : Selects f unique inUse none) :
    ∃ port, f.range.Contains port ∧ (¬ unique port ∨ inUse port ∨ port ∈ f.unavailable) := by
  obtain ⟨_, hs⟩ := h
  exact selectsFor_none hs

/-- RFC 6056 5: a system with large lists of unavailable ports selects no
port by Algorithm 1, and does not end one in ERROR either. -/
theorem simple_not_selected {f : Facts} {unique inUse : Nat → Prop} {r : Option Nat}
    (hl : f.largeLists = true) (ha : f.algorithm = .simple) : ¬ Selects f unique inUse r :=
  fun ⟨_, h⟩ => h.1 (Or.inl hl) ha

/-- RFC 6056 5: a system whose unavailable list excludes all IANA Registered
Ports selects no port by Algorithm 1 either. -/
theorem registered_not_selected {f : Facts} {unique inUse : Nat → Prop} {r : Option Nat}
    (hreg : ∀ p, Registered p → p ∈ f.unavailable) (ha : f.algorithm = .simple) :
    ¬ Selects f unique inUse r :=
  fun ⟨_, h⟩ => h.1 (Or.inr hreg) ha

/-! ## The algorithms that try every port -/

/-- Trying `count` ports upward from any start, going on at `min` after
`max`, tries every port of the range. -/
theorem after_covers (r : Range) (start p : Nat) (hp : r.Contains p) :
    p ∈ (List.range r.count).map (r.after start) := by
  have hpos := r.count_pos
  have hs : start % r.count < r.count := Nat.mod_lt _ hpos
  simp only [List.mem_map, List.mem_range, Range.after]
  unfold Range.Contains at hp
  refine ⟨(p - r.min + r.count - start % r.count) % r.count, Nat.mod_lt _ hpos, ?_⟩
  have hlt : p - r.min < r.count := by unfold Range.count; omega
  have : start % r.count + (p - r.min + r.count - start % r.count) =
      (p - r.min) + r.count := by omega
  rw [← Nat.mod_add_mod, Nat.add_mod_mod, this, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
  omega

theorem traditional_covers (r : Range) (next p : Nat) (hp : r.Contains p) :
    p ∈ traditionalPorts r next :=
  after_covers r _ p hp

theorem simple_covers (r : Range) (x p : Nat) (hp : r.Contains p) : p ∈ simplePorts r x :=
  after_covers r _ p hp

/-- While `next_ephemeral + offset` and the count stay below `2 ^ bits`,
Algorithm 3 tries the range upward from its start. -/
theorem hashPorts_eq_after (r : Range) (bits next offset : Nat)
    (h : next + r.count + offset ≤ 2 ^ bits) :
    hashPorts r bits next offset = (List.range r.count).map (r.after (next + offset)) := by
  unfold hashPorts
  apply List.map_congr_left
  intro i hi
  have hi := List.mem_range.1 hi
  unfold Range.after
  rw [Nat.mod_eq_of_lt (by omega : next + i < 2 ^ bits),
    Nat.mod_eq_of_lt (by omega : next + i + offset < 2 ^ bits)]
  congr 2
  omega

/-- The same for Algorithm 4, while `table[index]` and the count stay below
65536 and `offset + table[index]` below `2 ^ bits`. -/
theorem doubleHashPorts_eq_after (r : Range) (bits offset entry : Nat)
    (h16 : entry + r.count ≤ 65536) (h : offset + entry + r.count ≤ 2 ^ bits) :
    doubleHashPorts r bits offset entry = (List.range r.count).map (r.after (offset + entry)) := by
  unfold doubleHashPorts
  apply List.map_congr_left
  intro i hi
  have hi := List.mem_range.1 hi
  unfold Range.after
  rw [Nat.mod_eq_of_lt (by omega : entry + i < 65536),
    Nat.mod_eq_of_lt (by omega : offset + (entry + i) < 2 ^ bits)]
  congr 2
  omega

/-- When the ports tried are every port of the range from some start, ERROR
means the check accepts no port of the range. -/
theorem after_none (r : Range) (start : Nat) (check : Nat → Bool)
    (h : ((List.range r.count).map (r.after start)).find? check = none) :
    ∀ p, r.Contains p → check p = false := by
  intro p hp
  have := List.find?_eq_none.1 h p (after_covers r start p hp)
  simpa using this

/-! ## A selection for every algorithm and valid draw -/

instance (x : Nat) : Decidable (Random x) := inferInstanceAs (Decidable (_ < _))

instance (f : Facts) (d : Draw) : Decidable (d.Valid f) := by
  unfold Draw.Valid
  split <;> infer_instance

/-- The selection driven by environment draw `d` and check `check`: the first
port in `candidatesFor f d` that `check` accepts, or ERROR; `none` when `f` is
not permitted or `d` is not valid for `f`. -/
def selectFor (f : Facts) (d : Draw) (check : Nat → Bool) : Option (Option Nat) :=
  if f.Permitted ∧ d.Valid f then some ((candidatesFor f d).find? check) else none

/-- `selectFor` gives a result `SelectsFor` allows whenever it returns `some`. -/
theorem selectFor_selects {f : Facts} {d : Draw} {unique inUse : Nat → Prop} {check : Nat → Bool}
    (hc : SuitableCheck unique inUse f.unavailable check) {r : Option Nat}
    (h : selectFor f d check = some r) : SelectsFor f d unique inUse r := by
  unfold selectFor at h
  split at h
  · rename_i hpd
    cases h
    exact ⟨hpd.1, hpd.2, check, hc, rfl⟩
  · cases h

/-- A witness draw for satisfiability testing (`next = r.min` for traditional,
zeros for other fields; valid whenever Algorithm 5 has `0 < n`). -/
def Facts.witnessDraw (f : Facts) : Draw :=
  { next := if f.algorithm = .traditional then f.range.min else 0,
    rand := 0,
    rands := List.replicate f.range.count 0,
    offset := 0,
    entry := 0 }

theorem witnessDraw_valid (f : Facts) (hn : ∀ n, f.algorithm = .randomIncrements n → 0 < n) :
    f.witnessDraw.Valid f := by
  have hz : (0 : Nat) < 2 ^ f.bits := Nat.two_pow_pos _
  have hr : Random 0 := by unfold Random; decide
  unfold Draw.Valid Facts.witnessDraw
  cases h : f.algorithm
  · simp only [↓reduceIte]; exact ⟨Nat.le_refl _, f.range.ordered⟩
  · exact hr
  · refine ⟨List.length_replicate, fun x hx => ?_⟩
    rw [List.eq_of_mem_replicate hx]; exact hr
  · exact ⟨hz, hz⟩
  · exact ⟨hz, by show (0 : Nat) < 65536; decide⟩
  · rename_i n
    refine ⟨hn n h, hz, List.length_replicate, fun x hx => ?_⟩
    rw [List.eq_of_mem_replicate hx]; exact hr

/-- Test/satisfiability selection using `witnessDraw`. -/
def select (f : Facts) (check : Nat → Bool) : Option (Option Nat) :=
  selectFor f f.witnessDraw check

/-- `select` gives a result the rules allow, whenever it gives one. -/
theorem select_selects {f : Facts} {unique inUse : Nat → Prop} {check : Nat → Bool}
    (hc : SuitableCheck unique inUse f.unavailable check) {r : Option Nat}
    (h : select f check = some r) : Selects f unique inUse r :=
  ⟨f.witnessDraw, selectFor_selects hc h⟩

/-- `select` gives a result for every algorithm the system may use, but
Algorithm 5 with `N = 0`. -/
theorem select_some {f : Facts} (check : Nat → Bool) (hp : f.Permitted)
    (hn : ∀ n, f.algorithm = .randomIncrements n → 0 < n) : ∃ r, select f check = some r := by
  unfold select selectFor
  simp only [hp, witnessDraw_valid f hn, and_self, ↓reduceIte]
  exact ⟨_, rfl⟩

/-! ## Worked selections -/

/-- Four ports, Algorithm 3. -/
def exFacts : Facts := { range := ⟨1024, 1027, by decide, by decide, by decide⟩, algorithm := .hash }

/-- With 1024 taken, the zero-valued Algorithm 3 selects 1025. -/
example : select exFacts (fun p => p != 1024) = some (some 1025) := by decide

/-- With every port taken, it ends in ERROR. -/
example : select exFacts (fun _ => false) = some none := by decide

#print axioms candidates_length
#print axioms candidates_in_range
#print axioms selects_some
#print axioms selects_none
#print axioms simple_not_selected
#print axioms hashPorts_eq_after
#print axioms doubleHashPorts_eq_after
#print axioms after_none
#print axioms select_selects
#print axioms select_some

end Udp.Ephemeral
