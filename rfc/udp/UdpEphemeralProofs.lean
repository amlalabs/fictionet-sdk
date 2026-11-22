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

/-- Every algorithm tries `num_ephemeral` ports. -/
theorem candidates_length {f : Facts} {ports : List Nat} (h : Candidates f ports) :
    ports.length = f.range.count := by
  unfold Candidates at h
  split at h
  · obtain ⟨_, _, rfl⟩ := h; simp [traditionalPorts]
  · obtain ⟨_, _, rfl⟩ := h; simp [simplePorts]
  · obtain ⟨xs, hl, _, rfl⟩ := h; simp [randomPorts, hl]
  · obtain ⟨_, _, _, _, rfl⟩ := h; simp [hashPorts]
  · obtain ⟨_, _, _, _, rfl⟩ := h; simp [doubleHashPorts]
  · obtain ⟨_, _, xs, _, hl, _, rfl⟩ := h; rw [incrementPorts_length, hl]

/-- Every port an algorithm tries is in the range. -/
theorem candidates_in_range {f : Facts} {ports : List Nat} (h : Candidates f ports) :
    ∀ p ∈ ports, f.range.Contains p := by
  unfold Candidates at h
  split at h
  · obtain ⟨_, _, rfl⟩ := h
    simp only [traditionalPorts, List.mem_map]
    rintro _ ⟨i, _, rfl⟩; exact f.range.after_contains _ _
  · obtain ⟨_, _, rfl⟩ := h
    simp only [simplePorts, List.mem_map]
    rintro _ ⟨i, _, rfl⟩; exact f.range.after_contains _ _
  · obtain ⟨xs, _, _, rfl⟩ := h
    simp only [randomPorts, List.mem_map]
    rintro _ ⟨x, _, rfl⟩; exact f.range.min_mod_contains _
  · obtain ⟨_, _, _, _, rfl⟩ := h
    simp only [hashPorts, List.mem_map]
    rintro _ ⟨i, _, rfl⟩; exact f.range.min_mod_contains _
  · obtain ⟨_, _, _, _, rfl⟩ := h
    simp only [doubleHashPorts, List.mem_map]
    rintro _ ⟨i, _, rfl⟩; exact f.range.min_mod_contains _
  · obtain ⟨_, _, xs, _, _, _, rfl⟩ := h
    exact incrementPorts_in_range _ _ _ _ _

/-! ## What a selection gives -/

/-- A port a selection gives is in the range, and the receive port it makes
gives unique five-tuples (RFC 6056 2.2). -/
theorem selects_some {f : Facts} {unique inUse : Nat → Prop} {port : Nat}
    (h : Selects f unique inUse (some port)) : f.range.Contains port ∧ unique port := by
  obtain ⟨_, check, ports, hc, hp, hr⟩ := h
  have hf := List.find?_some hr.symm
  have hm := List.mem_of_find?_eq_some hr.symm
  exact ⟨candidates_in_range hp port hm, hc.accepts_unique port hf⟩

/-- ERROR comes only when some port of the range is refused for a reason RFC
6056 2.2 gives: its five-tuples are not unique, it is in use, or it is on the
host's list. -/
theorem selects_none {f : Facts} {unique inUse : Nat → Prop} (h : Selects f unique inUse none) :
    ∃ port, f.range.Contains port ∧ (¬ unique port ∨ inUse port ∨ port ∈ f.unavailable) := by
  obtain ⟨_, check, ports, hc, hp, hr⟩ := h
  have hl := candidates_length hp
  have hpos := f.range.count_pos
  match ports, hl, hp, hr with
  | p :: rest, _, hp, hr =>
    have hm : p ∈ p :: rest := List.mem_cons_self
    have hn := List.find?_eq_none.1 hr.symm p hm
    refine ⟨p, candidates_in_range hp p hm, hc.refuses_for_reason p ?_⟩
    simpa using hn

/-- RFC 6056 5: a system with large lists of unavailable ports selects no
port by Algorithm 1, and does not end one in ERROR either. -/
theorem simple_not_selected {f : Facts} {unique inUse : Nat → Prop} {r : Option Nat}
    (hl : f.largeLists = true) (ha : f.algorithm = .simple) : ¬ Selects f unique inUse r :=
  fun h => h.1 (Or.inl hl) ha

/-- RFC 6056 5: a system whose unavailable list excludes all IANA Registered
Ports selects no port by Algorithm 1 either. -/
theorem registered_not_selected {f : Facts} {unique inUse : Nat → Prop} {r : Option Nat}
    (hreg : ∀ p, Registered p → p ∈ f.unavailable) (ha : f.algorithm = .simple) :
    ¬ Selects f unique inUse r :=
  fun h => h.1 (Or.inr hreg) ha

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

/-! ## A selection for every algorithm the system may use -/

/-- The ports the host's algorithm tries with every variable, F(), G() and
`random()` zero (`next_ephemeral` at `min_ephemeral` for the traditional
algorithm): none for Algorithm 5 with `N = 0`, which has no `random() % N`. -/
def Facts.zeroPorts (f : Facts) : Option (List Nat) :=
  match f.algorithm with
  | .traditional => some (traditionalPorts f.range f.range.min)
  | .simple => some (simplePorts f.range 0)
  | .random => some (randomPorts f.range (List.replicate f.range.count 0))
  | .hash => some (hashPorts f.range f.bits 0 0)
  | .doubleHash => some (doubleHashPorts f.range f.bits 0 0)
  | .randomIncrements n =>
    if 0 < n then some (incrementPorts f.range f.bits n 0 (List.replicate f.range.count 0))
    else none

theorem zeroPorts_candidates {f : Facts} {ports : List Nat} (h : f.zeroPorts = some ports) :
    Candidates f ports := by
  have hz : (0 : Nat) < 2 ^ f.bits := Nat.two_pow_pos _
  have hr : Random 0 := by unfold Random; decide
  unfold Facts.zeroPorts at h
  unfold Candidates
  split at h <;> rename_i ha <;> rw [ha]
  · cases h; exact ⟨f.range.min, ⟨Nat.le_refl _, f.range.ordered⟩, rfl⟩
  · cases h; exact ⟨0, hr, rfl⟩
  · cases h
    refine ⟨_, List.length_replicate, fun x hx => ?_, rfl⟩
    rw [List.eq_of_mem_replicate hx]; exact hr
  · cases h; exact ⟨0, 0, hz, hz, rfl⟩
  · cases h; exact ⟨0, 0, hz, by decide, rfl⟩
  · split at h
    · rename_i hn
      cases h
      refine ⟨hn, 0, _, hz, List.length_replicate, fun x hx => ?_, rfl⟩
      rw [List.eq_of_mem_replicate hx]; exact hr
    · cases h

/-- The selection with `check` as check_suitable_port: the first port the
zero-valued algorithm tries that `check` accepts, or ERROR; none when the
system may not use its algorithm or Algorithm 5 has `N = 0`. -/
def select (f : Facts) (check : Nat → Bool) : Option (Option Nat) :=
  if f.Permitted then f.zeroPorts.map (fun ports => ports.find? check) else none

/-- `select` gives a result the rules allow, whenever it gives one. -/
theorem select_selects {f : Facts} {unique inUse : Nat → Prop} {check : Nat → Bool}
    (hc : SuitableCheck unique inUse f.unavailable check) {r : Option Nat}
    (h : select f check = some r) : Selects f unique inUse r := by
  unfold select at h
  split at h
  · rename_i hp
    cases hz : f.zeroPorts with
    | none => rw [hz] at h; cases h
    | some ports =>
      rw [hz] at h
      cases h
      exact ⟨hp, check, ports, hc, zeroPorts_candidates hz, rfl⟩
  · cases h

/-- `select` gives a result for every algorithm the system may use, but
Algorithm 5 with `N = 0`. -/
theorem select_some {f : Facts} (check : Nat → Bool) (hp : f.Permitted)
    (hn : ∀ n, f.algorithm = .randomIncrements n → 0 < n) : ∃ r, select f check = some r := by
  unfold select
  simp only [hp, ↓reduceIte]
  unfold Facts.zeroPorts
  split
  all_goals first
    | exact ⟨_, rfl⟩
    | (rename_i n ha; simp only [hn n ha, ↓reduceIte]; exact ⟨_, rfl⟩)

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
