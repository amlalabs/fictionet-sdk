import LayerLinkAcceptance.TaughtFull

/-! # Links with a full ARP table that `TaughtRule` refuses

`evicts gone` is the link that ships, but a new pair that meets a table with every place in date takes the place of the
address `gone`. `evictsOurs` throws out the pair this host resolved, `evictsNewest` the pair updated last, and
`turnsAway`, which throws out none, does not take the new pair although others may go. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open Link.Calls LinkLayerState

set_option autoImplicit false

namespace LinkTaught

/-- 10.0.0.13. -/
def newcomer : U32 := 0x0a00000d#u32

/-- Every row holds a hardware address, and none is `address`'s. -/
def fullWithout (rows : List Neighbour) (address : U32) : Bool :=
  rows.all fun n => (match n.kept with | .Resolved => true | _ => false) && decide (n.address ≠ address)

/-- The row a new pair makes of `n` when it takes the place of `gone`. -/
def takes (gone address : U32) (t : U64) (n : Neighbour) : Neighbour :=
  if n.address = gone then held address t .Peer else n

/-- The link that ships, but for a full table. -/
def evicts (gone : U32) : Learn := fun s address mac t insert announced =>
  if fullWithout (LinkMemory.rows s) address then
    ok (false, { s with neighbours := .from ((LinkMemory.rows s).map (takes gone address t)) (by
      rw [List.length_map]; exact s.neighbours.property) })
  else Link.learn LinkMemory.owned.mem s address mac t insert announced

/-- The pair of `address` at `neighbourMac`, updated at `t`. -/
def pair (address : U32) (t : Nat) : Link.Arp.Entry × Nat := (entryOf address neighbourMac, t)

theorem held_pair (address : U32) (t : U64) (origin : Origin) (early : t.val ≤ 8) :
    pairAt 8 (held address t origin) = some (pair address t.val) := by
  have late : 8 < (held address t origin).until.val := by rw [held_until _ _ _ early]; omega
  simp only [pairAt, held] at late ⊢
  simp [late, pair]

/-- The pairs of the full table. -/
def fullTable : List (Link.Arp.Entry × Nat) :=
  [pair 0x0a00000c#u32 7, pair 0x0a00000a#u32 6, pair 0x0a000009#u32 5, pair 0x0a000008#u32 4, pair 0x0a000006#u32 3,
    pair 0x0a000005#u32 2, pair 0x0a000004#u32 1, pair neighbour 0]

theorem full_table : fullRows.filterMap (pairAt 8) = fullTable := by
  simp [fullRows, fullTable, held_pair]

/-- What the rule says of `evicts gone` once a new pair meets the full table: a pair was given up, and the table holds
every other. -/
theorem on_full_table (gone : U32) (rule : TaughtRule (evicts gone)) :
    ∃ (s : LinkMemory.owned.State) (lost : Link.Arp.Entry × Nat), (LinkMemory.rows s).Perm fullRows ∧ GivenUp s 8 (entryOf newcomer neighbourMac) lost ∧
      ∀ x, x ∈ (fullRows.map (takes gone newcomer 8#u64)).filterMap (pairAt 8) ↔
        x ∈ fullTable ++ [pair newcomer 8] ∧ x ≠ lost := by
  obtain ⟨s, filled⟩ := full
  have rows : (LinkMemory.rows s).Perm fullRows := by simpa using filled.rows
  obtain ⟨merged, s', ran, taught⟩ := rule s 8#u64 newcomer neighbourMac filled.reached
    (by rw [filled.now]; decide) (by scalar_tac)
  have isFull : fullWithout (LinkMemory.rows s) newcomer = true := by
    rw [fullWithout, rows.all_eq]
    decide
  rw [evicts, ite_eq_left isFull] at ran
  cases Result.ok_injective ran
  have one : ¬ OfGroup s newcomer := one s (by decide)
  have noPlace : ¬ HasPlace s 8 newcomer := by
    rintro ⟨n, mem, place⟩
    have mem := rows.mem_iff.mp mem
    have all : ∀ n ∈ fullRows, n.kept = .Resolved ∧ 8 < n.until.val ∧ n.address ≠ newcomer := by
      simp [fullRows, held_until]
      simp [held, neighbour, newcomer]
    have busy := all n mem
    rcases place with ⟨_, named⟩ | ⟨empty, _⟩ | ⟨_, late, _⟩
    · exact busy.2.2 named
    · rw [busy.1] at empty; cases empty
    · omega
  obtain ⟨lost, given, table⟩ := (taught.station one).2 noPlace
  refine ⟨s, lost, rows, given, fun x => ?_⟩
  have before : (tableAt s 8).Perm fullTable := by rw [← full_table]; exact rows.filterMap _
  have learned : ∀ y, y ∈ Link.Arp.learned LOCK_MS.val 8 (tableAt s 8) (entryOf newcomer neighbourMac) ↔
      y ∈ fullTable ++ [pair newcomer 8] := by
    intro y
    have fresh : ¬ ∃ z ∈ tableAt s 8, Link.Arp.SamePair (entryOf newcomer neighbourMac) z := by
      rintro ⟨z, mem, same⟩
      have none_ : ∀ z ∈ fullTable, ¬ Link.Arp.SamePair (entryOf newcomer neighbourMac) z := by decide
      exact none_ z (before.mem_iff.mp mem) same
    rw [Link.Arp.learned, ite_eq_right fresh, List.mem_append, List.mem_append, before.mem_iff]
    rfl
  refine Iff.trans ?_ ((table x).trans (and_congr_left fun _ => learned x))
  show _ ↔ x ∈ (alloc.vec.Vec.from ((LinkMemory.rows s).map (takes gone newcomer 8#u64)) _).val.filterMap (pairAt 8)
  rw [alloc.vec.Vec.from_val]
  exact ((rows.map (takes gone newcomer 8#u64)).filterMap (pairAt 8)).mem_iff.symm

/-- Of the full table the pairs a peer made give way, and the one this host resolved does not. -/
theorem gives_way_iff {s : LinkMemory.owned.State} (rows : (LinkMemory.rows s).Perm fullRows) (x : Link.Arp.Entry × Nat) :
    GivesWay s 8 x ↔ x ∈ fullTable ∧ x ≠ pair neighbour 0 := by
  have never (address : U32) (t : U64) (origin : Origin) :
      ∀ asked, (held address t origin).asked = .At asked → asked.val + 1000 ≤ 8 := fun _ no => nomatch no
  constructor
  · rintro ⟨n, mem, is, made, _⟩
    have mem := rows.mem_iff.mp mem
    simp only [fullRows, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | (rw [held_pair _ _ _ (by decide), Option.some.injEq] at is
         subst is
         decide)
      | exact nomatch made
  · rintro ⟨mem, other⟩
    have row {address : U32} {t : U64} (early : t.val ≤ 8) (mem : held address t .Peer ∈ fullRows) :
        GivesWay s 8 (pair address t.val) :=
      ⟨_, rows.mem_iff.mpr mem, held_pair _ _ _ early, rfl, never _ _ _⟩
    simp only [fullTable, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact row (t := 7#u64) (by decide) (by simp [fullRows])
    · exact row (t := 6#u64) (by decide) (by simp [fullRows])
    · exact row (t := 5#u64) (by decide) (by simp [fullRows])
    · exact row (t := 4#u64) (by decide) (by simp [fullRows])
    · exact row (t := 3#u64) (by decide) (by simp [fullRows])
    · exact row (t := 2#u64) (by decide) (by simp [fullRows])
    · exact row (t := 1#u64) (by decide) (by simp [fullRows])
    · exact absurd rfl other

/-- The pair given up is the least recently updated one a peer made, 10.0.0.4's. -/
theorem given_up {s : LinkMemory.owned.State} (rows : (LinkMemory.rows s).Perm fullRows) {lost : Link.Arp.Entry × Nat}
    (given : GivenUp s 8 (entryOf newcomer neighbourMac) lost) : lost = pair 0x0a000004#u32 1 := by
  have oldest : GivesWay s 8 (pair 0x0a000004#u32 1) := (gives_way_iff rows _).mpr (by decide)
  rcases given with ⟨gives, first⟩ | ⟨none_, _⟩
  · obtain ⟨mem, other⟩ := (gives_way_iff rows lost).mp gives
    have single : ∀ y ∈ fullTable, y ≠ pair neighbour 0 → y.2 ≤ 1 → y = pair 0x0a000004#u32 1 := by decide
    exact single lost mem other (first _ oldest)
  · exact absurd oldest (none_ _)

/-- A link that keeps 10.0.0.4's pair, or takes the new one nowhere, is refused. -/
theorem evicts_refuted {gone : U32} (keeps : pair 0x0a000004#u32 1 ∈
    (fullRows.map (takes gone newcomer 8#u64)).filterMap (pairAt 8)) : ¬ TaughtRule (evicts gone) := by
  intro rule
  obtain ⟨s, lost, rows, given, table⟩ := on_full_table gone rule
  exact ((table _).mp keeps).2 (given_up rows given).symm

private theorem stays {gone : U32} (other : 0x0a000004#u32 ≠ gone) : pair 0x0a000004#u32 1 ∈
    (fullRows.map (takes gone newcomer 8#u64)).filterMap (pairAt 8) := by
  refine List.mem_filterMap.mpr ⟨held 0x0a000004#u32 1#u64 .Peer, List.mem_map.mpr
    ⟨held 0x0a000004#u32 1#u64 .Peer, ?_, by rw [takes]; exact ite_eq_right other⟩, held_pair _ 1#u64 _ (by decide)⟩
  simp [fullRows]

/-- The pair this host resolved is thrown out. -/
theorem evictsOurs_refuted : ¬ TaughtRule (evicts neighbour) := evicts_refuted (stays (by decide))

/-- The newest pair, 10.0.0.12's, is thrown out. -/
theorem evictsNewest_refuted : ¬ TaughtRule (evicts 0x0a00000c#u32) := evicts_refuted (stays (by decide))

/-- No row is 0.0.0.0's: the new pair is not taken, although others may go. -/
theorem turnsAway_refuted : ¬ TaughtRule (evicts 0#u32) := evicts_refuted (stays (by decide))

end LinkTaught

#print axioms LinkTaught.evictsOurs_refuted
#print axioms LinkTaught.evictsNewest_refuted
#print axioms LinkTaught.turnsAway_refuted
