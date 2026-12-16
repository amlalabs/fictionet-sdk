import StackProofs.Top.Glue.PollUdpColdWildcardManySyncLog

/-! # Which queued wildcards a slow sync removes, by index

A queued wildcard is named by its index in the tracked list before the sync. Its
row and its FIFO position then are at that index, and no two share them. Equal
wildcards have different indices. `coldWildcardSyncRemoved` reads the native
head drops in order and looks up each one's index by the row and the position its
entry had before the sync. It compares no packet values. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

/-- The two drains of one `sync_sockets_slow`: before the new limits are
written, and after. -/
inductive ColdWildcardSyncDrain where
  | first
  | second
  deriving DecidableEq

/-- What belongs to each drain. -/
def ColdWildcardSyncDrain.pick {α : Type} (drain : ColdWildcardSyncDrain) (first second : α) : α :=
  match drain with
  | .first => first
  | .second => second

/-- A queued wildcard the sync removed: its index before the sync, and which head
drop of which drain took it. -/
structure ColdWildcardSyncRemoval where
  index : Nat
  drain : ColdWildcardSyncDrain
  rank : Nat

/-- The index of the wildcard tracked at position `pos` of row `i`. -/
def coldWildcardIndexAt (tracked : List ColdWildcardTracked) (i : Usize) (pos : Nat) : Option Nat :=
  tracked.findIdx? fun t => decide (t.occ.slot = i ∧ t.pos = pos)

/-- The wildcards among `drops`, which follow the drops `earlier`. Drop number
`k` was as many places from the front of its row as drops of that row came
before it. -/
def coldWildcardRemovedBy (tracked : List ColdWildcardTracked) (drain : ColdWildcardSyncDrain)
    (earlier drops : List ColdWildcardManyDrop) : List ColdWildcardSyncRemoval :=
  drops.zipIdx.filterMap fun (d, k) =>
    (coldWildcardIndexAt tracked d.slot (coldWildcardGone (earlier ++ drops.take k) d.slot)).map
      (⟨·, drain, k⟩)

/-- The wildcards one sync removed, in native order. -/
def coldWildcardSyncRemoved (tracked : List ColdWildcardTracked) (pre post : List ColdWildcardManyDrop) :
    List ColdWildcardSyncRemoval :=
  coldWildcardRemovedBy tracked .first [] pre ++ coldWildcardRemovedBy tracked .second pre post

/-- The queued wildcards whose index is not in `removed`, in the same order, each
moved down by the entries gone from its row and checked again. -/
def coldWildcardSyncLeft (live : UdpLiveCfg) (drops : List ColdWildcardManyDrop) (removed : List Nat)
    (tracked : List ColdWildcardTracked) : List ColdWildcardTracked :=
  (tracked.zipIdx.filter fun e => decide (e.2 ∉ removed)).map fun e =>
    ({ e.1 with pos := e.1.pos - coldWildcardGone drops e.1.occ.slot } : ColdWildcardTracked).rechecked
      live.s4 live.s6

/-! ## Lookup by row and position -/

theorem coldWildcardIndexAt_some {tracked : List ColdWildcardTracked} {i : Usize} {pos j : Nat}
    (found : coldWildcardIndexAt tracked i pos = some j) :
    ∃ t, tracked[j]? = some t ∧ t.occ.slot = i ∧ t.pos = pos := by
  obtain ⟨lt, holds, _⟩ := List.findIdx?_eq_some_iff_getElem.mp found
  have := of_decide_eq_true holds
  exact ⟨tracked[j], List.getElem?_eq_getElem lt, this.1, this.2⟩

/-- The lookup finds the same entry as the one the native drops record. -/
theorem coldWildcardOccAt_eq_index (tracked : List ColdWildcardTracked) (i : Usize) (pos : Nat) :
    coldWildcardOccAt tracked i pos =
      (coldWildcardIndexAt tracked i pos).bind fun j => (tracked[j]?).map (·.occ) := by
  unfold coldWildcardOccAt coldWildcardIndexAt
  induction tracked with
  | nil => rfl
  | cons t rest ih =>
    rw [List.find?_cons, List.findIdx?_cons]
    split
    · rename_i h; simp [h]
    · rename_i h
      rw [ih]
      simp only [h, Bool.false_eq_true, ↓reduceIte]
      cases List.findIdx? (fun t : ColdWildcardTracked => decide (t.occ.slot = i ∧ t.pos = pos)) rest <;> simp

/-- No two queued wildcards share a row and a position. -/
theorem coldWildcard_index_unique {tracked : List ColdWildcardTracked}
    (inOrder : tracked.Pairwise fun a b => a.occ.slot = b.occ.slot → a.pos < b.pos)
    {j j' : Nat} {t t' : ColdWildcardTracked} (here : tracked[j]? = some t)
    (there : tracked[j']? = some t') (slot : t.occ.slot = t'.occ.slot) (pos : t.pos = t'.pos) :
    j = j' := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp here
  obtain ⟨lt', rfl⟩ := List.getElem?_eq_some_iff.mp there
  rw [List.pairwise_iff_getElem] at inOrder
  rcases Nat.lt_trichotomy j j' with h | h | h
  · exact absurd (inOrder j j' lt lt' h slot) (by omega)
  · exact h
  · exact absurd (inOrder j' j lt' lt h slot.symm) (by omega)

theorem coldWildcardIndexAt_of_getElem {tracked : List ColdWildcardTracked}
    (inOrder : tracked.Pairwise fun a b => a.occ.slot = b.occ.slot → a.pos < b.pos)
    {j : Nat} {t : ColdWildcardTracked} (here : tracked[j]? = some t) :
    coldWildcardIndexAt tracked t.occ.slot t.pos = some j := by
  cases found : coldWildcardIndexAt tracked t.occ.slot t.pos with
  | none =>
    have := List.findIdx?_eq_none_iff.mp found t (List.mem_of_getElem? here)
    simp at this
  | some j' =>
    obtain ⟨t', there, slot, pos⟩ := coldWildcardIndexAt_some found
    rw [coldWildcard_index_unique inOrder there here slot pos]

/-! ## How many entries left a row -/

theorem coldWildcardGone_cons (d : ColdWildcardManyDrop) (drops : List ColdWildcardManyDrop) (i : Usize) :
    coldWildcardGone (d :: drops) i = (if d.slot = i then 1 else 0) + coldWildcardGone drops i := by
  unfold coldWildcardGone
  rw [coldWildcardDropsAt_cons]
  split <;> simp [Nat.add_comm]

/-- A later drop has the drop before it among those gone from its row. -/
theorem coldWildcardGone_take_lt {drops : List ColdWildcardManyDrop} {k k' : Nat}
    {d : ColdWildcardManyDrop} (here : drops[k]? = some d) (later : k < k') :
    coldWildcardGone (drops.take k) d.slot < coldWildcardGone (drops.take k') d.slot := by
  induction drops generalizing k k' with
  | nil => simp at here
  | cons e rest ih =>
    cases k' with
    | zero => omega
    | succ k' =>
      cases k with
      | zero =>
        obtain rfl := Option.some.inj here
        simp [coldWildcardGone, coldWildcardDropsAt]
      | succ k =>
        simp only [List.take_succ_cons, coldWildcardGone_cons]
        exact Nat.add_lt_add_left (ih (by simpa using here) (by omega)) _

/-- The drop that took position `pos` of row `i`. -/
theorem coldWildcardGone_at {drops : List ColdWildcardManyDrop} {i : Usize} {pos : Nat}
    (gone : pos < coldWildcardGone drops i) :
    ∃ k d, drops[k]? = some d ∧ d.slot = i ∧ coldWildcardGone (drops.take k) i = pos := by
  induction drops generalizing pos with
  | nil => simp [coldWildcardGone, coldWildcardDropsAt] at gone
  | cons e rest ih =>
    rw [coldWildcardGone_cons] at gone
    by_cases slot : e.slot = i
    · cases pos with
      | zero => exact ⟨0, e, rfl, slot, by simp [coldWildcardGone, coldWildcardDropsAt]⟩
      | succ pos =>
        obtain ⟨k, d, here, at_, count⟩ := ih (pos := pos) (by simp only [slot, ↓reduceIte] at gone; omega)
        exact ⟨k + 1, d, here, at_, by rw [List.take_succ_cons, coldWildcardGone_cons, count]; simp [slot]; omega⟩
    · obtain ⟨k, d, here, at_, count⟩ := ih (pos := pos) (by simp only [slot, ↓reduceIte] at gone; omega)
      exact ⟨k + 1, d, here, at_, by rw [List.take_succ_cons, coldWildcardGone_cons, count]; simp [slot]⟩

/-- The slot holds at most one report. -/
theorem coldWildcardOwed_length {UM U P Rows Addr : Type} (u : Udp UM U P Rows Addr)
    (refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)) :
    (coldWildcardOwed u refusal).length = if u.send_error = none then 0 else 1 := by
  unfold coldWildcardOwed
  cases u.send_error <;> simp

/-! ## The removed indices -/

theorem mem_coldWildcardRemovedBy {tracked : List ColdWildcardTracked} {drain : ColdWildcardSyncDrain}
    {earlier drops : List ColdWildcardManyDrop} {r : ColdWildcardSyncRemoval} :
    r ∈ coldWildcardRemovedBy tracked drain earlier drops ↔ r.drain = drain ∧
      ∃ d, drops[r.rank]? = some d ∧
        coldWildcardIndexAt tracked d.slot (coldWildcardGone (earlier ++ drops.take r.rank) d.slot) =
          some r.index := by
  obtain ⟨index, drain', rank⟩ := r
  unfold coldWildcardRemovedBy
  simp only [List.mem_filterMap, Prod.exists, List.mem_zipIdx_iff_getElem?, Option.map_eq_some_iff,
    ColdWildcardSyncRemoval.mk.injEq]
  constructor
  · rintro ⟨d, k, here, j, found, rfl, rfl, rfl⟩
    exact ⟨rfl, d, here, found⟩
  · rintro ⟨rfl, d, here, found⟩
    exact ⟨d, rank, here, index, found, rfl, rfl, rfl⟩

theorem mem_coldWildcardSyncRemoved {tracked : List ColdWildcardTracked}
    {pre post : List ColdWildcardManyDrop} {r : ColdWildcardSyncRemoval} :
    r ∈ coldWildcardSyncRemoved tracked pre post ↔ ∃ d, (r.drain.pick pre post)[r.rank]? = some d ∧
      coldWildcardIndexAt tracked d.slot (coldWildcardGone
        (r.drain.pick [] pre ++ (r.drain.pick pre post).take r.rank) d.slot) = some r.index := by
  unfold coldWildcardSyncRemoved
  rw [List.mem_append, mem_coldWildcardRemovedBy, mem_coldWildcardRemovedBy]
  cases h : r.drain <;> simp [ColdWildcardSyncDrain.pick]

/-- The same drop in the one list of both drains. -/
theorem coldWildcard_drop_overall {pre post : List ColdWildcardManyDrop}
    {drain : ColdWildcardSyncDrain} {rank : Nat} {d : ColdWildcardManyDrop}
    (here : (drain.pick pre post)[rank]? = some d) :
    (pre ++ post)[drain.pick 0 pre.length + rank]? = some d ∧
      (pre ++ post).take (drain.pick 0 pre.length + rank) =
        drain.pick [] pre ++ (drain.pick pre post).take rank := by
  cases drain with
  | first =>
    simp only [ColdWildcardSyncDrain.pick] at here ⊢
    have lt := (List.getElem?_eq_some_iff.mp here).1
    simp only [Nat.zero_add, List.nil_append]
    exact ⟨by rw [List.getElem?_append_left lt, here], List.take_append_of_le_length (Nat.le_of_lt lt)⟩
  | second =>
    simp only [ColdWildcardSyncDrain.pick] at here ⊢
    exact ⟨by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, here],
      by rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]⟩

theorem coldWildcardRemovedBy_ordered (tracked : List ColdWildcardTracked)
    (drain : ColdWildcardSyncDrain) (earlier drops : List ColdWildcardManyDrop) :
    (coldWildcardRemovedBy tracked drain earlier drops).Pairwise fun r later =>
      r.drain = later.drain ∧ r.rank < later.rank := by
  unfold coldWildcardRemovedBy
  rw [List.pairwise_filterMap]
  have ranks : drops.zipIdx.Pairwise fun a b => a.2 < b.2 := by
    rw [List.pairwise_iff_getElem]
    intro a b _ _ lt
    simpa using lt
  refine ranks.imp fun {a b} lt r hr r' hr' => ?_
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hr
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hr'
  exact ⟨rfl, lt⟩

theorem coldWildcardSyncRemoved_ordered (tracked : List ColdWildcardTracked)
    (pre post : List ColdWildcardManyDrop) :
    (coldWildcardSyncRemoved tracked pre post).Pairwise fun r later =>
      (r.drain = .first ∧ later.drain = .second) ∨ (r.drain = later.drain ∧ r.rank < later.rank) := by
  refine List.pairwise_append.mpr ⟨(coldWildcardRemovedBy_ordered ..).imp .inr,
    (coldWildcardRemovedBy_ordered ..).imp .inr, fun r hr r' hr' => ?_⟩
  exact .inl ⟨(mem_coldWildcardRemovedBy.mp hr).1, (mem_coldWildcardRemovedBy.mp hr').1⟩

theorem coldWildcardSyncRemoved_once (tracked : List ColdWildcardTracked)
    (pre post : List ColdWildcardManyDrop) :
    ((coldWildcardSyncRemoved tracked pre post).map (·.index)).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  refine (coldWildcardSyncRemoved_ordered tracked pre post).imp_of_mem ?_
  intro r r' hr hr' before eqIndex
  obtain ⟨d, here, found⟩ := mem_coldWildcardSyncRemoved.mp hr
  obtain ⟨d', here', found'⟩ := mem_coldWildcardSyncRemoved.mp hr'
  obtain ⟨t, at_, slot, pos⟩ := coldWildcardIndexAt_some found
  obtain ⟨t', at', slot', pos'⟩ := coldWildcardIndexAt_some found'
  rw [← eqIndex, at_] at at'
  obtain rfl := Option.some.inj at'
  obtain ⟨all, taken⟩ := coldWildcard_drop_overall here
  obtain ⟨_, taken'⟩ := coldWildcard_drop_overall here'
  have lt : r.drain.pick 0 pre.length + r.rank < r'.drain.pick 0 pre.length + r'.rank := by
    rcases before with ⟨one, two⟩ | ⟨eq, lt⟩
    · rw [one] at here ⊢
      rw [two]
      have := (List.getElem?_eq_some_iff.mp here).1
      simp only [ColdWildcardSyncDrain.pick] at this ⊢
      omega
    · rw [eq]; omega
  have more := coldWildcardGone_take_lt all lt
  rw [taken, taken', ← pos, ← slot, slot', ← pos'] at more
  exact Nat.lt_irrefl _ more

/-- A queued index was removed exactly when fewer entries were ahead of it than
left its row. -/
theorem coldWildcardSyncRemoved_iff {tracked : List ColdWildcardTracked}
    (inOrder : tracked.Pairwise fun a b => a.occ.slot = b.occ.slot → a.pos < b.pos)
    (pre post : List ColdWildcardManyDrop) {j : Nat} {t : ColdWildcardTracked}
    (here : tracked[j]? = some t) :
    j ∈ (coldWildcardSyncRemoved tracked pre post).map (·.index) ↔
      t.pos < coldWildcardGone (pre ++ post) t.occ.slot := by
  constructor
  · intro mem
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp mem
    obtain ⟨d, at_, found⟩ := mem_coldWildcardSyncRemoved.mp hr
    obtain ⟨t', there, slot, pos⟩ := coldWildcardIndexAt_some found
    obtain rfl := Option.some.inj (here.symm.trans there)
    obtain ⟨all, taken⟩ := coldWildcard_drop_overall at_
    have lt := coldWildcardGone_take_lt all (List.getElem?_eq_some_iff.mp all).1
    rw [taken, List.take_length] at lt
    rw [pos, slot]; exact lt
  · intro gone
    obtain ⟨k, d, at_, slot, count⟩ := coldWildcardGone_at gone
    have found := coldWildcardIndexAt_of_getElem inOrder here
    by_cases first : k < pre.length
    · rw [List.getElem?_append_left first] at at_
      rw [List.take_append_of_le_length (Nat.le_of_lt first)] at count
      refine List.mem_map.mpr ⟨⟨j, .first, k⟩, mem_coldWildcardSyncRemoved.mpr ⟨d, at_, ?_⟩, rfl⟩
      simpa [ColdWildcardSyncDrain.pick, slot, count] using found
    · have le := Nat.le_of_not_lt first
      rw [List.getElem?_append_right le] at at_
      rw [List.take_append, List.take_of_length_le le] at count
      refine List.mem_map.mpr ⟨⟨j, .second, k - pre.length⟩, mem_coldWildcardSyncRemoved.mpr ⟨d, at_, ?_⟩, rfl⟩
      simpa [ColdWildcardSyncDrain.pick, slot, count] using found

/-- The wildcards a sync leaves are the ones at the indices it did not remove. -/
theorem coldWildcardSynced_eq_left {live : UdpLiveCfg} {drops : List ColdWildcardManyDrop}
    {tracked : List ColdWildcardTracked} {removed : List Nat}
    (split : ∀ j t, tracked[j]? = some t → (j ∈ removed ↔ t.pos < coldWildcardGone drops t.occ.slot)) :
    coldWildcardSynced live drops tracked = coldWildcardSyncLeft live drops removed tracked := by
  unfold coldWildcardSynced coldWildcardSyncLeft coldWildcardAfterDrops
  rw [List.map_filterMap]
  conv_lhs => rw [← List.zipIdx_map_fst 0 tracked]
  rw [List.filterMap_map, ← List.filterMap_eq_map, List.filterMap_filter]
  refine List.filterMap_congr fun e he => ?_
  have := split e.2 e.1 (List.mem_zipIdx_iff_getElem?.mp he)
  by_cases gone : e.1.pos < coldWildcardGone drops e.1.occ.slot <;> simp [this, gone]

#print axioms coldWildcardSyncRemoved_once
#print axioms coldWildcardSyncRemoved_iff
#print axioms coldWildcardSynced_eq_left

end StackGlue.Poll
