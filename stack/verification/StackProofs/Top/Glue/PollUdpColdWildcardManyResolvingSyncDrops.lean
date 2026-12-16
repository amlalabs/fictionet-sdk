import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingSyncState
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingRefill

/-! # The failed heads a first drain takes off, read by row

`ColdWildcardFailedDrops` gives what `ColdWildcardDrops` gives: the trackers and
lookups left, which drops were wildcards, and each row's old and new queue. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- One more entry gone from row `i`. -/
theorem ColdWildcardLookups.left_set (lookups : ColdWildcardLookups) (i : Usize) (gone : Usize → Nat) :
    (lookups.set i .none).left gone = lookups.left fun j => (if j = i then 1 else 0) + gone j := by
  funext j
  unfold ColdWildcardLookups.left
  by_cases eq : j = i
  · subst eq; simp [ColdWildcardLookups.set_same]
  · simp [ColdWildcardLookups.set_other _ eq, eq]

theorem ColdWildcardLookups.left_left (lookups : ColdWildcardLookups) (gone later : Usize → Nat) :
    (lookups.left gone).left later = lookups.left fun i => gone i + later i := by
  funext i
  unfold ColdWildcardLookups.left
  by_cases a : gone i = 0 <;> by_cases b : later i = 0 <;> simp [a, b]

theorem ColdWildcardLookups.left_some {lookups : ColdWildcardLookups} {gone : Usize → Nat} {i : Usize}
    (some_ : lookups.left gone i ≠ .none) : gone i = 0 ∧ lookups.left gone i = lookups i := by
  unfold ColdWildcardLookups.left at some_ ⊢
  split at some_
  · rename_i none_; exact ⟨none_, by simp [none_]⟩
  · exact (some_ rfl).elim

theorem ColdWildcardLookups.left_sound {lookups : ColdWildcardLookups}
    (sound : ∀ i hop, lookups i ≠ .failed hop) (gone : Usize → Nat) : ∀ i hop, lookups.left gone i ≠ .failed hop := by
  intro i hop failed
  rw [(ColdWildcardLookups.left_some (by rw [failed]; intro h; cases h)).2] at failed
  exact sound i hop failed

theorem ColdWildcardLookups.left_nil (lookups : ColdWildcardLookups) : lookups.left (coldWildcardGone []) = lookups := by
  funext i; simp [ColdWildcardLookups.left, coldWildcardGone, coldWildcardDropsAt]

theorem coldWildcardGone_cons_fun (d : ColdWildcardManyDrop) (drops : List ColdWildcardManyDrop) :
    coldWildcardGone (d :: drops) = fun i => (if i = d.slot then 1 else 0) + coldWildcardGone drops i := by
  funext i
  unfold coldWildcardGone
  rw [coldWildcardDropsAt_cons]
  by_cases h : d.slot = i
  · subst h; simp [Nat.add_comm]
  · simp [h, Ne.symm h]

/-- A tracker left keeps its phase. -/
theorem coldWildcardAfterDrops_phases {gone : Usize → Nat} {tracked : List ColdWildcardTracked}
    (phases : ∀ t ∈ tracked, t.phase = .unchecked ∨ t.phase = .syncedHeld) :
    ∀ t ∈ coldWildcardAfterDrops gone tracked, t.phase = .unchecked ∨ t.phase = .syncedHeld := fun t ht => by
  have old := phases _ (mem_coldWildcardAfterDrops.mp ht)
  exact old

section ResolvingSyncDrops

variable {UM U P Rows Addr : Type}
private abbrev uRowsSd (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

namespace ColdWildcardFailedDrops

variable {mem : memory.Memory UM U P Rows Addr} {rows rows' : Rows}
variable {tracked tracked' : List ColdWildcardTracked} {lookups lookups' : ColdWildcardLookups}
variable {drops : List ColdWildcardManyDrop}

theorem append {later : List ColdWildcardManyDrop} {rows₁ : Rows} {tracked₁ : List ColdWildcardTracked}
    {lookups₁ : ColdWildcardLookups}
    (first : ColdWildcardFailedDrops mem rows tracked lookups drops rows₁ tracked₁ lookups₁)
    (rest : ColdWildcardFailedDrops mem rows₁ tracked₁ lookups₁ later rows' tracked' lookups') :
    ColdWildcardFailedDrops mem rows tracked lookups (drops ++ later) rows' tracked' lookups' := by
  induction first with
  | nil => exact rest
  | cons one _ ih => exact .cons one (ih rest)

/-- The trackers and lookups left, from the number of drops on each row alone. -/
theorem left_eq (gone : ColdWildcardFailedDrops mem rows tracked lookups drops rows' tracked' lookups') :
    tracked' = coldWildcardAfterDrops (coldWildcardGone drops) tracked ∧
    lookups' = lookups.left (coldWildcardGone drops) := by
  induction gone with
  | nil =>
    exact ⟨(coldWildcardAfterDrops_zero _).symm, funext fun i => by simp [ColdWildcardLookups.left, coldWildcardGone,
      coldWildcardDropsAt]⟩
  | cons first _ ih =>
    rw [ih.1, ih.2, first.trackers, first.lookupsLeft, coldWildcardAfterDrops_add, ColdWildcardLookups.left_set,
      coldWildcardGone_cons_fun]
    exact ⟨rfl, rfl⟩

/-- The `k`-th drop of a row was the wildcard tracked at index `k` of that row
before any of them, or an ordinary packet when there was none. -/
theorem occs (gone : ColdWildcardFailedDrops mem rows tracked lookups drops rows' tracked' lookups') (i : Usize) :
    (coldWildcardDropsAt drops i).map (·.occ) =
      (List.range (coldWildcardGone drops i)).map (coldWildcardOccAt tracked i) := by
  unfold coldWildcardGone
  induction gone with
  | nil => rfl
  | cons first _ ih =>
    rw [first.trackers, funext (coldWildcardOccAt_afterDrops _ _ i)] at ih
    rw [coldWildcardDropsAt_cons]
    split
    · rename_i h
      subst h
      rw [List.map_cons, ih, List.length_cons, List.range_succ_eq_map, List.map_cons, first.occ, List.map_map]
      congr 1
      refine List.map_congr_left fun k _ => ?_
      simp [coldWildcardOneGone, Nat.add_comm 1 k]
    · rename_i h
      simpa [coldWildcardOneGone, Ne.symm h] using ih

/-- A row lost nothing, and is the same, or its first entry because its lookup
had failed. No row loses two: the first drop leaves it waiting for nothing. -/
theorem row_drops (gone : ColdWildcardFailedDrops mem rows tracked lookups drops rows' tracked' lookups')
    (i : Usize) :
    (coldWildcardDropsAt drops i = [] ∧ (uRowsSd mem).row rows' i = (uRowsSd mem).row rows i) ∨
    ∃ d sock tx' es met pay, coldWildcardDropsAt drops i = [d] ∧ d.slot = i ∧
      (uRowsSd mem).row rows i = ok (some sock) ∧
      (uRowsSd mem).row rows' i = ok (some { sock with tx := tx', wait_v6 := .None }) ∧
      sock.wait_v6 = .Failed ∧
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        sock.tx (d.entry :: es) met pay ∧
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        tx' es met pay ∧
      d.report = .IpResult (some i) (.Refused .AddressUnreachable6) ∧
      ∀ occ, d.occ = some occ → ∃ hop, lookups i = .failed hop := by
  induction gone with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @cons _ _ _ _ _ _ _ _ _ d _ first _ ih =>
    rw [coldWildcardDropsAt_cons]
    by_cases h : d.slot = i
    · subst h
      rw [ite_eq_left rfl]
      obtain ⟨sock, tx', es, met, pay, read, after, failed, view, view', _⟩ := first.head
      rcases ih with ⟨none_, same_⟩ | ⟨_, sock₁, _, _, _, _, _, _, read₁, _, failed₁, _⟩
      · exact .inr ⟨d, sock, tx', es, met, pay, by rw [none_], rfl, read, same_.trans after, failed, view, view',
          first.report, first.lookup⟩
      · obtain rfl := Option.some.inj (Library.ok_inj (after.symm.trans read₁))
        cases failed₁
    · rw [ite_eq_right h]
      have other := first.other i (Ne.symm h)
      rw [first.lookupsLeft, ColdWildcardLookups.set_other _ (Ne.symm h), other] at ih
      exact ih

theorem count (gone : ColdWildcardFailedDrops mem rows tracked lookups drops rows' tracked' lookups') :
    (uRowsSd mem).count rows' = (uRowsSd mem).count rows := by
  induction gone with
  | nil => rfl
  | cons first _ ih => exact ih.trans first.count

theorem reports (gone : ColdWildcardFailedDrops mem rows tracked lookups drops rows' tracked' lookups') :
    ∀ d ∈ drops, d.report = .IpResult (some d.slot) (.Refused .AddressUnreachable6) ∧
      ∀ occ, d.occ = some occ → ∃ hop, lookups d.slot = .failed hop := by
  intro d hd
  rcases gone.row_drops d.slot with ⟨none_, _⟩ | ⟨d', _, _, _, _, _, one, _, _, _, _, _, _, report, lookup⟩
  · have : d ∈ coldWildcardDropsAt drops d.slot := List.mem_filter.mpr ⟨hd, by simp⟩
    rw [none_] at this; cases this
  · have : d ∈ coldWildcardDropsAt drops d.slot := List.mem_filter.mpr ⟨hd, by simp⟩
    rw [one] at this
    obtain rfl := List.mem_singleton.mp this
    exact ⟨report, lookup⟩

end ColdWildcardFailedDrops

end ResolvingSyncDrops

#print axioms ColdWildcardFailedDrops.left_eq
#print axioms ColdWildcardFailedDrops.occs
#print axioms ColdWildcardFailedDrops.row_drops
#print axioms ColdWildcardFailedDrops.reports

end StackGlue.Poll
