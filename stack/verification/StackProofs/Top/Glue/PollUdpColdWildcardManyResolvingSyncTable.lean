import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingSyncDrops
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingSyncCheck

/-! # The native rows over one slow sync while cold wildcards wait

`udpSyncedTable_of_steps` reads each drop's row and entry and not which wildcard
it was. So the failed heads are given to it with that name taken off. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsSb (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

private def unnamed (d : ColdWildcardManyDrop) : ColdWildcardManyDrop := { d with occ := none }

private theorem unnamed_at (drops : List ColdWildcardManyDrop) (i : Usize) :
    coldWildcardDropsAt (drops.map unnamed) i = (coldWildcardDropsAt drops i).map unnamed := by
  unfold coldWildcardDropsAt
  rw [List.filter_map]; rfl

private theorem ColdWildcardFailedDrops.unnamed {mem : memory.Memory UM U P Rows Addr} (z4 z6 : Usize)
    {rows rows' : Rows} {tracked tracked' : List ColdWildcardTracked} {lookups lookups' : ColdWildcardLookups}
    {drops : List ColdWildcardManyDrop}
    (gone : ColdWildcardFailedDrops mem rows tracked lookups drops rows' tracked' lookups') :
    ColdWildcardDrops mem z4 z6 rows [] (drops.map Poll.unnamed) rows' [] := by
  induction gone with
  | nil => exact .nil _ _
  | cons first _ ih =>
    obtain ⟨sock, tx', es, met, pay, read, after, failed, view, view', _⟩ := first.head
    exact .cons ⟨⟨sock, tx', es, met, pay, read, after, .unresolved failed rfl first.report, view, view',
      fun _ h => by cases h⟩, first.other, first.count, rfl, rfl⟩ ih

private theorem ColdWildcardDrops.unnamed {mem : memory.Memory UM U P Rows Addr} {z4 z6 : Usize}
    {rows rows' : Rows} {tracked tracked' : List ColdWildcardTracked}
    {drops : List ColdWildcardManyDrop}
    (gone : ColdWildcardDrops mem z4 z6 rows tracked drops rows' tracked') :
    ColdWildcardDrops mem z4 z6 rows [] (drops.map Poll.unnamed) rows' [] := by
  induction gone with
  | nil => exact .nil _ _
  | cons first _ ih =>
    obtain ⟨sock, tx', es, met, pay, read, after, cause, view, view', _⟩ := first.head
    refine .cons ⟨⟨sock, tx', es, met, pay, read, after, ?_, view, view', fun _ h => by cases h⟩, first.other,
      first.count, rfl, rfl⟩ ih
    cases cause with
    | unfit a b c => exact .unfit a b c
    | unresolved a _ c => exact .unresolved a rfl c

/-- `udpSyncedTable_of_steps` with a first drain that may take wildcards. -/
theorem udpSyncedTable_of_failed {mem : memory.Memory UM U P Rows Addr} {b4 b6 : Usize}
    {s drained checked next : UdpState} {rows₁ : Rows} {live : UdpLiveCfg}
    {tracked tracked₁ tracked₁' tracked₂ : List ColdWildcardTracked} {lookups lookups₁ : ColdWildcardLookups}
    {pre post : List ColdWildcardManyDrop}
    (first : ColdWildcardFailedDrops mem s.rows tracked lookups pre rows₁ tracked₁ lookups₁)
    (second : ColdWildcardDrops mem b4 b6 rows₁ tracked₁' post drained.rows tracked₂)
    (installed : drained = { s with
      rows := drained.rows, source4 := drained.source4, source6 := live.s6
      addresses := drained.addresses, size4_max := live.z4, size6_max := live.z6
      send_error := none, send_error_at := drained.send_error_at })
    (source4 : UdpEffect.source4Of drained.source4 live.addrs = live.s4)
    (reads : UdpEffect.ReadsAs mem.AddressListInst drained.addresses live.addrs)
    (check : UdpTableChecked mem live.addrs drained checked)
    (unblocked : UdpUnblocked mem checked next) :
    UdpSyncedTable mem live (pre ++ post) s next := by
  have table := udpSyncedTable_of_steps (first.unnamed b4 b6) second.unnamed installed source4 reads check unblocked
  rw [← List.map_append] at table
  refine { table with row := fun i sock es met pay read view => ?_ }
  obtain ⟨sock', left, es', met', there, split, view', checks, fields, quiet⟩ := table.row i sock es met pay read view
  rw [unnamed_at] at split quiet
  exact ⟨sock', left, es', met', there, by rw [split, List.map_map]; rfl, view', checks, fields,
    fun none_ => quiet (by rw [none_]; rfl)⟩

/-- A row that lost an entry waits for nothing. -/
private theorem ColdWildcardDrops.waits_none {mem : memory.Memory UM U P Rows Addr} {z4 z6 : Usize}
    {rows rows' : Rows} {tracked tracked' : List ColdWildcardTracked}
    {drops : List ColdWildcardManyDrop}
    (gone : ColdWildcardDrops mem z4 z6 rows tracked drops rows' tracked') {i : Usize}
    (some_ : coldWildcardDropsAt drops i ≠ [] ∨
      ∃ sock, (uRowsSb mem).row rows i = ok (some sock) ∧ sock.wait_v6 = .None) :
    ∃ sock, (uRowsSb mem).row rows' i = ok (some sock) ∧ sock.wait_v6 = .None := by
  induction gone with
  | nil => exact some_.elim (fun h => (h rfl).elim) id
  | @cons _ _ _ _ _ _ d _ first _ ih =>
    by_cases h : d.slot = i
    · subst h
      obtain ⟨_, _, _, _, _, _, after, _⟩ := first.head
      exact ih (.inr ⟨_, after, rfl⟩)
    · refine ih (some_.imp (fun ne => ?_) fun ⟨sock, read, wait⟩ => ⟨sock, (first.other i (Ne.symm h)).trans read, wait⟩)
      rwa [coldWildcardDropsAt_cons, ite_eq_right h] at ne

/-- The wait each row returned with, from the native stages. -/
theorem coldWildcardResolving_sync_waits {mem : memory.Memory UM U P Rows Addr} {b4 b6 : Usize}
    {s drained checked next : UdpState} {rows₁ : Rows} {a : UdpEffect.AddressLists}
    {tracked tracked₁ tracked₁' tracked₂ : List ColdWildcardTracked} {lookups lookups₁ : ColdWildcardLookups}
    {pre post : List ColdWildcardManyDrop}
    (first : ColdWildcardFailedDrops mem s.rows tracked lookups pre rows₁ tracked₁ lookups₁)
    (second : ColdWildcardDrops mem b4 b6 rows₁ tracked₁' post drained.rows tracked₂)
    (check : UdpTableChecked mem a drained checked) (unblocked : UdpUnblocked mem checked next)
    (i : Usize) (sock sock' : Socket U P) (read : (uRowsSb mem).row s.rows i = ok (some sock))
    (after : (uRowsSb mem).row next.rows i = ok (some sock')) :
    sock'.wait_v6 = if coldWildcardGone (pre ++ post) i = 0 then sock.wait_v6 else .None := by
  -- The last two calls keep the wait of the row the drains left.
  have last : ∀ old, (uRowsSb mem).row drained.rows i = ok (some old) → sock'.wait_v6 = old.wait_v6 := by
    intro old here
    obtain ⟨new, _, there, one⟩ := check.row i old here
    rw [unblocked.row, there, Std.bind_ok, Option.map_some] at after
    obtain rfl := Option.some.inj (Library.ok_inj after)
    exact one.wait
  rw [coldWildcardGone_append]
  by_cases post_ : coldWildcardDropsAt post i = []
  · have same_ := second.table.2 i post_
    rw [show coldWildcardGone post i = 0 by unfold coldWildcardGone; rw [post_]; rfl, Nat.add_zero]
    rcases first.row_drops i with ⟨none_, same₁⟩ | ⟨d, _, _, _, _, _, one, _, _, gone, _⟩
    · rw [show coldWildcardGone pre i = 0 by unfold coldWildcardGone; rw [none_]; rfl, ite_eq_left rfl]
      exact last sock (same_.trans (same₁.trans read))
    · rw [show coldWildcardGone pre i = 1 by unfold coldWildcardGone; rw [one]; rfl, ite_eq_right (by simp)]
      exact last _ (same_.trans gone)
  · obtain ⟨old, here, wait⟩ := second.waits_none (.inl post_)
    have : 0 < coldWildcardGone post i := List.length_pos_iff.mpr post_
    rw [ite_eq_right (by omega), last old here, wait]

/-! ## Other trackers at the same places -/

theorem ColdWildcardFailedDrops.retrack {mem : memory.Memory UM U P Rows Addr}
    {rows rows' : Rows} {tracked tracked' other : List ColdWildcardTracked} {lookups lookups' : ColdWildcardLookups}
    {drops : List ColdWildcardManyDrop}
    (gone : ColdWildcardFailedDrops mem rows tracked lookups drops rows' tracked' lookups')
    (same_ : ∀ i k, coldWildcardOccAt other i k = coldWildcardOccAt tracked i k) :
    ColdWildcardFailedDrops mem rows other lookups drops rows'
      (coldWildcardAfterDrops (coldWildcardGone drops) other) lookups' := by
  suffices h : ∃ last, ColdWildcardFailedDrops mem rows other lookups drops rows' last lookups' by
    obtain ⟨last, h⟩ := h
    rw [← h.left_eq.1]; exact h
  induction gone generalizing other with
  | nil => exact ⟨_, .nil _ _ _⟩
  | cons first _ ih =>
    obtain ⟨last, rest⟩ := ih (other := coldWildcardAfterDrops (coldWildcardOneGone _) other) fun i k => by
      rw [first.trackers, coldWildcardOccAt_afterDrops, coldWildcardOccAt_afterDrops]; exact same_ _ _
    exact ⟨last, .cons { first with occ := first.occ.trans (same_ _ _).symm, trackers := rfl } rest⟩

theorem ColdWildcardDrops.retrack {mem : memory.Memory UM U P Rows Addr} {z4 z6 : Usize}
    {rows rows' : Rows} {tracked tracked' other : List ColdWildcardTracked}
    {drops : List ColdWildcardManyDrop}
    (gone : ColdWildcardDrops mem z4 z6 rows tracked drops rows' tracked')
    (same_ : ∀ i k, coldWildcardOccAt other i k = coldWildcardOccAt tracked i k) :
    ∃ last, ColdWildcardDrops mem z4 z6 rows other drops rows' last := by
  induction gone generalizing other with
  | nil => exact ⟨_, .nil _ _⟩
  | cons first _ ih =>
    obtain ⟨last, rest⟩ := ih (other := coldWildcardAfterDrops (coldWildcardOneGone _) other) fun i k => by
      rw [first.trackers, coldWildcardOccAt_afterDrops, coldWildcardOccAt_afterDrops]; exact same_ _ _
    exact ⟨last, .cons { first with occ := first.occ.trans (same_ _ _).symm, trackers := rfl } rest⟩

#print axioms udpSyncedTable_of_failed
#print axioms coldWildcardResolving_sync_waits
#print axioms ColdWildcardFailedDrops.retrack
#print axioms ColdWildcardDrops.retrack

end StackGlue.Poll
