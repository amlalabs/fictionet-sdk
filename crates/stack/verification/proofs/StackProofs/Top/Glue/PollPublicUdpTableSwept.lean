import StackProofs.Effect.Sockets.UdpTableReused
import StackProofs.Top.Glue.PollPublicUdpLifecycleOccupancyWrite

/-! # A table whose closed sockets left their rows

Each closed socket that is left has something to send. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage StackEffect
open StackEffect.StorageSliceVec (UdpMemoryLaws UdpStorageLaws)

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- `free_if_settled` keeps what is known of the entries. -/
theorem _root_.StackEffect.UdpSettled.occupied {before after : UdpSocks} {capacity slot : Usize}
    {entries : Slice sockets.UdpEntry} (rows : RowsLawful (udpRowsOf udp))
    (table : UdpSocketOccupiedTable udp before capacity)
    (read : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.entries = ok entries)
    (settled : UdpSettled udp before entries slot after) : UdpSocketOccupiedTable udp after capacity := by
  cases settled with
  | kept => exact table
  | freed was leaving idle settled left =>
    obtain ⟨_, again, length, _, facts⟩ := table.backing
    cases Library.ok_inj (again.symm.trans read)
    have fact := facts slot _ (length ▸ (List.getElem?_eq_some_iff.mp was).1) was
    rw [leaving] at fact
    have reused := settled.reused idle
    refine table.write_slot read was left reused.count (fun _ => settled.others) rfl ?_ ?_ (fun _ sock now => ?_)
      ⟨fact.2.1, fun sock now => ?_⟩
    · simp [udpEntryOccupied, leaving, Library.usize_saturating_sub_val]
    · simp [udpEntryLeaving, leaving, Library.usize_saturating_sub_val]
    all_goals obtain ⟨old, readOld, one⟩ := reused.back rows now
    · exact one.port.trans (table.unbound _ read slot _ was (by rw [leaving]; nofun) old readOld)
    · exact one.idle (idle old readOld)

/-- New queues for a row keep it. -/
theorem UdpSocketOccupiedTable.rows_reused {before : UdpSocks} {capacity : Usize}
    {host : fictionet_layer_udp.Udp UM U P Rows Addr} (rows : RowsLawful (udpRowsOf udp))
    (table : UdpSocketOccupiedTable udp before capacity) (reused : UdpRowsReused udp before.udp.rows host.rows) :
    UdpSocketOccupiedTable udp { before with udp := host } capacity where
  rowCount := reused.count.trans table.rowCount
  backing := by
    obtain ⟨entries, read, length, count, facts⟩ := table.backing
    refine ⟨entries, read, length, count, fun i entry inside found => ?_⟩
    have fact := facts i entry inside found
    cases state : entry.state with
    | Named | Leaving => rw [state] at fact; exact fact
    | Free =>
      rw [state] at fact
      refine ⟨fact.1, fun sock now => ?_⟩
      obtain ⟨old, was, one⟩ := reused.back rows now
      exact one.idle (fact.2 old was)
  few := table.few
  leaving := table.leaving
  unbound entries read i entry found unnamed sock now := by
    obtain ⟨old, was, one⟩ := reused.back rows now
    exact one.port.trans (table.unbound entries read i entry found unnamed old was)

variable (layer : UdpStorageLaws (udpMemOf udp))
  (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
    udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) (memory : UdpMemoryLaws udp)
include layer entriesLaw memory

/-- Rows left one after the other. -/
private theorem freed_many {before after : UdpSocks} {capacity : Usize} (table : UdpSocketOccupiedTable udp before capacity)
    (steps : Relation.ReflTransGen (fun a b => ∃ at_, sockets.udp.UdpSockets.free_if_settled udp a at_ = ok b) before after) :
    UdpSocketOccupiedTable udp after capacity ∧ (before.leaving = 0#usize → after = before) := by
  induction steps with
  | refl => exact ⟨table, fun _ => rfl⟩
  | tail _ step ih =>
    obtain ⟨occupied, same⟩ := ih
    obtain ⟨at_, step⟩ := step
    obtain ⟨entries, _, read, again, settled⟩ := udpSockets_free_if_settled_spec layer entriesLaw memory _ at_
    cases Library.ok_inj (step.symm.trans again)
    refine ⟨settled.occupied layer.rows occupied read, fun none_ => ?_⟩
    cases settled with
    | kept => exact same none_
    | freed was leaving =>
      cases same none_
      have none_ := (table.leaving entries read).symm.trans (congrArg UScalar.val none_)
      have := List.countP_eq_zero.mp none_ _ (List.mem_of_getElem? was)
      simp [udpEntryLeaving, leaving] at this

/-- The sweep answers. -/
theorem udpSockets_sweep_leaving_table {before : UdpSocks} {capacity : Usize}
    (table : UdpSocketOccupiedTable udp before capacity) : ∃ after,
    sockets.udp.UdpSockets.sweep_leaving udp before = ok after ∧ UdpSwept udp before after ∧
      UdpTableReused udp before after ∧ UdpSocketOccupiedTable udp after capacity ∧ ∀ i, UdpLeavingWaits udp after i := by
  obtain ⟨after, ran, steps, waits⟩ := udpSockets_sweep_leaving_spec layer entriesLaw memory (before := before) table.rowCount
  obtain ⟨occupied, same⟩ := freed_many layer entriesLaw memory table steps
  have swept : UdpSwept udp before after := by
    unfold UdpSwept
    split
    · exact ran
    · next none_ =>
      rw [same (UScalar.eq_of_val_eq (Nat.eq_zero_of_not_pos none_))]
  refine ⟨after, ran, swept, swept.reused layer entriesLaw memory, occupied, fun i entries e read found => ?_⟩
  obtain ⟨_, again, length, -⟩ := occupied.backing
  cases Library.ok_inj (read.symm.trans again)
  exact waits i (length ▸ (List.getElem?_eq_some_iff.mp found).1) entries e read found

/-- What the sweep before an open, or at the end of a poll, left. -/
theorem _root_.StackEffect.UdpSwept.table {before after : UdpSocks} {capacity : Usize} (swept : UdpSwept udp before after)
    (table : UdpSocketOccupiedTable udp before capacity) :
    sockets.udp.UdpSockets.sweep_leaving udp before = ok after ∧ UdpTableReused udp before after ∧
      UdpSocketOccupiedTable udp after capacity ∧ ∀ i, UdpLeavingWaits udp after i := by
  obtain ⟨_, ran, again, facts⟩ := udpSockets_sweep_leaving_table layer entriesLaw memory table
  cases Library.ok_inj (swept.symm.trans again)
  exact ⟨ran, facts⟩

end StackGlue.Poll
