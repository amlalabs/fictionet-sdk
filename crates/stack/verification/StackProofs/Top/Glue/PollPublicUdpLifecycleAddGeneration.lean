import StackProofs.Top.Glue.PollPublicUdpLifecycleConstruction

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

private theorem reclaim_readback
    {udp : sockets.UdpMemory UM UE U P Rows Addr} (rows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {capacity at_ : Usize} {before mid : UdpSocks}
    (table : UdpSocketOccupiedTable udp before capacity) (inside : at_ < capacity)
    (run : sockets.udp.UdpSockets.free_if_settled udp before at_ = ok mid) :
    ∃ entries finalEntries entry,
      udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.entries = ok entries ∧
      udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref mid.entries = ok finalEntries ∧
      entries[at_]? = some entry ∧
      (∃ afterEntry, finalEntries[at_]? = some afterEntry ∧ afterEntry.generation = entry.generation) ∧
      (∀ i, i ≠ at_ → finalEntries[i]? = entries[i]?) ∧
      mid.set = before.set ∧ UdpSocketOccupiedTable udp mid capacity := by
  obtain ⟨entries, read, length, _, _⟩ := table.backing
  have bound : at_.val < entries.val.length := by rw [← Slice.length, length]; exact inside
  let entry := entries.val[at_.val]
  have found : entries[at_]? = some entry := by rw [slice_getElem?_eq_val, List.getElem?_eq_getElem bound]
  obtain ⟨_, _, branch⟩ := udpSockets_reclaim_exact rows entriesLaw read found run
  have reached := branch.preserves_occupancy table read found
  cases branch with
  | kept _ same =>
      subst mid
      exact ⟨entries, entries, entry, read, read, found, ⟨entry, found, rfl⟩, fun _ _ => rfl, rfl, reached⟩
  | freed _ _ fields afterRead _ _ =>
      have set := congrArg sockets.udp.UdpSockets.set fields
      exact ⟨entries, _, entry, read, afterRead, found,
        ⟨_, slice_set_opt_some_getElem?_self _ _ _ bound, rfl⟩,
        fun i other => slice_set_opt_some_getElem?_ne _ _ _ _ (Ne.symm other), set, reached⟩

/-- Every completed add advances the original generation of its selected
slot, even when a native settled reclaim changed Leaving to Free during the
same scan. Earlier visited slots cannot alias that later selected slot. -/
structure UdpAddGenerationReadback (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (before after : UdpSocks) (capacity start : Usize) (h : sockets.UdpHandle) : Prop where
  set : after.set = before.set
  selected : ∃ (slot : Usize) (entries finalEntries : Slice sockets.UdpEntry) (entry : sockets.UdpEntry)
      (generation : U32),
    start.val ≤ slot.val ∧ slot.val < capacity.val ∧ sockets.row_u32 slot = ok (some h.row) ∧
    udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.entries = ok entries ∧
    udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref after.entries = ok finalEntries ∧
    entries[slot]? = some entry ∧ finalEntries[slot]? = some (udpMintedEntry generation h.tag) ∧
    generation.val = entry.generation.val + 1 ∧ sockets.tag_of before.set generation = ok h.tag ∧ h.tag ≠ 0#u64

theorem UdpAddScan.returned_generation
    {udp : sockets.UdpMemory UM UE U P Rows Addr} (rows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {capacity start : Usize} {before after : UdpSocks} {result : core.result.Result sockets.UdpHandle sockets.Full}
    (walk : UdpAddScan udp capacity before start result after) (table : UdpSocketOccupiedTable udp before capacity) :
    match result with
    | .Err _ => True
    | .Ok h => UdpAddGenerationReadback udp before after capacity start h := by
  induction walk with
  | end_ _ => trivial
  | @passed before mid next after at_ nextIndex answer inside advance reclaim read fields _ ih =>
      obtain ⟨original, afterReclaim, _, oldRef, midRef, _, _, frame, midSet, midTable⟩ :=
        reclaim_readback rows entriesLaw table inside reclaim
      obtain ⟨midEntries, _, thisRead, _, _, afterSkip⟩ := read
      have same := Library.ok_inj (thisRead.symm.trans midRef)
      subst midEntries
      have nextLayer := congrArg sockets.udp.UdpSockets.udp fields
      have nextSet := congrArg sockets.udp.UdpSockets.set fields
      have nextCount := congrArg sockets.udp.UdpSockets.count fields
      have nextTable : UdpSocketOccupiedTable udp next capacity := by
        obtain ⟨seen, ref, length, count, facts⟩ := midTable.backing
        have same := Library.ok_inj (ref.symm.trans midRef)
        subst seen
        exact ⟨by rw [nextLayer]; exact midTable.rowCount, afterReclaim, afterSkip, length,
          by rw [nextCount]; exact count, fun i e bound found => by rw [nextSet, nextLayer]; exact facts i e bound found⟩
      cases answer with
      | Err _ => trivial
      | Ok h =>
          have output := ih nextTable
          obtain ⟨slot, entries, final, entry, gen, bound, insideSlot, width, nextRef, finalRef, picked,
            fresh, advanced, tagged, nonzero⟩ := output.selected
          have same := Library.ok_inj (nextRef.symm.trans afterSkip)
          subst entries
          have add := UScalar.add_equiv at_ 1#usize
          rw [advance] at add
          have advanceIndex : nextIndex.val = at_.val + 1 := add.2.1
          have other : slot ≠ at_ := by intro equal; subst slot; omega
          rw [frame slot other] at picked
          rw [nextSet, midSet] at tagged
          exact ⟨output.set.trans (nextSet.trans midSet), slot, original, final, entry, gen, by omega,
            insideSlot, width, oldRef, finalRef, picked, fresh, advanced, tagged, nonzero⟩
  | @unrepresentable before mid next after at_ nextIndex answer generation tag inside advance reclaim width mint _ ih =>
      obtain ⟨original, afterReclaim, _, oldRef, midRef, _, _, frame, midSet, midTable⟩ :=
        reclaim_readback rows entriesLaw table inside reclaim
      cases answer with
      | Err _ => trivial
      | Ok h =>
          have output := ih (mint.keeps_occupancy midTable)
          obtain ⟨slot, entries, final, entry, gen, bound, insideSlot, width, nextRef, finalRef, picked,
            fresh, advanced, tagged, nonzero⟩ := output.selected
          obtain ⟨seen, current, read, _, _, _, _, wrote⟩ := mint.slots
          have same := Library.ok_inj (read.symm.trans midRef)
          subst seen
          have same := Library.ok_inj (nextRef.symm.trans wrote)
          subst entries
          have add := UScalar.add_equiv at_ 1#usize
          rw [advance] at add
          have advanceIndex : nextIndex.val = at_.val + 1 := add.2.1
          have other : slot ≠ at_ := by intro equal; subst slot; omega
          rw [slice_set_opt_some_getElem?_ne _ _ _ _ (Ne.symm other), frame slot other] at picked
          have nextSet := congrArg sockets.udp.UdpSockets.set mint.fields
          rw [nextSet, midSet] at tagged
          exact ⟨output.set.trans (nextSet.trans midSet), slot, original, final, entry, gen, by omega,
            insideSlot, width, oldRef, finalRef, picked, fresh, advanced, tagged, nonzero⟩
  | @returned before mid after at_ generation tag row inside reclaim width mint =>
      obtain ⟨original, afterReclaim, entry, oldRef, midRef, old, ⟨afterEntry, afterRead, unchangedGen⟩, _, midSet, _⟩ :=
        reclaim_readback rows entriesLaw table inside reclaim
      obtain ⟨entries, current, read, currentRead, _, _, gen, written⟩ := mint.slots
      have same := Library.ok_inj (read.symm.trans midRef)
      subst entries
      have same := Option.some.inj (currentRead.symm.trans afterRead)
      subst current
      have storageBound := (List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val afterReclaim at_).symm ▸ afterRead)).1
      have final := slice_set_opt_some_getElem?_self afterReclaim at_ (udpMintedEntry generation tag) storageBound
      have nextSet := congrArg sockets.udp.UdpSockets.set mint.fields
      have nonzero : generation ≠ 0#u32 := by intro zero; rw [zero] at gen; simp at gen
      have tagged := mint.created
      rw [midSet] at tagged
      exact ⟨nextSet.trans midSet, at_, original, _, entry, generation, le_rfl, inside, width, oldRef, written,
        old, final, gen.trans (congrArg (·.val + 1) unchangedGen), tagged, tag_of_ne_zero tagged nonzero⟩

#print axioms UdpAddScan.returned_generation

end StackGlue.Poll
