import StackProofs.Top.Glue.PollPublicUdpLifecycleAddScan
import StackProofs.Top.Glue.PollPublicUdpLifecycleOccupancyBridge

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- Successful add on the original no-Leaving table reads an originally
Free entry, then lands the literal fresh entry with its next generation. -/
structure UdpUnreclaimedMint (udp : sockets.UdpMemory UM UE U P Rows Addr) (before after : UdpSocks)
    (capacity start : Usize) (h : sockets.UdpHandle) : Prop where
  selected : ∃ (slot : Usize) (entries finalEntries : Slice sockets.UdpEntry)
      (oldEntry : sockets.UdpEntry) (generation : U32),
    start.val ≤ slot.val ∧ slot.val < capacity.val ∧ sockets.row_u32 slot = ok (some h.row) ∧
    udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.entries = ok entries ∧
    udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref after.entries = ok finalEntries ∧
    entries[slot]? = some oldEntry ∧ finalEntries[slot]? = some (udpMintedEntry generation h.tag) ∧
    oldEntry.state = .Free ∧ generation.val = oldEntry.generation.val + 1 ∧
    sockets.tag_of before.set generation = ok h.tag ∧ h.tag ≠ 0#u64

/-- In the original no-Leaving domain, the actual add scan never rewrites a
native UDP layer row. The selected Free slot is observed in the original
input table, including after a skip or an unrepresentable earlier mint. -/
theorem UdpAddScan.no_leaving_readback
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {capacity start : Usize}
    {before after : UdpSocks} {result : core.result.Result sockets.UdpHandle sockets.Full}
    (walk : UdpAddScan udp capacity before start result after)
    (table : UdpSocketOccupiedTable udp before capacity) (clean : UdpEntriesWithoutLeaving udp before) :
    after.udp = before.udp ∧ after.set = before.set ∧
    match result with
    | .Err _ => True
    | .Ok h => UdpUnreclaimedMint udp before after capacity start h := by
  induction walk with
  | end_ _ => exact ⟨rfl, rfl, trivial⟩
  | @passed before mid next after at_ nextIndex answer inside advance reclaim read fields _ ih =>
      have same := udpSockets_reclaim_without_leaving table clean inside reclaim
      subst mid
      obtain ⟨entries, entry, beforeRead, atRow, _, sameRead⟩ := read
      have layer := congrArg sockets.udp.UdpSockets.udp fields
      have set := congrArg sockets.udp.UdpSockets.set fields
      have keep : UdpEntriesWithoutLeaving udp next := by
        intro other ref e seen
        obtain rfl := Library.ok_inj (sameRead.symm.trans ref)
        exact clean entries beforeRead e seen
      have checked : UdpSocketOccupiedTable udp next capacity := by
        obtain ⟨old, ref, length, count, facts⟩ := table.backing
        obtain rfl := Library.ok_inj (beforeRead.symm.trans ref)
        have stillCount := congrArg sockets.udp.UdpSockets.count fields
        exact ⟨by rw [layer]; exact table.rowCount, entries, sameRead, length, by rw [stillCount]; exact count,
          fun i e bound found => by rw [layer, set]; exact facts i e bound found⟩
      obtain ⟨sameLayer, sameSet, output⟩ := ih checked keep
      refine ⟨sameLayer.trans layer, sameSet.trans set, ?_⟩
      cases answer with
      | Err _ => trivial
      | Ok h =>
          obtain ⟨slot, es, landed, e, gen, bound, insideSlot, width, readNext, readFinal, original, named,
            free, genVal, tag, nonzero⟩ := output.selected
          obtain rfl := Library.ok_inj (sameRead.symm.trans readNext)
          have moved := UScalar.add_equiv at_ 1#usize
          rw [advance] at moved
          have indexAdvance : nextIndex.val = at_.val + 1 := moved.2.1
          rw [set] at tag
          exact ⟨slot, entries, landed, e, gen, by omega, insideSlot, width, beforeRead, readFinal, original, named,
            free, genVal, tag, nonzero⟩
  | @unrepresentable before mid next after at_ nextIndex answer generation tag inside advance reclaim width mint _ ih =>
      have same := udpSockets_reclaim_without_leaving table clean inside reclaim
      subst mid
      have layer := congrArg sockets.udp.UdpSockets.udp mint.fields
      have set := congrArg sockets.udp.UdpSockets.set mint.fields
      obtain ⟨sameLayer, sameSet, output⟩ := ih (mint.keeps_occupancy table) (mint.preserves_no_leaving clean)
      refine ⟨sameLayer.trans layer, sameSet.trans set, ?_⟩
      cases answer with
      | Err _ => trivial
      | Ok h =>
          obtain ⟨slot, es, landed, e, gen, bound, insideSlot, width, readNext, readFinal, original, named,
            free, genVal, tagOf, nonzero⟩ := output.selected
          obtain ⟨entries, prior, readBefore, _, _, _, _, written⟩ := mint.slots
          obtain rfl := Library.ok_inj (readNext.symm.trans written)
          have moved := UScalar.add_equiv at_ 1#usize
          rw [advance] at moved
          have indexAdvance : nextIndex.val = at_.val + 1 := moved.2.1
          have different : at_ ≠ slot := by
            intro same
            subst slot
            omega
          rw [slice_set_opt_some_getElem?_ne _ _ _ _ different] at original
          rw [set] at tagOf
          exact ⟨slot, entries, landed, e, gen, by omega, insideSlot, width, readBefore, readFinal, original, named,
            free, genVal, tagOf, nonzero⟩
  | @returned before mid after at_ gen tag row inside reclaim width mint =>
      have same := udpSockets_reclaim_without_leaving table clean inside reclaim
      subst mid
      have layer := congrArg sockets.udp.UdpSockets.udp mint.fields
      have set := congrArg sockets.udp.UdpSockets.set mint.fields
      obtain ⟨entries, old, read, picked, free, _, next, written⟩ := mint.slots
      have bound := (List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val entries at_).symm ▸ picked)).1
      have nonzero : gen ≠ 0#u32 := by intro zero; rw [zero] at next; simp at next
      exact ⟨layer, set, ⟨at_, entries, entries.set_opt at_ (some (udpMintedEntry gen tag)), old, gen,
        le_rfl, inside, width, read, written, picked, slice_set_opt_some_getElem?_self _ _ _ bound,
        free, next, mint.created, tag_of_ne_zero mint.created nonzero⟩⟩

theorem UdpSocketTableInv.without_leaving
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {state : UdpSocks}
    (table : UdpSocketTableInv udp state) : UdpEntriesWithoutLeaving udp state := by
  intro entries ref e member
  obtain ⟨capacity, _, seen, read, length, _, facts⟩ := table.count
  obtain rfl := Library.ok_inj (ref.symm.trans read)
  obtain ⟨index, at_⟩ := List.mem_iff_getElem?.mp member
  have inside : index < capacity.val := by
    rw [← length, Slice.length]
    exact (List.getElem?_eq_some_iff.mp at_).1
  have fit : index < 2 ^ UScalarTy.Usize.numBits := by have := capacity.hBounds; omega
  let slot : Usize := Usize.ofNatCore index fit
  exact (facts slot e inside at_).1

theorem UdpSocketOccupiedTable.to_legacy
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {state : UdpSocks} {capacity : Usize}
    (table : UdpSocketOccupiedTable udp state capacity) (clean : UdpEntriesWithoutLeaving udp state) :
    UdpSocketTableInv udp state := by
  obtain ⟨entries, read, length, count, facts⟩ := table.backing
  have noLeaving := clean entries read
  refine ⟨capacity, table.rowCount, entries, read, length, count.trans (udpOccupiedCount_eq_named_of_no_leaving entries.val noLeaving),
    fun i entry inside found => ?_⟩
  have notClosing := noLeaving entry (List.mem_of_getElem? ((slice_getElem?_eq_val entries i).symm ▸ found))
  have known := facts i entry inside found
  exact ⟨notClosing, fun state => by rwa [state] at known, fun state => by rwa [state] at known⟩

#print axioms UdpAddScan.no_leaving_readback
#print axioms UdpSocketTableInv.without_leaving
#print axioms UdpSocketOccupiedTable.to_legacy

end StackGlue.Poll
