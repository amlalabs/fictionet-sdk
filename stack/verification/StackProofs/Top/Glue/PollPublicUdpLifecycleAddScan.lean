import StackProofs.Top.Glue.PollPublicUdpLifecycleReclaimTable
import FictionetStack.Groups.sockets_udp_UdpSockets_leaving

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- The entry the native scan writes when a free generation can advance. -/
def udpMintedEntry (generation : U32) (tag : U64) : sockets.UdpEntry :=
  { sockets.UdpEntry.EMPTY with generation, tag, state := .Named }

/-- A mint uses the actual post-reclaim free entry, with generation advanced
once. No transport queue or other entry is changed by this write. -/
structure UdpSlotMint (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (before after : UdpSocks) (at_ : Usize) (generation : U32) (tag : U64) : Prop where
  slots : ∃ entries entry,
    udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.entries = ok entries ∧
    entries[at_]? = some entry ∧ entry.state = .Free ∧ entry.generation < core.num.U32.MAX ∧
    generation.val = entry.generation.val + 1 ∧
    udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref after.entries =
      ok (entries.set_opt at_ (some (udpMintedEntry generation tag)))
  created : sockets.tag_of before.set generation = ok tag
  fields : after = { before with entries := after.entries, count := after.count }
  count : after.count.val = before.count.val + 1

/-- Actual visited slots in native order. Even a Full result can have
reclaimed one or more settled rows on the way. -/
inductive UdpAddScan (udp : sockets.UdpMemory UM UE U P Rows Addr) (capacity : Usize) :
    UdpSocks → Usize → core.result.Result sockets.UdpHandle sockets.Full → UdpSocks → Prop where
  | end_ {state at_} (finished : ¬ at_ < capacity) : UdpAddScan udp capacity state at_ (.Err ()) state
  | passed {before mid next after at_ nextIndex answer}
      (inside : at_ < capacity) (advance : at_ + 1#usize = ok nextIndex)
      (reclaim : sockets.udp.UdpSockets.free_if_settled udp before at_ = ok mid)
      (read : ∃ entries entry, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref mid.entries = ok entries ∧
        entries[at_]? = some entry ∧ (entry.state ≠ .Free ∨ ¬ entry.generation < core.num.U32.MAX) ∧
        udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref next.entries = ok entries)
      (fields : next = { mid with entries := next.entries })
      (tail : UdpAddScan udp capacity next nextIndex answer after) :
      UdpAddScan udp capacity before at_ answer after
  | unrepresentable {before mid next after at_ nextIndex answer generation tag}
      (inside : at_ < capacity) (advance : at_ + 1#usize = ok nextIndex)
      (reclaim : sockets.udp.UdpSockets.free_if_settled udp before at_ = ok mid)
      (width : sockets.row_u32 at_ = ok none)
      (mint : UdpSlotMint udp mid next at_ generation tag)
      (tail : UdpAddScan udp capacity next nextIndex answer after) :
      UdpAddScan udp capacity before at_ answer after
  | returned {before mid after at_ generation tag row}
      (inside : at_ < capacity)
      (reclaim : sockets.udp.UdpSockets.free_if_settled udp before at_ = ok mid)
      (width : sockets.row_u32 at_ = ok (some row))
      (mint : UdpSlotMint udp mid after at_ generation tag) :
      UdpAddScan udp capacity before at_ (.Ok ⟨tag, row⟩) after

private def scan (udp : sockets.UdpMemory UM UE U P Rows Addr) (capacity : Usize) (id : U32)
    (before : UdpSocks) (at_ : Usize) : Result (core.result.Result sockets.UdpHandle sockets.Full × UdpSocks) := do
  let (answer, set, native, entries, count, queueEntries, queueBytes, limit4, limit6) ←
    sockets.udp.UdpSockets.add_loop udp before.set before.udp before.entries before.count
      before.queue_entries before.queue_bytes before.payload4_max before.payload6_max id capacity at_
  ok (answer, ⟨set, native, entries, count, queueEntries, queueBytes, limit4, limit6⟩)

private theorem add_val_of_ok {ty : UScalarTy} {x y z : UScalar ty} (run : x + y = ok z) :
    z.val = x.val + y.val := by
  have exact := UScalar.add_equiv x y
  rw [run] at exact
  exact exact.2.1

private theorem table_entry_at
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {state : UdpSocks} {capacity slot : Usize}
    (table : UdpSocketOccupiedTable udp state capacity) (inside : slot < capacity) :
    ∃ entries entry, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref state.entries = ok entries ∧
      entries[slot]? = some entry := by
  obtain ⟨entries, read, length, _, _⟩ := table.backing
  have bound : slot.val < entries.val.length := by rw [← Slice.length, length]; exact inside
  exact ⟨entries, entries.val[slot.val], read, by
    rw [slice_getElem?_eq_val, List.getElem?_eq_getElem bound]⟩

private theorem UdpSlotMint.keeps_occupancy
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpSocks} {capacity slot : Usize}
    {generation : U32} {tag : U64} (table : UdpSocketOccupiedTable udp before capacity)
    (mint : UdpSlotMint udp before after slot generation tag) : UdpSocketOccupiedTable udp after capacity := by
  obtain ⟨entries, entry, read, found, free, _, gen, returned⟩ := mint.slots
  have set := congrArg sockets.udp.UdpSockets.set mint.fields
  have rows := congrArg (fun us => us.udp.rows) mint.fields
  have nonzero : generation ≠ 0#u32 := by intro zero; rw [zero] at gen; simp at gen
  refine table.write_slot read found returned (by rw [rows]) (fun _ _ => by rw [rows]) set ?_ ?_
  · simp [udpEntryOccupied, udpMintedEntry, free, mint.count]
  · exact ⟨nonzero, set.symm ▸ mint.created, tag_of_ne_zero mint.created nonzero⟩

private theorem scan_exact
    {udp : sockets.UdpMemory UM UE U P Rows Addr} (rows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {capacity : Usize} {id : U32} {before after : UdpSocks} {at_ : Usize}
    {answer : core.result.Result sockets.UdpHandle sockets.Full}
    (table : UdpSocketOccupiedTable udp before capacity) (set : before.set = id)
    (native : scan udp capacity id before at_ = ok (answer, after)) :
    UdpAddScan udp capacity before at_ answer after ∧ UdpSocketOccupiedTable udp after capacity := by
  generalize measureEq : capacity.val - at_.val = measure
  induction measure using Nat.strong_induction_on generalizing before after at_ answer with
  | h measure ih =>
      unfold scan sockets.udp.UdpSockets.add_loop at native
      by_cases inside : at_ < capacity
      · simp only [inside, ↓reduceIte, Std.bind_assoc] at native
        obtain ⟨mid, reclaim, native⟩ := Library.bind_ok_inv native
        obtain ⟨oldEntries, oldEntry, oldRead, oldFound⟩ := table_entry_at table inside
        obtain ⟨_, _, reclaimed⟩ := udpSockets_reclaim_exact rows entriesLaw oldRead oldFound reclaim
        have midTable := reclaimed.preserves_occupancy table oldRead oldFound
        have midSet : mid.set = id := by
          cases reclaimed with
          | kept _ same => simpa only [same] using set
          | freed _ _ fields _ _ _ => exact (congrArg sockets.udp.UdpSockets.set fields).trans set
        obtain ⟨entries, entry, entriesRead, entryRead⟩ := table_entry_at midTable inside
        obtain ⟨seen, back, sameRead, readMut, lens⟩ := entriesLaw mid.entries
        obtain rfl := Library.ok_inj (entriesRead.symm.trans sameRead)
        rw [readMut, Std.bind_ok] at native
        simp only [core.slice.Slice.get_mut, Std.bind_assoc, Std.bind_ok, uncurry_apply_pair, entryRead] at native
        have bound := (List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val entries at_).symm ▸ entryRead)).1
        have sameWrite : entries.set_opt at_ (some entry) = entries := by
          apply Slice.ext
          have old : entries.val[at_.val]'bound = entry :=
            (List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val entries at_).symm ▸ entryRead)).2
          rw [Slice.set_opt_val_eq, list_set_opt_some, ← old, List.set_getElem_self]
        let unchanged : UdpSocks := { mid with entries := back (entries.set_opt at_ (some entry)) }
        have noWrite : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref unchanged.entries = ok entries := by
          change udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref
            (back (entries.set_opt at_ (some entry))) = ok entries
          rw [sameWrite]
          exact lens entries rfl
        have unchangedTable : UdpSocketOccupiedTable udp unchanged capacity := by
          obtain ⟨seen, ref, len, count, facts⟩ := midTable.backing
          have same := Library.ok_inj (ref.symm.trans entriesRead)
          subst seen
          exact ⟨midTable.rowCount, entries, noWrite, len, count, facts⟩
        have passed : ∀ reason : entry.state ≠ .Free ∨ ¬ entry.generation < core.num.U32.MAX,
            ∀ nextIndex : Usize, at_ + 1#usize = ok nextIndex →
            scan udp capacity id unchanged nextIndex = ok (answer, after) →
            UdpAddScan udp capacity before at_ answer after ∧ UdpSocketOccupiedTable udp after capacity := by
          intro reason nextIndex advance tail
          have advanced := add_val_of_ok advance
          change nextIndex.val = at_.val + 1 at advanced
          have lt : capacity.val - nextIndex.val < measure := by
            change at_.val < capacity.val at inside
            omega
          obtain ⟨scan, checked⟩ := ih _ lt unchangedTable midSet tail rfl
          exact ⟨.passed inside advance reclaim ⟨entries, entry, entriesRead, entryRead, reason, noWrite⟩ rfl scan,
            checked⟩
        cases state : entry.state with
        | Named | Leaving =>
            simp only [state, Bool.false_eq_true, ↓reduceIte, Std.bind_assoc, Std.bind_ok] at native
            obtain ⟨nextIndex, advance, tail⟩ := Library.bind_ok_inv native
            exact passed (.inl (by rw [state]; intro eq; cases eq)) nextIndex advance tail
        | Free =>
            simp only [state, ↓reduceIte, Std.bind_ok] at native
            by_cases openGeneration : entry.generation < core.num.U32.MAX
            · rw [ite_eq_left openGeneration] at native
              simp only [Std.bind_assoc] at native
              obtain ⟨generation, generated, native⟩ := Library.bind_ok_inv native
              obtain ⟨tag, tagged, native⟩ := Library.bind_ok_inv native
              obtain ⟨count, counted, native⟩ := Library.bind_ok_inv native
              obtain ⟨row, rowWidth, native⟩ := Library.bind_ok_inv native
              let newEntries := entries.set_opt at_ (some (udpMintedEntry generation tag))
              let next : UdpSocks := { mid with entries := back newEntries, count }
              have minted : UdpSlotMint udp mid next at_ generation tag := by
                refine ⟨⟨entries, entry, entriesRead, entryRead, state, openGeneration, add_val_of_ok generated,
                  lens newEntries (by simp [newEntries, Slice.length, Slice.set_opt_val_eq])⟩, ?_, rfl, add_val_of_ok counted⟩
                rwa [midSet]
              have checked := minted.keeps_occupancy midTable
              cases row with
              | none =>
                  simp only [Std.bind_assoc] at native
                  obtain ⟨nextIndex, advance, tail⟩ := Library.bind_ok_inv native
                  have advanced := add_val_of_ok advance
                  change nextIndex.val = at_.val + 1 at advanced
                  have lt : capacity.val - nextIndex.val < measure := by
                    change at_.val < capacity.val at inside
                    omega
                  obtain ⟨scan, reached⟩ := ih _ lt checked midSet tail rfl
                  exact ⟨.unrepresentable inside advance reclaim rowWidth minted scan, reached⟩
              | some row =>
                  have result : ok (.Ok ⟨tag, row⟩, next) = ok (answer, after) := by
                    simpa only [Std.bind_ok, uncurry_apply_pair, newEntries, next, udpMintedEntry] using native
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj result)
                  exact ⟨.returned inside reclaim rowWidth minted, checked⟩
            · rw [ite_eq_right openGeneration] at native
              simp only [Std.bind_assoc] at native
              obtain ⟨nextIndex, advance, tail⟩ := Library.bind_ok_inv native
              exact passed (.inr openGeneration) nextIndex advance tail
      · simp only [inside, ↓reduceIte, Std.bind_ok, uncurry_apply_pair] at native
        have returned : ok (.Err (), before) = ok (answer, after) := by cases before; exact native
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj returned)
        exact ⟨.end_ inside, table⟩

/-- The actual ordinary add, including each exact reclaim the native loop
visited and the unchanged physical row capacity of the returned table. -/
theorem udpSockets_add_native_exact
    {udp : sockets.UdpMemory UM UE U P Rows Addr} (rows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {capacity : Usize} {before after : UdpSocks} {answer : core.result.Result sockets.UdpHandle sockets.Full}
    (table : UdpSocketOccupiedTable udp before capacity)
    (run : sockets.udp.UdpSockets.add udp before = ok (answer, after)) :
    UdpAddScan udp capacity before 0#usize answer after ∧ UdpSocketOccupiedTable udp after capacity := by
  unfold sockets.udp.UdpSockets.add sockets.udp.UdpSockets.rows at run
  rw [table.rowCount, Std.bind_ok] at run
  exact scan_exact rows entriesLaw table rfl run

#print axioms udpSockets_add_native_exact

end StackGlue.Poll
