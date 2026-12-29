import StackProofs.Top.Glue.PollReturnsAsk
import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollPublicUdpTableAdd

/-! # `add_udp` returns

The table counts the entries in use. So where the scan finds a free entry the count is below the
number of entries, and one more fits. The scan frees a leaving row on the way, which keeps this. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

private theorem tag_of_returns (set generation : U32) : ∃ tag, sockets.tag_of set generation = ok tag := by
  unfold sockets.tag_of
  simp only [lift, Std.bind_ok]
  obtain ⟨_, shifts, _, _⟩ := Library.ok_of_spec
    (U64.ShiftLeft_IScalar_spec (x := UScalar.cast .U64 set) (y := 32#i32) (by decide) (by decide))
  simp only [shifts, Std.bind_ok]
  exact ⟨_, rfl⟩

private theorem free_if_settled_returns (rows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {table : UdpSocks} {slot : Usize} {entries : Slice sockets.UdpEntry} {entry : sockets.UdpEntry}
    (read : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref table.entries = ok entries)
    (picked : entries[slot]? = some entry) :
    ∃ after, sockets.udp.UdpSockets.free_if_settled udp table slot = ok after := by
  unfold sockets.udp.UdpSockets.free_if_settled
  rw [udpSockets_leaving_of_entry read picked, Std.bind_ok]
  cases entry.state with
  | Free | Named => exact ⟨_, rfl⟩
  | Leaving =>
    obtain ⟨row, _, rowRead, rowMut⟩ := rows.1 table.udp.rows slot
    obtain ⟨seen, _, readSeen, mutate, _⟩ := entriesLaw table.entries
    obtain rfl := Library.ok_inj (readSeen.symm.trans read)
    simp only [↓reduceIte, sockets.udp.UdpSockets.tx_len, rowRead, Std.bind_ok]
    cases row <;> simp only [Std.bind_ok] <;> split <;> first
      | exact ⟨_, rfl⟩
      | (simp only [rowMut, mutate, core.slice.Slice.get_mut, picked, lift, Std.bind_ok, uncurry_apply_pair]
         exact ⟨_, rfl⟩)

private theorem add_loop_returns (rowsLaw : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) (id : U32) (capacity : Usize) :
    ∀ (left : Nat) (table : UdpSocks) (at_ : Usize), capacity.val - at_.val ≤ left →
      UdpSocketOccupiedTable udp table capacity → table.set = id →
      ∃ r, sockets.udp.UdpSockets.add_from_loop udp table.set table.udp table.entries table.count table.queue_entries
        table.queue_bytes at_ id capacity = ok r := by
  intro left
  induction left with
  | zero =>
    intro table at_ bound _ _
    rw [sockets.udp.UdpSockets.add_from_loop.eq_def, ite_eq_right (by
      intro less; change at_.val < capacity.val at less; omega)]
    exact ⟨_, rfl⟩
  | succ left ih =>
    intro before at_ bound occupied same
    rw [sockets.udp.UdpSockets.add_from_loop.eq_def]
    split
    case isFalse => exact ⟨_, rfl⟩
    case isTrue less =>
    have less : at_.val < capacity.val := less
    obtain ⟨next, adds, sum⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
    have closer : capacity.val - next.val ≤ left := by rw [sum]; change capacity.val - (at_.val + 1) ≤ left; omega
    have at_entry : ∀ {one : UdpSocks}, UdpSocketOccupiedTable udp one capacity → ∃ entries entry,
        udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref one.entries = ok entries ∧
          entries[at_]? = some entry := by
      intro one table
      obtain ⟨entries, read, length, _, _⟩ := table.backing
      have inside : at_.val < entries.val.length := by rw [← Slice.length, length]; exact less
      exact ⟨entries, entries.val[at_.val], read, by rw [slice_getElem?_eq_val, List.getElem?_eq_getElem inside]⟩
    obtain ⟨entries₀, entry₀, read₀, picked₀⟩ := at_entry occupied
    obtain ⟨mid, frees⟩ := free_if_settled_returns rowsLaw entriesLaw read₀ picked₀
    obtain ⟨_, _, exactStep⟩ := udpSockets_reclaim_exact rowsLaw entriesLaw read₀ picked₀ frees
    have midTable := exactStep.preserves_occupancy occupied read₀ picked₀
    have midSet : mid.set = id := by
      cases exactStep with
      | kept _ kept => rw [kept]; exact same
      | freed _ _ fields _ _ _ => exact (congrArg sockets.udp.UdpSockets.set fields).trans same
    obtain ⟨entries, entry, read, picked⟩ := at_entry midTable
    obtain ⟨_, back, readAgain, borrow, written⟩ := entriesLaw mid.entries
    obtain rfl := Library.ok_inj (read.symm.trans readAgain)
    simp only [show sockets.udp.UdpSockets.free_if_settled udp
      { set := before.set, udp := before.udp, entries := before.entries, count := before.count,
        queue_entries := before.queue_entries, queue_bytes := before.queue_bytes } at_ = ok mid from frees,
      Std.bind_ok, borrow, uncurry_apply_pair, core.slice.Slice.get_mut, picked, adds]
    have inside := (List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val entries at_).symm ▸ picked)).1
    have old := (List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val entries at_).symm ▸ picked)).2
    have rewritten : entries.set_opt at_ (some entry) = entries := by
      apply Slice.ext
      rw [Slice.set_opt_val_eq, list_set_opt_some, ← old, List.set_getElem_self]
    have skips := ih { mid with entries := back (entries.set_opt at_ (some entry)) } next closer (by
      obtain ⟨seen, ref, length, count, facts⟩ := midTable.backing
      obtain rfl := Library.ok_inj (ref.symm.trans read)
      exact ⟨midTable.rowCount, _, by rw [rewritten]; exact written _ rfl, length, count, facts⟩) midSet
    cases state : entry.state with
    | Named | Leaving => simpa [state] using skips
    | Free =>
      simp only [Std.bind_ok, ↓reduceIte]
      split
      case isFalse => exact skips
      case isTrue young =>
      have young' : entry.generation.val < U32.max := by
        have : entry.generation.val < core.num.U32.MAX.val := young
        simpa [core.num.U32.MAX, U32.rMax, U32.max, U32.numBits] using this
      obtain ⟨generation, ages, aged⟩ := Library.ok_of_spec
        (U32.add_spec (x := entry.generation) (y := 1#u32) (by change entry.generation.val + 1 ≤ U32.max; omega))
      obtain ⟨tag, tags⟩ := tag_of_returns id generation
      obtain ⟨more, counts, moreVal⟩ := Library.ok_of_spec (Usize.add_spec (x := mid.count) (y := 1#usize) (by
        obtain ⟨seen, ref, _, count, _⟩ := midTable.backing
        obtain rfl := Library.ok_inj (read.symm.trans ref)
        have free : udpOccupiedCount entries.val < entries.val.length := by
          refine Nat.lt_of_le_of_ne List.countP_le_length fun all => ?_
          have := List.countP_eq_length.mp all _ (List.getElem_mem inside)
          rw [old] at this
          simp [udpEntryOccupied, state] at this
        have most : entries.val.length ≤ Usize.max := entries.property
        change mid.count.val + 1 ≤ Usize.max
        omega))
      obtain ⟨row, width⟩ : ∃ row, sockets.row_u32 at_ = ok row := by
        unfold sockets.row_u32
        simp only [lift, Std.bind_ok]
        split <;> exact ⟨_, rfl⟩
      simp only [ages, tags, counts, width, Std.bind_ok]
      cases row with
      | some _ => exact ⟨_, rfl⟩
      | none =>
        let minted : UdpSocks :=
          { mid with entries := back (entries.set_opt at_ (some (udpMintedEntry generation tag))), count := more }
        have mint : UdpSlotMint udp mid minted at_ generation tag :=
          ⟨⟨entries, entry, read, picked, state, young, aged, written _ (by simp [Slice.length])⟩,
            by rw [midSet]; exact tags, rfl, moreVal⟩
        exact ih minted next closer (mint.keeps_occupancy midTable) midSet

private theorem add_from_returns (rowsLaw : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) {table : UdpSocks} {capacity : Usize}
    (occupied : UdpSocketOccupiedTable udp table capacity) (start : Usize) :
    ∃ r, sockets.udp.UdpSockets.add_from udp table start = ok r := by
  obtain ⟨⟨_, _, _, _, _, _, _⟩, run⟩ := add_loop_returns rowsLaw entriesLaw table.set capacity _ table start (Nat.le_refl _) occupied rfl
  unfold sockets.udp.UdpSockets.add_from sockets.udp.UdpSockets.rows
  rw [occupied.rowCount, Std.bind_ok, run, Std.bind_ok]
  exact ⟨_, rfl⟩

theorem udpSockets_add_returns (rowsLaw : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) (law : UdpGrowLawful udp) {table : UdpSocks} {capacity : Usize}
    (occupied : UdpSocketOccupiedTable udp table capacity) : ∃ r, sockets.udp.UdpSockets.add udp table = ok r := by
  obtain ⟨⟨answer, searched⟩, search⟩ := add_from_returns rowsLaw entriesLaw occupied 0#usize
  unfold sockets.udp.UdpSockets.add sockets.udp.UdpSockets.rows
  simp only [occupied.rowCount, search, Std.bind_ok, uncurry_apply_pair]
  cases answer with
  | Ok _ =>
    simp only [core.result.Result.is_ok, Std.bind_ok, ↓reduceIte]
    exact ⟨_, rfl⟩
  | Err _ =>
    have room := (udpSockets_add_native_exact rowsLaw entriesLaw occupied search).2
    obtain ⟨more, _, grew, grown, -⟩ := udpSockets_grow_exact rowsLaw law room.rowCount
    obtain ⟨_, counted, -⟩ := grown.count room.rowCount
    simp only [core.result.Result.is_ok, Bool.false_eq_true, ↓reduceIte, grew, Std.bind_ok, uncurry_apply_pair]
    cases more with
    | false => exact ⟨_, rfl⟩
    | true => exact add_from_returns rowsLaw entriesLaw (grown.occupied room counted) capacity

variable {p : PublicProfile} {before : p.State} {model : PublicModel p}

theorem PublicReached.addUdp_returns (reached : PublicReached p before model) :
    (PublicAsk.addUdp : PublicAsk p).Returns before := by
  obtain ⟨⟨answer, table⟩, run⟩ :=
    udpSockets_add_returns p.storage.udpLayer.rows p.storage.udpEntries p.storage.udpGrow
      reached.udp.carrier.table
  refine ⟨answer, { before.sockets with udp := table }, ?_⟩
  unfold sockets.SocketSet.add_udp
  simp only [run, Std.bind_ok, uncurry_apply_pair]

#print axioms PublicReached.addUdp_returns

end StackGlue.Poll
