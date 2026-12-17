import StackProofs.Lemmas.EffectSupport
import StackProofs.Lemmas.StackStorageSliceVec
import StackProofs.Top.Glue.PollPublicUdpLifecycleAddScan
import StackProofs.Top.Glue.PollPublicUdpLifecycleFirstAdd
import FictionetStack.Groups.sockets_udp_UdpSockets_handle_at
import FictionetStack.Groups.sockets_udp_UdpSockets_row_of

/-! # Two native UDP adds on owned storage

The exact result of the native `UdpSockets.add` when the first row is named
and the second is free, for any storage, and the two adds in a row on an
unused owned set of two rows. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section AnyStorage

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

private theorem set_same (entries : Slice sockets.UdpEntry) (at_ : Usize) (entry : sockets.UdpEntry)
    (found : entries[at_]? = some entry) : entries.set_opt at_ (some entry) = entries := by
  have inList := (slice_getElem?_eq_val entries at_).symm ▸ found
  apply Slice.ext
  have old := (List.getElem?_eq_some_iff.mp inList).2
  rw [Slice.set_opt_val_eq, CodecMeaning.set_opt_some, ← old, List.set_getElem_self]

/-- The native scan passes a named first row, writing back what it read, and
names the free second row. -/
theorem udpSockets_add_second_free
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {before : UdpSocks} {capacity : Usize}
    {entries : Slice sockets.UdpEntry} {back : Slice sockets.UdpEntry → UE} {first entry : sockets.UdpEntry}
    {generation : U32} {tag : U64} {count : Usize}
    (rowCount : (udpRowsOf udp).count before.udp.rows = ok capacity) (room : 1#usize < capacity)
    (read : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.entries = ok entries)
    (write : udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst.as_mut before.entries = ok (entries, back))
    (keep : back entries = before.entries)
    (zero : entries[0#usize]? = some first) (named : first.state = .Named)
    (one : entries[1#usize]? = some entry) (free : entry.state = .Free)
    (below : entry.generation < core.num.U32.MAX) (bump : entry.generation + 1#u32 = ok generation)
    (tagged : sockets.tag_of before.set generation = ok tag) (oneMore : before.count + 1#usize = ok count) :
    sockets.udp.UdpSockets.add udp before = ok (.Ok ⟨tag, 1#u32⟩,
      { before with entries := back (entries.set_opt 1#usize (some (udpMintedEntry generation tag))), count }) := by
  have positive : (0#usize : Usize) < capacity := by
    change 1 < capacity.val at room
    change 0 < capacity.val
    omega
  have same : entries.set_opt 0#usize (some first) = entries := set_same entries 0#usize first zero
  have bump0 : (0#usize + 1#usize : Result Usize) = ok 1#usize := by
    obtain ⟨n, step, value⟩ := Library.ok_of_spec (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
    rwa [show n = 1#usize from UScalar.eq_of_val_eq value] at step
  have kept : ∀ (at_ : Usize) (e : sockets.UdpEntry), entries[at_]? = some e → e.state ≠ .Leaving →
      sockets.udp.UdpSockets.free_if_settled udp before at_ = ok before := by
    intro at_ e found steady
    unfold sockets.udp.UdpSockets.free_if_settled
    rw [udpSockets_leaving_of_entry read found, Std.bind_ok]
    cases state : e.state with
    | Leaving => exact (steady state).elim
    | Free | Named => rfl
  have rowOne : sockets.row_u32 1#usize = ok (some 1#u32) := by
    unfold sockets.row_u32
    simp only [lift, Std.bind_ok]
    have notGreater : ¬ (1#usize : Usize) > (UScalar.cast .Usize core.num.U32.MAX : Usize) := by scalar_tac
    rw [ite_eq_right notGreater]
    have cast : (UScalar.cast .U32 1#usize : U32) = 1#u32 := by
      apply UScalar.eq_of_val_eq
      simp [UScalar.cast_val_eq]
    rw [cast]
  unfold sockets.udp.UdpSockets.add sockets.udp.UdpSockets.rows
  rw [rowCount, Std.bind_ok]
  rw [sockets.udp.UdpSockets.add_loop]
  simp only [positive, ↓reduceIte, kept 0#usize first zero (by rw [named]; intro h; cases h), write, Std.bind_ok,
    core.slice.Slice.get_mut, uncurry_apply_pair, zero, named, Bool.false_eq_true, bump0, same, keep]
  rw [sockets.udp.UdpSockets.add_loop]
  simp only [room, ↓reduceIte, kept 1#usize entry one (by rw [free]; intro h; cases h), write, Std.bind_ok,
    core.slice.Slice.get_mut, uncurry_apply_pair, one, free, below, bump, tagged, oneMore, rowOne, udpMintedEntry]

/-- The public add is the UDP add, with every other part of the set kept. -/
theorem socketSet_add_udp_of_add {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {before : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {answer : core.result.Result sockets.UdpHandle sockets.Full} {after : UdpSocks}
    (run : sockets.udp.UdpSockets.add udp before.udp = ok (answer, after)) :
    sockets.SocketSet.add_udp tcp udp before = ok (answer, { before with udp := after }) := by
  unfold sockets.SocketSet.add_udp
  rw [run, Std.bind_ok]
  rfl

private theorem add_of_socketSet_add_udp {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {answer : core.result.Result sockets.UdpHandle sockets.Full}
    (run : sockets.SocketSet.add_udp tcp udp before = ok (answer, after)) :
    sockets.udp.UdpSockets.add udp before.udp = ok (answer, after.udp) := by
  unfold sockets.SocketSet.add_udp at run
  obtain ⟨⟨got, us⟩, added, rest⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj rest)
  exact added

/-- Two public adds in a row from an occupied table: each one's native scan,
and the table after it, with the physical capacity unchanged. -/
theorem socketSet_two_udp_adds_occupied {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr} (rows : Machines.Storage.RowsLawful (udpRowsOf udp))
    (entriesLaw : Machines.Storage.SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {ss s₁ s₂ : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {capacity : Usize}
    {a b : core.result.Result sockets.UdpHandle sockets.Full}
    (table : UdpSocketOccupiedTable udp ss.udp capacity)
    (first : sockets.SocketSet.add_udp tcp udp ss = ok (a, s₁))
    (second : sockets.SocketSet.add_udp tcp udp s₁ = ok (b, s₂)) :
    UdpAddScan udp capacity ss.udp 0#usize a s₁.udp ∧ UdpSocketOccupiedTable udp s₁.udp capacity ∧
      UdpAddScan udp capacity s₁.udp 0#usize b s₂.udp ∧ UdpSocketOccupiedTable udp s₂.udp capacity := by
  obtain ⟨scan₁, table₁⟩ := udpSockets_add_native_exact rows entriesLaw table (add_of_socketSet_add_udp first)
  obtain ⟨scan₂, table₂⟩ := udpSockets_add_native_exact rows entriesLaw table₁ (add_of_socketSet_add_udp second)
  exact ⟨scan₁, table₁, scan₂, table₂⟩

end AnyStorage

private abbrev udpMemory := vecUdpSocketsMemory .Off
private abbrev Row := Socket (alloc.vec.Vec Meta) (alloc.vec.Vec U8)
private abbrev OwnedUdp := sockets.udp.UdpSockets Unit (alloc.vec.Vec sockets.UdpEntry)
  (alloc.vec.Vec Meta) (alloc.vec.Vec U8) (alloc.vec.Vec Row) UdpAddresses

/-- Two native adds in a row: the handles returned, the entry each one wrote,
and the lookups of both handles afterwards. Nothing but the entries and the
count differs between the three states. -/
structure OwnedUdpTwoAdds (us s₁ s₂ : OwnedUdp) (a b : sockets.UdpHandle) : Prop where
  first : sockets.udp.UdpSockets.add (vecUdpSocketsMemory .Off) us = ok (.Ok a, s₁)
  second : sockets.udp.UdpSockets.add (vecUdpSocketsMemory .Off) s₁ = ok (.Ok b, s₂)
  firstRow : a.row = 0#u32
  secondRow : b.row = 1#u32
  firstTag : sockets.tag_of us.set 1#u32 = ok a.tag
  secondTag : sockets.tag_of us.set 1#u32 = ok b.tag
  firstFields : s₁ = { us with entries := s₁.entries, count := 1#usize }
  secondFields : s₂ = { us with entries := s₂.entries, count := 2#usize }
  firstEntries : s₁.entries.slice.val = [udpMintedEntry 1#u32 a.tag, sockets.UdpEntry.EMPTY]
  secondEntries : s₂.entries.slice.val = [udpMintedEntry 1#u32 a.tag, udpMintedEntry 1#u32 b.tag]

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

private theorem tag_first (id : U32) : ∃ tag, sockets.tag_of id 1#u32 = ok tag := by
  unfold sockets.tag_of
  obtain ⟨high, shift, _, _⟩ := Library.ok_of_spec
    (U64.ShiftLeft_IScalar_spec (x := UScalar.cast .U64 id) (y := 32#i32) (by decide) (by decide))
  exact ⟨high ||| (UScalar.cast .U64 1#u32),
    thenOk (by simp [lift]) (thenOk shift (thenOk (by simp [lift]) rfl))⟩

/-- An unused owned set of two rows takes two adds. What the rows hold, and
every other field, is free. -/
theorem owned_udp_two_adds (us : OwnedUdp)
    (rows : sockets.udp.UdpSockets.rows (vecUdpSocketsMemory .Off) us = ok 2#usize)
    (count : us.count = 0#usize)
    (entries : us.entries.slice.val = [sockets.UdpEntry.EMPTY, sockets.UdpEntry.EMPTY]) :
    ∃ s₁ s₂ a b, OwnedUdpTwoAdds us s₁ s₂ a b := by
  obtain ⟨tag, tagged⟩ := tag_first us.set
  let e₁ : alloc.vec.Vec sockets.UdpEntry :=
    alloc.vec.Vec.mk (us.entries.slice.set_opt 0#usize (some (udpMintedEntry 1#u32 tag)))
  let e₂ : alloc.vec.Vec sockets.UdpEntry :=
    alloc.vec.Vec.mk (e₁.slice.set_opt 1#usize (some (udpMintedEntry 1#u32 tag)))
  have values₁ : e₁.slice.val = [udpMintedEntry 1#u32 tag, sockets.UdpEntry.EMPTY] := by
    change (us.entries.slice.set_opt 0#usize _).val = _
    rw [Slice.set_opt_val_eq, CodecMeaning.set_opt_some, entries]
    rfl
  have values₂ : e₂.slice.val = [udpMintedEntry 1#u32 tag, udpMintedEntry 1#u32 tag] := by
    change (e₁.slice.set_opt 1#usize _).val = _
    rw [Slice.set_opt_val_eq, CodecMeaning.set_opt_some, values₁]
    rfl
  have empty : sockets.UdpEntry.EMPTY.state = .Free ∧ sockets.UdpEntry.EMPTY.generation = 0#u32 := by
    rw [sockets.UdpEntry.EMPTY]
    exact ⟨rfl, rfl⟩
  have below : sockets.UdpEntry.EMPTY.generation < core.num.U32.MAX := by rw [empty.2]; decide
  have bump : sockets.UdpEntry.EMPTY.generation + 1#u32 = ok 1#u32 := by
    rw [empty.2]
    obtain ⟨n, step, value⟩ := Library.ok_of_spec (U32.add_spec (x := 0#u32) (y := 1#u32) (by scalar_tac))
    rwa [show n = 1#u32 from UScalar.eq_of_val_eq value] at step
  have one : us.count + 1#usize = ok 1#usize := by
    rw [count]
    exact StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl
  let s₁ : OwnedUdp := { us with entries := e₁, count := 1#usize }
  have first := udpSockets_add_first_free (udp := udpMemory) (before := us) (entries := us.entries.slice)
    (back := alloc.vec.Vec.mk) rows (by decide) rfl rfl
    (by rw [slice_getElem?_eq_val, entries]; rfl) empty.1 below bump tagged one
  have second := udpSockets_add_second_free (udp := udpMemory) (before := s₁) (entries := e₁.slice)
    (back := alloc.vec.Vec.mk) (first := udpMintedEntry 1#u32 tag) rows (by decide) rfl rfl rfl
    (by rw [slice_getElem?_eq_val, values₁]; rfl) rfl
    (by rw [slice_getElem?_eq_val, values₁]; rfl) empty.1 below bump tagged
    (StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl)
  exact ⟨s₁, { us with entries := e₂, count := 2#usize }, ⟨tag, 0#u32⟩, ⟨tag, 1#u32⟩,
    first, second, rfl, rfl, tagged, tagged, rfl, rfl, values₁, values₂⟩

private theorem cast_row (n : Usize) (row : U32) (small : n.val < 2 ^ 32) (same : n.val = row.val) :
    (UScalar.cast .U32 n : U32) = row := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq, ← same]
  exact Nat.mod_eq_of_lt small

private theorem lookup_at (us : OwnedUdp) (n : Usize) (h : sockets.UdpHandle)
    (small : n = 0#usize ∨ n = 1#usize) (row : (UScalar.cast .U32 n : U32) = h.row)
    (read : us.entries.slice.val[n.val]? = some (udpMintedEntry 1#u32 h.tag)) :
    sockets.udp.UdpSockets.handle_at (vecUdpSocketsMemory .Off) us n = ok (some h) ∧
    sockets.udp.UdpSockets.row_of (vecUdpSocketsMemory .Off) us h = ok (.Ok n) := by
  have entries : udpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us.entries =
      ok us.entries.slice := rfl
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice sockets.UdpEntry)
      us.entries.slice n = ok (some (udpMintedEntry 1#u32 h.tag)) := by
    change ok us.entries.slice.val[n.val]? = _
    rw [read]
  have reverse : (UScalar.cast .Usize h.row : Usize) = n := by
    apply UScalar.eq_of_val_eq
    rw [U32.cast_Usize_val_eq, ← row, UScalar.cast_val_eq]
    rcases small with rfl | rfl <;> decide
  have number : sockets.row_u32 n = ok (some (UScalar.cast .U32 n)) := by
    unfold sockets.row_u32
    simp [lift]
    rcases small with rfl | rfl <;> decide
  have named : (udpMintedEntry 1#u32 h.tag).state = .Named := rfl
  have tag : (udpMintedEntry 1#u32 h.tag).tag = h.tag := rfl
  constructor
  · unfold sockets.udp.UdpSockets.handle_at
    apply thenOk entries
    apply thenOk get
    apply thenOk number
    simp only [named, tag, row]
  · unfold sockets.udp.UdpSockets.row_of
    have cast : (lift (UScalar.cast .Usize h.row) : Result Usize) = ok n := by rw [reverse]; simp [lift]
    apply thenOk cast
    apply thenOk entries
    apply thenOk get
    simp only [tag, ↓reduceIte]

/-- The handles naming two such rows are found, each at its own row. -/
theorem owned_udp_pair_lookup (us : OwnedUdp) (a b : sockets.UdpHandle)
    (firstRow : a.row = 0#u32) (secondRow : b.row = 1#u32)
    (entries : us.entries.slice.val = [udpMintedEntry 1#u32 a.tag, udpMintedEntry 1#u32 b.tag]) :
    sockets.udp.UdpSockets.handle_at (vecUdpSocketsMemory .Off) us 0#usize = ok (some a) ∧
    sockets.udp.UdpSockets.handle_at (vecUdpSocketsMemory .Off) us 1#usize = ok (some b) ∧
    sockets.udp.UdpSockets.row_of (vecUdpSocketsMemory .Off) us a = ok (.Ok 0#usize) ∧
    sockets.udp.UdpSockets.row_of (vecUdpSocketsMemory .Off) us b = ok (.Ok 1#usize) := by
  obtain ⟨handleA, rowA⟩ := lookup_at us 0#usize a (Or.inl rfl)
    (by rw [firstRow]; exact cast_row 0#usize 0#u32 (by decide) rfl) (by rw [entries]; rfl)
  obtain ⟨handleB, rowB⟩ := lookup_at us 1#usize b (Or.inr rfl)
    (by rw [secondRow]; exact cast_row 1#usize 1#u32 (by decide) rfl) (by rw [entries]; rfl)
  exact ⟨handleA, handleB, rowA, rowB⟩

/-- Each returned handle is found at its own row. -/
theorem OwnedUdpTwoAdds.lookup {us s₁ s₂ : OwnedUdp} {a b : sockets.UdpHandle}
    (adds : OwnedUdpTwoAdds us s₁ s₂ a b) :
    sockets.udp.UdpSockets.handle_at (vecUdpSocketsMemory .Off) s₂ 0#usize = ok (some a) ∧
    sockets.udp.UdpSockets.handle_at (vecUdpSocketsMemory .Off) s₂ 1#usize = ok (some b) ∧
    sockets.udp.UdpSockets.row_of (vecUdpSocketsMemory .Off) s₂ a = ok (.Ok 0#usize) ∧
    sockets.udp.UdpSockets.row_of (vecUdpSocketsMemory .Off) s₂ b = ok (.Ok 1#usize) :=
  owned_udp_pair_lookup s₂ a b adds.firstRow adds.secondRow adds.secondEntries

/-- An unused set's occupied table: nothing occupied, two physical rows. -/
theorem owned_udp_unused_occupied (us : OwnedUdp)
    (rows : sockets.udp.UdpSockets.rows (vecUdpSocketsMemory .Off) us = ok 2#usize)
    (count : us.count = 0#usize)
    (entries : us.entries.slice.val = [sockets.UdpEntry.EMPTY, sockets.UdpEntry.EMPTY])
    (unsent : ∀ row ∈ us.udp.rows.slice.val, row.tx.len = 0#usize) :
    UdpSocketOccupiedTable (vecUdpSocketsMemory .Off) us 2#usize := by
  refine ⟨rows, us.entries.slice, rfl, by rw [Slice.length, entries]; rfl, ?_, ?_⟩
  · rw [count, entries]
    simp [udpOccupiedCount, udpEntryOccupied, sockets.UdpEntry.EMPTY]
  · intro i entry _ found
    have member := List.mem_of_getElem? ((slice_getElem?_eq_val us.entries.slice i).symm ▸ found)
    have free : entry = sockets.UdpEntry.EMPTY := by
      rw [entries] at member
      simpa using member
    subst entry
    rw [sockets.UdpEntry.EMPTY]
    refine ⟨rfl, fun sock row => unsent sock ?_⟩
    have same : (udpRowsOf (vecUdpSocketsMemory .Off)).row us.udp.rows i = ok (us.udp.rows.slice.val[i.val]?) := by
      simp only [vecUdpSocketsMemory, vecUdpMemory, layer.Rows.Blanket, layer.Rows.Blanket.row,
        alloc.vec.Vec.Insts.CoreConvertAsRefSlice, alloc.vec.Vec.Insts.CoreConvertAsRefSlice.as_ref, Std.bind_ok]
      rfl
    exact List.mem_of_getElem? (Library.ok_inj (same.symm.trans row))
/-- The occupied table before the adds and after each one: the physical
capacity stays two while the occupied count goes from zero to one to two. The
free rows must have nothing queued to send, as the table asks of any free row. -/
theorem OwnedUdpTwoAdds.occupied {us s₁ s₂ : OwnedUdp} {a b : sockets.UdpHandle}
    (adds : OwnedUdpTwoAdds us s₁ s₂ a b)
    (rows : sockets.udp.UdpSockets.rows (vecUdpSocketsMemory .Off) us = ok 2#usize)
    (count : us.count = 0#usize)
    (entries : us.entries.slice.val = [sockets.UdpEntry.EMPTY, sockets.UdpEntry.EMPTY])
    (unsent : ∀ row ∈ us.udp.rows.slice.val, row.tx.len = 0#usize) :
    UdpSocketOccupiedTable (vecUdpSocketsMemory .Off) us 2#usize ∧
    UdpAddScan (vecUdpSocketsMemory .Off) 2#usize us 0#usize (.Ok a) s₁ ∧
    UdpSocketOccupiedTable (vecUdpSocketsMemory .Off) s₁ 2#usize ∧
    UdpAddScan (vecUdpSocketsMemory .Off) 2#usize s₁ 0#usize (.Ok b) s₂ ∧
    UdpSocketOccupiedTable (vecUdpSocketsMemory .Off) s₂ 2#usize := by
  have start := owned_udp_unused_occupied us rows count entries unsent
  obtain ⟨scan₁, table₁⟩ := udpSockets_add_native_exact (vecUdpStorageLaws .Off).rows (vecUdpEntriesLawful .Off)
    start adds.first
  obtain ⟨scan₂, table₂⟩ := udpSockets_add_native_exact (vecUdpStorageLaws .Off).rows (vecUdpEntriesLawful .Off)
    table₁ adds.second
  exact ⟨start, scan₁, table₁, scan₂, table₂⟩

#print axioms udpSockets_add_second_free
#print axioms socketSet_add_udp_of_add
#print axioms socketSet_two_udp_adds_occupied
#print axioms owned_udp_two_adds
#print axioms owned_udp_pair_lookup
#print axioms owned_udp_unused_occupied
#print axioms OwnedUdpTwoAdds.lookup
#print axioms OwnedUdpTwoAdds.occupied

end StackGlue.Poll
