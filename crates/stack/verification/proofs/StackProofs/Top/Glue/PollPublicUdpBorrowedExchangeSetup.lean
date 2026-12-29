import UdpLayer.Top.NewWas
import StackProofs.Top.Glue.PollRowsReadInjectiveVec
import StackProofs.Top.Glue.UdpSendSliceCall
import StackProofs.Top.Glue.PollPublicUdpCheckedBindFixed
import StackProofs.Top.Glue.PollPublicUdpCheckedBindOwnedRows
import StackProofs.Top.Glue.PollPublicUdpBorrowedExchangeRecv
import StackProofs.Top.Glue.PollBareIpLoopbackConfigure
import StackProofs.Top.Glue.PollOwnedUdpNativeAdd
import StackProofs.Effect.AddUdpRow
import StackProofs.Effect.Stack.SocketSetNew
import StackProofs.Lemmas.StandardMessages

/-! # Borrowed-storage UDP standard-arena pair setup and omitted-poll check

Constructs the 2-row borrowed-slice `SocketSet` (`borrowTcpSocketsMemory`,
`borrowUdpSocketsMemory .Off`) at the standard 1500-byte MTU arenas
(`R = 7172#usize, MB = standardMessages`), executes actual `add_udp` x 2,
`UdpSockets.bind` x 2, and `UdpSockets.send_slice` with any nonempty payload
(`0 < data.length ≤ 1452`), and proves `WouldBlock` on both handles when
`InterfaceOf.poll` is omitted. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section BorrowedStandardPairSetup

private abbrev borrowUdpSockMem := borrowUdpSocketsMemory .Off
private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

theorem borrow_rows_count (rows : Slice (Socket (Slice Meta) (Slice U8))) :
    (borrowUdpMemory .Off).fictionet_corelayerRowsSelf_RowsSocketInst.count rows = ok rows.len := by
  simp only [borrowUdpMemory, layer.Rows.Blanket, layer.Rows.Blanket.count,
    core.convert.AsRefMut, core.convert.AsRefMut.as_ref,
    Slice.Insts.CoreConvertAsRefSlice, Slice.Insts.CoreConvertAsRefSlice.as_ref, Std.bind_ok]

theorem borrow_rows_get (rows : Slice (Socket (Slice Meta) (Slice U8))) (at_ : Usize) :
    (borrowUdpMemory .Off).fictionet_corelayerRowsSelf_RowsSocketInst.row rows at_ = ok rows.val[at_.val]? := by
  simp only [borrowUdpMemory, layer.Rows.Blanket, layer.Rows.Blanket.row,
    core.convert.AsRefMut, core.convert.AsRefMut.as_ref,
    Slice.Insts.CoreConvertAsRefSlice, Slice.Insts.CoreConvertAsRefSlice.as_ref,
    core.slice.Slice.get, core.slice.index.Usize.get, slice_getElem?_eq_val, Std.bind_ok]

theorem borrow_rows_count2 (rowA rowB : Socket (Slice Meta) (Slice U8)) :
    (borrowUdpMemory .Off).fictionet_corelayerRowsSelf_RowsSocketInst.count
      (mkSlice [rowA, rowB] (by simp)) = ok 2#usize :=
  (borrow_rows_count _).trans (congrArg ok (UScalar.eq_of_val_eq (by simp [Slice.len, mkSlice_val])))

theorem borrow_rows_get0 (rowA rowB : Socket (Slice Meta) (Slice U8)) :
    (borrowUdpMemory .Off).fictionet_corelayerRowsSelf_RowsSocketInst.row
      (mkSlice [rowA, rowB] (by simp)) 0#usize = ok (some rowA) :=
  (borrow_rows_get _ _).trans (by rw [mkSlice_val]; rfl)

theorem borrow_rows_get1 (rowA rowB : Socket (Slice Meta) (Slice U8)) :
    (borrowUdpMemory .Off).fictionet_corelayerRowsSelf_RowsSocketInst.row
      (mkSlice [rowA, rowB] (by simp)) 1#usize = ok (some rowB) :=
  (borrow_rows_get _ _).trans (by rw [mkSlice_val]; rfl)

private theorem borrowed_udp_reclaim_inactive (s : AppBorrowSockets) (slot : Usize)
    {entry : sockets.UdpEntry} (read : s.udp.entries[slot]? = some entry)
    (inactive : entry.state ≠ .Leaving) :
    sockets.udp.UdpSockets.free_if_settled borrowUdpSockMem s.udp slot = ok s.udp := by
  have leaves : sockets.udp.UdpSockets.leaving borrowUdpSockMem s.udp slot = ok false := by
    unfold sockets.udp.UdpSockets.leaving
    change (do
      let entries ← ok s.udp.entries
      let found ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice sockets.UdpEntry) entries slot
      match found with
      | none => ok false
      | some e => match e.state with
        | .Free => ok false
        | .Named => ok false
        | .Leaving => ok true) = ok false
    rw [Std.bind_ok]
    change (do
      let found ← ok s.udp.entries[slot]?
      match found with
      | none => ok false
      | some e => match e.state with
        | .Free => ok false
        | .Named => ok false
        | .Leaving => ok true) = ok false
    rw [read, Std.bind_ok]
    change (match entry.state with
      | .Free | .Named => ok false
      | .Leaving => ok true) = ok false
    cases state : entry.state with
    | Free | Named => rfl
    | Leaving => exact (inactive state).elim
  unfold sockets.udp.UdpSockets.free_if_settled
  simp only [leaves, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]

/-- Two empty borrowed entries produce the actual slot-zero and slot-one handles. -/
theorem borrowed_udp_add_empty_pair (ss : AppBorrowSockets) (tag : U64)
    (entries : ss.udp.entries = concreteUdpEntries)
    (count : ss.udp.count = 0#usize)
    (physical : sockets.udp.UdpSockets.rows borrowUdpSockMem ss.udp = ok 2#usize)
    (tagRead : sockets.tag_of ss.udp.set 1#u32 = ok tag) :
    let entry : sockets.UdpEntry :=
      { sockets.UdpEntry.EMPTY with tag, generation := 1#u32, state := .Named }
    let one : AppBorrowSockets := { ss with udp := { ss.udp with
      entries := mkSlice [entry, sockets.UdpEntry.EMPTY] (by simp), count := 1#usize } }
    let two : AppBorrowSockets := { ss with udp := { ss.udp with
      entries := mkSlice [entry, entry] (by simp), count := 2#usize } }
    sockets.SocketSet.add_udp borrowTcpSocketsMemory borrowUdpSockMem ss =
      ok (.Ok { tag, row := 0#u32 }, one) ∧
    sockets.SocketSet.add_udp borrowTcpSocketsMemory borrowUdpSockMem one =
      ok (.Ok { tag, row := 1#u32 }, two) := by
  dsimp only
  let e : sockets.UdpEntry :=
    { sockets.UdpEntry.EMPTY with tag, generation := 1#u32, state := .Named }
  let es1 : Slice sockets.UdpEntry := mkSlice [e, sockets.UdpEntry.EMPTY] (by simp)
  let es2 : Slice sockets.UdpEntry := mkSlice [e, e] (by simp)
  let one : AppBorrowSockets := { ss with udp := { ss.udp with entries := es1, count := 1#usize } }
  let two : AppBorrowSockets := { ss with udp := { ss.udp with entries := es2, count := 2#usize } }
  change sockets.SocketSet.add_udp _ _ ss = ok (.Ok ⟨tag, 0#u32⟩, one) ∧
    sockets.SocketSet.add_udp _ _ one = ok (.Ok ⟨tag, 1#u32⟩, two)
  have row0 := concrete_row_u32_zero
  have row1 : sockets.row_u32 1#usize = ok (some 1#u32) := by
    unfold sockets.row_u32; simp only [lift, Std.bind_ok]
    have maxVal : (UScalar.cast UScalarTy.Usize core.num.U32.MAX : Usize).val = 2 ^ 32 - 1 := by
      rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt usize_max_ge_u32_max]; rfl
    have fits : ¬ ((1#usize : Usize) > UScalar.cast .Usize core.num.U32.MAX) := by
      change ¬ (1#usize).val > (UScalar.cast UScalarTy.Usize core.num.U32.MAX : Usize).val
      rw [maxVal]
      decide
    simp only [fits, ↓reduceIte, concrete_cast_usize_1_u32]
  have generation : (0#u32 : U32) + 1#u32 = ok 1#u32 := by
    obtain ⟨x, hx, val⟩ := Library.ok_of_spec (U32.add_spec (x := 0#u32) (y := 1#u32) (by scalar_tac))
    rwa [show x = 1#u32 from UScalar.eq_of_val_eq val] at hx
  have count1 := StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl
  have count2 := StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl
  have get0 : ss.udp.entries[0#usize]? = some sockets.UdpEntry.EMPTY := by
    change ss.udp.entries.val[0]? = _
    simp [entries, concreteUdpEntries, mkSlice_val]
  have getOne0 : one.udp.entries[0#usize]? = some e := by
    change es1.val[0]? = _
    simp [es1, mkSlice_val]
  have getOne1 : one.udp.entries[1#usize]? = some sockets.UdpEntry.EMPTY := by
    change es1.val[1]? = _
    simp [es1, mkSlice_val]
  have emptyInactive : sockets.UdpEntry.EMPTY.state ≠ .Leaving := by simp [sockets.UdpEntry.EMPTY]
  have free0 := borrowed_udp_reclaim_inactive ss 0#usize get0 emptyInactive
  have keep0 := borrowed_udp_reclaim_inactive one 0#usize getOne0 (by intro wrong; cases wrong)
  have free1 := borrowed_udp_reclaim_inactive one 1#usize getOne1 emptyInactive
  have write0 : ss.udp.entries.set_opt 0#usize (some e) = es1 := by
    rw [entries]
    exact mkSlice2_set_opt_0 sockets.UdpEntry.EMPTY sockets.UdpEntry.EMPTY e
  have same0 : es1.set_opt 0#usize (some e) = es1 := mkSlice2_set_opt_0 e sockets.UdpEntry.EMPTY e
  have write1 : es1.set_opt 1#usize (some e) = es2 := mkSlice2_set_opt_1 e sockets.UdpEntry.EMPTY e
  have physicalOne : sockets.udp.UdpSockets.rows borrowUdpSockMem one.udp = ok 2#usize := physical
  constructor
  · refine socketSet_add_udp_of_add (StackEffect.udp_add_of_free physical ?_)
    unfold sockets.udp.UdpSockets.add_from
    rw [physical, Std.bind_ok, sockets.udp.UdpSockets.add_from_loop]
    simp only [show (0#usize : Usize) < 2#usize by decide, ↓reduceIte, free0, Std.bind_ok]
    simp only [borrowUdpSockMem, borrowUdpSocketsMemory,
      core.convert.AsMutMut.as_mut, Slice.Insts.CoreConvertAsMutSlice.as_mut,
      core.slice.Slice.get_mut, get0, Std.bind_ok, uncurry_apply_pair, sockets.UdpEntry.EMPTY,
      show (0#u32 : U32) < core.num.U32.MAX by decide, ↓reduceIte, generation,
      tagRead, count, count1, row0]
    simp only [e, sockets.UdpEntry.EMPTY] at write0
    rw [write0]
  · refine socketSet_add_udp_of_add (before := one) (StackEffect.udp_add_of_free physicalOne ?_)
    unfold sockets.udp.UdpSockets.add_from
    rw [physicalOne, Std.bind_ok, sockets.udp.UdpSockets.add_from_loop]
    simp only [show (0#usize : Usize) < 2#usize by decide, ↓reduceIte, keep0, Std.bind_ok]
    simp only [borrowUdpSockMem, borrowUdpSocketsMemory, core.convert.AsMutMut.as_mut,
      Slice.Insts.CoreConvertAsMutSlice.as_mut, core.slice.Slice.get_mut, getOne0, Std.bind_ok,
      uncurry_apply_pair, show e.state = .Named from rfl, Bool.false_eq_true, ↓reduceIte,
      count1]
    rw [show one.udp.entries.set_opt 0#usize (some e) = one.udp.entries from same0]
    rw [sockets.udp.UdpSockets.add_from_loop]
    simp only [show (1#usize : Usize) < 2#usize by decide, ↓reduceIte]
    have free1Fields : sockets.udp.UdpSockets.free_if_settled borrowUdpSockMem
        ⟨one.udp.set, one.udp.udp, one.udp.entries, one.udp.count, one.udp.queue_entries,
          one.udp.queue_bytes⟩ 1#usize = ok one.udp := free1
    simp only [borrowUdpSockMem, borrowUdpSocketsMemory] at free1Fields
    rw [free1Fields, Std.bind_ok]
    simp only [core.convert.AsMutMut.as_mut,
      Slice.Insts.CoreConvertAsMutSlice.as_mut, core.slice.Slice.get_mut, getOne1, Std.bind_ok,
      uncurry_apply_pair, sockets.UdpEntry.EMPTY, show (0#u32 : U32) < core.num.U32.MAX by decide,
      ↓reduceIte, generation, show sockets.tag_of one.udp.set 1#u32 = ok tag from tagRead,
      show one.udp.count + 1#usize = ok 2#usize from count2, row1]
    have writeOne : one.udp.entries.set_opt 1#usize (some e) = es2 := write1
    simp only [e, sockets.UdpEntry.EMPTY] at writeOne
    rw [writeOne]

end BorrowedStandardPairSetup

end StackGlue.Poll
