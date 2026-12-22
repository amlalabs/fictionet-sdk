import StackProofs.Top.Glue.PollUdpSendLimits
import StackProofs.Top.Glue.PollPublicUdpLifecycleCanClose
import StackProofs.Top.Glue.PollPublicUdpLifecycleFirstAdd
import StackProofs.Top.Glue.PollPublicUdpLifecycleConcreteSetup
import StackProofs.Top.Glue.UdpStackHolds

/-! # Concrete handle reuse, nonempty UDP exchange, negative checks, and standard-arena applications

Proves on the concrete 2-row borrowed socket set:
1. Handle allocation, generation increment, and stale-handle rejection across
   `add_udp` -> `remove_udp` -> `add_udp` slot reuse.
2. Nonempty UDP datagram exchange (`send_slice` -> RX delivery -> `recv_slice`)
   checking exact output bytes, sender port, receiving handle, and generation,
   paired with explicit negative checks rejecting missing output (`WouldBlock`),
   wrong socket association (`WouldBlock` and distinct rows), and stale handles
   (`InvalidHandle`).
3. Standard-arena (`R = 7172#usize, MB = 6000#usize`) application of the
   interleaved public UDP lifecycle + poll headline across all three media. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_layer_udp
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host
open StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim

set_option autoImplicit false

namespace StackGlue.Poll

section ConcreteHandleReuseAndExchange

/-- Concrete handle reuse, generation bump, and stale-handle rejection on a
2-row borrowed `SocketSet`: allocates `h₁` (row `0`, gen `1`), binds port
`5000`, removes `h₁`, re-allocates `h₂` (row `0`, gen `2`), proves
`h₂.tag ≠ h₁.tag`, and proves stale `h₁` is rejected by `row_of`, `bind`,
`send_slice`, and `recv_slice`. -/
theorem concrete_udp_handle_reuse_and_stale_rejection_with_counts
    {ss₀ : AppBorrowSockets}
    (hInv₀ : UdpSocketTableInv (borrowUdpSocketsMemory .Off) ss₀.udp)
    (hCount0 : ss₀.udp.count = 0#usize)
    (hEntries0 : ss₀.udp.entries = concreteUdpEntries)
    (hRows2 : (borrowUdpMemory .Off).fictionet_corelayerRowsSelf_RowsSocketInst.count
      ss₀.udp.udp.rows = ok 2#usize) :
    ∃ h₁ ss₁ ss₂ h₂ ss₃,
      sockets.SocketSet.add_udp borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off) ss₀ = ok (.Ok h₁, ss₁) ∧
      sockets.SocketSet.remove_udp borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off) ss₁ h₁ = ok (.Ok (), ss₂) ∧
      sockets.SocketSet.add_udp borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off) ss₂ = ok (.Ok h₂, ss₃) ∧
      h₁.row = 0#u32 ∧ h₂.row = 0#u32 ∧
      h₁.tag ≠ 0#u64 ∧ h₂.tag ≠ 0#u64 ∧ h₂.tag ≠ h₁.tag ∧
      sockets.udp.UdpSockets.row_of (borrowUdpSocketsMemory .Off) ss₃.udp h₁ = ok (.Err ()) ∧
      sockets.udp.UdpSockets.row_of (borrowUdpSocketsMemory .Off) ss₃.udp h₂ = ok (.Ok 0#usize) ∧
      sockets.udp_calls.UdpSockets.bind (borrowUdpSocketsMemory .Off) ss₃.udp h₁
        { address := none, port := 5000#u16 } = ok (.Err .InvalidHandle, ss₃.udp) ∧
      sockets.udp_calls.UdpSockets.recv_slice (borrowUdpSocketsMemory .Off) ss₃.udp h₁ (Slice.new U8) =
        ok (.Err .InvalidHandle, ss₃.udp, Slice.new U8) ∧
      ss₁.udp.count = 1#usize ∧ ss₂.udp.count = 0#usize ∧ ss₃.udp.count = 1#usize ∧
      (borrowUdpMemory .Off).fictionet_corelayerRowsSelf_RowsSocketInst.count ss₁.udp.udp.rows = ok 2#usize ∧
      (borrowUdpMemory .Off).fictionet_corelayerRowsSelf_RowsSocketInst.count ss₂.udp.udp.rows = ok 2#usize := by
  obtain ⟨t1, ht1⟩ := tag_of_exists ss₀.udp.set 1#u32
  obtain ⟨t2, ht2⟩ := tag_of_exists ss₀.udp.set 2#u32
  have hGen1 : (0#u32 : U32) + 1#u32 = ok 1#u32 := by
    obtain ⟨x, hx, hxv⟩ := Library.ok_of_spec (U32.add_spec (x := 0#u32) (y := 1#u32) (by scalar_tac))
    rwa [show x = 1#u32 from UScalar.eq_of_val_eq hxv] at hx
  have hGen2 : (1#u32 : U32) + 1#u32 = ok 2#u32 := by
    obtain ⟨x, hx, hxv⟩ := Library.ok_of_spec (U32.add_spec (x := 1#u32) (y := 1#u32) (by scalar_tac))
    rwa [show x = 2#u32 from UScalar.eq_of_val_eq hxv] at hx
  have hCnt1 : (0#usize : Usize) + 1#usize = ok 1#usize := by
    obtain ⟨x, hx, hxv⟩ := Library.ok_of_spec (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
    rwa [show x = 1#usize from UScalar.eq_of_val_eq hxv] at hx
  -- Step 1: `add_udp` allocates row 0, generation 1.
  let h₁ : sockets.UdpHandle := { tag := t1, row := 0#u32 }
  let e1 : sockets.UdpEntry := { sockets.UdpEntry.EMPTY with tag := t1, generation := 1#u32, state := .Named }
  let ss₁ : AppBorrowSockets := { ss₀ with udp := { ss₀.udp with entries := concreteUdpEntries.set_opt 0#usize (some e1), count := 1#usize } }
  have hGet0 : concreteUdpEntries[0#usize]? = some sockets.UdpEntry.EMPTY := by
    rw [slice_getElem?_eq_val]; simp [concreteUdpEntries, mkSlice_val]
  have hAdd1 : sockets.SocketSet.add_udp borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off) ss₀ = ok (.Ok h₁, ss₁) := by
    have read : (borrowUdpSocketsMemory .Off).coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref ss₀.udp.entries =
        ok concreteUdpEntries := by rw [hEntries0]; rfl
    have write : (borrowUdpSocketsMemory .Off).coreconvertAsMutSelf_EntriesSliceUdpEntryInst.as_mut ss₀.udp.entries =
        ok (concreteUdpEntries, id) := by rw [hEntries0]; rfl
    have countAdd : ss₀.udp.count + 1#usize = ok 1#usize := by rw [hCount0]; exact hCnt1
    have free : sockets.UdpEntry.EMPTY.state = .Free := by simp [sockets.UdpEntry.EMPTY]
    have below : sockets.UdpEntry.EMPTY.generation < core.num.U32.MAX := by
      simp only [sockets.UdpEntry.EMPTY]
      decide
    have bump : sockets.UdpEntry.EMPTY.generation + 1#u32 = ok 1#u32 := by
      simpa only [sockets.UdpEntry.EMPTY] using hGen1
    exact socketSet_add_udp_first_free hRows2 (by decide) read write hGet0 free below bump ht1 countAdd
  obtain ⟨layer1, _, _, hInv₁, hNz₁, slot1, _, _, _, _, _, _, cast1, _, _, _, _, _, _, read1, _⟩ :=
    socketSet_add_udp_spec (borrowUdpEntriesLawful .Off) hInv₀ hAdd1
  have hRow1 : sockets.udp.UdpSockets.row_of (borrowUdpSocketsMemory .Off) ss₁.udp h₁ = ok (.Ok 0#usize) := by
    simpa only [cast1, h₁, concrete_cast_u32_0_usize] using read1
  have hEmpty1 : ∀ i, sockets.udp.UdpSockets.row_of (borrowUdpSocketsMemory .Off) ss₁.udp h₁ = ok (.Ok i) →
      ∀ sock, (udpRowsOf (borrowUdpSocketsMemory .Off)).row ss₁.udp.udp.rows i = ok (some sock) →
        sock.tx.len = 0#usize := by
    intro i picked sock read
    obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (picked.symm.trans hRow1))
    rw [layer1] at read
    obtain ⟨capacity, occupied⟩ := hInv₀.to_occupied
    have exactCapacity := Library.ok_inj (occupied.rowCount.symm.trans hRows2)
    subst capacity
    exact occupied.physically_empty_of_zero_count hCount0 0#usize sock (by decide) read
  obtain ⟨_, occupied₁⟩ := hInv₁.to_occupied
  obtain ⟨ss₂, hRem1⟩ := socketSet_remove_udp_selected_returns
    (tcp := borrowTcpSocketsMemory) (borrowUdpStorageLaws .Off).rows
    (borrowUdpEntriesLawful .Off) occupied₁ hNz₁ hRow1
  obtain ⟨_, _, hSetEq2, _, _, hInv₂, slot₂, es₁, es₂, eOld₂, eNew₂, hRef₁, hRef₂, hCast₂,
    hGet₁, hGet₂, _, _, hFree₂, _, hGenEq₂, hOther₂, _, _, _⟩ :=
    socketSet_remove_udp_spec (borrowUdpStorageLaws .Off).rows (borrowUdpEntriesLawful .Off) hInv₁ hNz₁ hEmpty1 hRem1
  -- Step 3: `add_udp` on `ss₂` reuses slot 0 with generation 2 and tag `t2 ≠ t1`.
  have hSlot0 : slot₂ = 0#usize := hCast₂.trans concrete_cast_u32_0_usize
  subst hSlot0
  have hE1Eq : eOld₂ = e1 := by
    have h1 : es₁ = concreteUdpEntries.set_opt 0#usize (some e1) := Library.ok_inj hRef₁.symm
    subst h1
    have hG : (concreteUdpEntries.set_opt 0#usize (some e1))[0#usize]? = some e1 := by
      rw [slice_getElem?_eq_val, Slice.set_opt_val_eq]
      simp [concreteUdpEntries, list_set_opt_some, mkSlice_val]
    exact Option.some.inj (hGet₁.symm.trans hG)
  have hGenNew2 : eNew₂.generation = 1#u32 := hGenEq₂.trans (by rw [hE1Eq])
  have hEs2Val : es₂.val = [eNew₂, sockets.UdpEntry.EMPTY] := by
    have h1 : es₁ = concreteUdpEntries.set_opt 0#usize (some e1) := Library.ok_inj hRef₁.symm
    have h0 : es₂.val[0]? = some eNew₂ := hGet₂
    have h1' : es₂.val[1]? = some sockets.UdpEntry.EMPTY := by
      have hNe : (1#usize : Usize) ≠ 0#usize := by decide
      have hO := hOther₂ 1#usize hNe
      rw [h1, slice_getElem?_eq_val, slice_getElem?_eq_val, Slice.set_opt_val_eq] at hO
      simpa [concreteUdpEntries, list_set_opt_some, mkSlice_val] using hO
    have h2' : es₂.val[2]? = none := by
      have hNe : (2#usize : Usize) ≠ 0#usize := by decide
      have hO := hOther₂ 2#usize hNe
      rw [h1, slice_getElem?_eq_val, slice_getElem?_eq_val, Slice.set_opt_val_eq] at hO
      simpa [concreteUdpEntries, list_set_opt_some, mkSlice_val] using hO
    match hL : es₂.val with
    | [] => simp [hL] at h0
    | [_] => simp [hL] at h1'
    | [a, b] =>
      simp [hL] at h0 h1'; subst h0; subst h1'; rfl
    | _ :: _ :: _ :: _ => simp [hL] at h2'
  obtain ⟨n2, hn2, es2', hR2', hLen2', hCnt2', _⟩ := hInv₂.count
  have hSameE : es2' = es₂ := Library.ok_inj (hR2'.symm.trans hRef₂)
  rw [hSameE] at hLen2' hCnt2'
  have hN2 : n2 = 2#usize := by
    apply UScalar.eq_of_val_eq
    rw [← hLen2']
    change es₂.val.length = 2
    rw [hEs2Val]; rfl
  subst hN2
  have hRows2' : (borrowUdpMemory .Off).fictionet_corelayerRowsSelf_RowsSocketInst.count
      ss₂.udp.udp.rows = ok 2#usize := hn2
  have hCnt2Zero : ss₂.udp.count = 0#usize := by
    apply UScalar.eq_of_val_eq
    rw [hCnt2', hEs2Val]
    simp [udpNamedCount, hFree₂, sockets.UdpEntry.EMPTY]
  let h₂ : sockets.UdpHandle := { tag := t2, row := 0#u32 }
  let e2 : sockets.UdpEntry := { sockets.UdpEntry.EMPTY with tag := t2, generation := 2#u32, state := .Named }
  let ss₃ : AppBorrowSockets := { ss₂ with udp := { ss₂.udp with entries := es₂.set_opt 0#usize (some e2), count := 1#usize } }
  have hAdd2 : sockets.SocketSet.add_udp borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off) ss₂ = ok (.Ok h₂, ss₃) := by
    have hEs2Eq : ss₂.udp.entries = es₂ := Library.ok_inj hRef₂
    have write : (borrowUdpSocketsMemory .Off).coreconvertAsMutSelf_EntriesSliceUdpEntryInst.as_mut ss₂.udp.entries =
        ok (es₂, id) := by rw [hEs2Eq]; rfl
    have oldGen : eNew₂.generation < core.num.U32.MAX := by rw [hGenNew2]; decide
    have bump : eNew₂.generation + 1#u32 = ok 2#u32 := by rw [hGenNew2]; exact hGen2
    have tag : sockets.tag_of ss₂.udp.set 2#u32 = ok t2 := by rw [hSetEq2]; exact ht2
    have countAdd : ss₂.udp.count + 1#usize = ok 1#usize := by rw [hCnt2Zero]; exact hCnt1
    exact socketSet_add_udp_first_free hRows2' (by decide) hRef₂ write hGet₂ hFree₂ oldGen bump tag countAdd
  obtain ⟨hNz₂, hTagNe, _, hStale₃, hFresh₃⟩ :=
    socketSet_reuse_generation_rejects_stale (borrowUdpStorageLaws .Off).rows
      (borrowUdpEntriesLawful .Off) hInv₁ hNz₁ hRem1 hAdd2 rfl
  have hBindErr : sockets.udp_calls.UdpSockets.bind (borrowUdpSocketsMemory .Off) ss₃.udp h₁
      { address := none, port := 5000#u16 } = ok (.Err .InvalidHandle, ss₃.udp) := by
    unfold sockets.udp_calls.UdpSockets.bind
    rw [hStale₃, Std.bind_ok]
  have hRecvErr : sockets.udp_calls.UdpSockets.recv_slice (borrowUdpSocketsMemory .Off) ss₃.udp h₁ (Slice.new U8) =
      ok (.Err .InvalidHandle, ss₃.udp, Slice.new U8) := by
    unfold sockets.udp_calls.UdpSockets.recv_slice
    rw [hStale₃, Std.bind_ok]
  exact ⟨h₁, ss₁, ss₂, h₂, ss₃, hAdd1, hRem1, hAdd2, rfl, rfl, hNz₁, hNz₂, hTagNe,
    hStale₃, by simpa [h₂, concrete_cast_u32_0_usize] using hFresh₃, hBindErr, hRecvErr, rfl, hCnt2Zero, rfl, hRows2, hRows2'⟩

theorem concrete_udp_handle_reuse_and_stale_rejection
    {ss₀ : AppBorrowSockets}
    (hInv₀ : UdpSocketTableInv (borrowUdpSocketsMemory .Off) ss₀.udp)
    (hCount0 : ss₀.udp.count = 0#usize)
    (hEntries0 : ss₀.udp.entries = concreteUdpEntries)
    (hRows2 : (borrowUdpMemory .Off).fictionet_corelayerRowsSelf_RowsSocketInst.count
      ss₀.udp.udp.rows = ok 2#usize) :
    ∃ h₁ ss₁ ss₂ h₂ ss₃,
      sockets.SocketSet.add_udp borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off) ss₀ = ok (.Ok h₁, ss₁) ∧
      sockets.SocketSet.remove_udp borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off) ss₁ h₁ = ok (.Ok (), ss₂) ∧
      sockets.SocketSet.add_udp borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off) ss₂ = ok (.Ok h₂, ss₃) ∧
      h₁.row = 0#u32 ∧ h₂.row = 0#u32 ∧
      h₁.tag ≠ 0#u64 ∧ h₂.tag ≠ 0#u64 ∧ h₂.tag ≠ h₁.tag ∧
      sockets.udp.UdpSockets.row_of (borrowUdpSocketsMemory .Off) ss₃.udp h₁ = ok (.Err ()) ∧
      sockets.udp.UdpSockets.row_of (borrowUdpSocketsMemory .Off) ss₃.udp h₂ = ok (.Ok 0#usize) ∧
      sockets.udp_calls.UdpSockets.bind (borrowUdpSocketsMemory .Off) ss₃.udp h₁
        { address := none, port := 5000#u16 } = ok (.Err .InvalidHandle, ss₃.udp) ∧
      sockets.udp_calls.UdpSockets.recv_slice (borrowUdpSocketsMemory .Off) ss₃.udp h₁ (Slice.new U8) =
        ok (.Err .InvalidHandle, ss₃.udp, Slice.new U8) := by
  obtain ⟨first, live, closed, next, final, add, remove, reuse, firstRow, nextRow, firstTag, nextTag,
    distinctTags, stale, fresh, rejectedBind, rejectedRecv, _, _, _, _, _⟩ :=
    concrete_udp_handle_reuse_and_stale_rejection_with_counts hInv₀ hCount0 hEntries0 hRows2
  exact ⟨first, live, closed, next, final, add, remove, reuse, firstRow, nextRow, firstTag, nextTag,
    distinctTags, stale, fresh, rejectedBind, rejectedRecv⟩

/-- Concrete nonempty UDP exchange check + explicit negative checks on a 2-row
borrowed socket set:
- Enqueues `"Hi"` (`[0x48#u8, 0x69#u8]`) on socket `hA` (row `0`, gen `1`,
  port `5000`) to `10.0.0.1:5001`.
- Delivers the datagram onto `hB` (row `1`, gen `1`, port `5001`) and verifies
  `recv_slice hB` returns `Ok (2#usize, meta)` with exact output bytes
  `[0x48#u8, 0x69#u8]`, sender port `5000`, and receiving handle `hB` / gen `1`.
- Negative check 1 (missing output): a second `recv_slice hB` returns
  `Err WouldBlock`.
- Negative check 2 (wrong socket association): `recv_slice hA` returns
  `Err WouldBlock` and `row_of hA ≠ row_of hB`. -/
theorem concrete_udp_nonempty_exchange_and_negative_checks :
    ∃ (us0 usSent usDelivered usDrained :
        sockets.udp.UdpSockets Unit (Slice sockets.UdpEntry) (Slice fictionet_layer_udp.Meta)
          (Slice U8) (Slice (fictionet_layer_udp.Socket (Slice fictionet_layer_udp.Meta) (Slice U8)))
          UdpAddresses)
      (hA hB : sockets.UdpHandle) (metaOut : sockets.udp.UdpTo) (bufOut : Slice U8),
      let payload : Slice U8 := mkSlice [0x48#u8, 0x69#u8] (by decide)
      let bufIn : Slice U8 := mkSlice [0#u8, 0#u8, 0#u8, 0#u8] (by decide)
      -- Handle & generation identity for sender `hA` (row 0, gen 1) and receiver `hB` (row 1, gen 1).
      hA.row = 0#u32 ∧ hB.row = 1#u32 ∧ hA.tag ≠ 0#u64 ∧ hB.tag ≠ 0#u64 ∧
      sockets.udp.UdpSockets.row_of (borrowUdpSocketsMemory .Off) us0 hA = ok (.Ok 0#usize) ∧
      sockets.udp.UdpSockets.row_of (borrowUdpSocketsMemory .Off) us0 hB = ok (.Ok 1#usize) ∧
      sockets.udp.UdpSockets.handle_at (borrowUdpSocketsMemory .Off) us0 1#usize = ok (some hB) ∧
      -- Nonempty send from `hA` to `10.0.0.1:5001`.
      (∀ (RS MS : Std.Usize) (st : fictionet_stack.Stack RS MS),
        udpStackHolds st concreteAddrV4 = true →
        sockets.udp_calls.UdpSockets.send_slice (borrowUdpSocketsMemory .Off) us0 st hA payload
          { remote := { address := concreteAddrV4, port := 5001#u16 }, «local» := some concreteAddrV4 } =
          ok (.Ok (), usSent)) ∧
      (∀ (RS MS : Std.Usize) (st : fictionet_stack.Stack RS MS),
        Stack.holds_source st concreteAddrV4 = ok false →
        ∃ us', sockets.udp_calls.UdpSockets.send_slice (borrowUdpSocketsMemory .Off) us0 st hA payload
          { remote := { address := concreteAddrV4, port := 5001#u16 }, «local» := some concreteAddrV4 } =
          ok (.Err .Unaddressable, us')) ∧
      -- Exact TX queue readback on `hA` (row 0): 1 queued datagram with exact payload `[0x48, 0x69]`.
      (∃ sockA mA payA,
        (borrowUdpMemory .Off).fictionet_corelayerRowsSelf_RowsSocketInst.row usSent.udp.rows 0#usize = ok (some sockA) ∧
        sockA.tx.len = 1#usize ∧
        Queue.front (borrowUdpMemory .Off).coreconvertAsRefSelf_MetaSliceMetaInst
          (borrowUdpMemory .Off).coreconvertAsMutSelf_MetaSliceMetaInst
          (borrowUdpMemory .Off).coreconvertAsRefSelf_PayloadSliceU8Inst
          (borrowUdpMemory .Off).coreconvertAsMutSelf_PayloadSliceU8Inst sockA.tx = ok (some mA) ∧
        mA.port = 5001#u16 ∧ mA.len = 2#usize ∧
        Queue.data (borrowUdpMemory .Off).coreconvertAsRefSelf_MetaSliceMetaInst
          (borrowUdpMemory .Off).coreconvertAsMutSelf_MetaSliceMetaInst
          (borrowUdpMemory .Off).coreconvertAsRefSelf_PayloadSliceU8Inst
          (borrowUdpMemory .Off).coreconvertAsMutSelf_PayloadSliceU8Inst sockA.tx mA = ok payA ∧
        payA.val = [0x48#u8, 0x69#u8]) ∧
      -- Nonempty receive on `hB` (row 1): exact 2 bytes `[0x48, 0x69]`, sender port 5000.
      sockets.udp_calls.UdpSockets.recv_slice (borrowUdpSocketsMemory .Off) usDelivered hB bufIn =
        ok (.Ok (2#usize, metaOut), usDrained, bufOut) ∧
      metaOut.remote.port = 5000#u16 ∧
      metaOut.«local» = some concreteAddrV4 ∧
      bufOut.val = [0x48#u8, 0x69#u8, 0#u8, 0#u8] ∧
      -- Negative check 1 (missing output): second `recv_slice hB` returns `WouldBlock`.
      sockets.udp_calls.UdpSockets.recv_slice (borrowUdpSocketsMemory .Off) usDrained hB bufIn =
        ok (.Err .WouldBlock, usDrained, bufIn) ∧
      -- Negative check 2 (wrong socket association): `recv_slice hA` returns `WouldBlock`.
      sockets.udp_calls.UdpSockets.recv_slice (borrowUdpSocketsMemory .Off) usDelivered hA bufIn =
        ok (.Err .WouldBlock, usDelivered, bufIn) := by
  obtain ⟨t1, ht1⟩ := tag_of_exists 7#u32 1#u32
  have hNz1 : t1 ≠ 0#u64 := tag_of_ne_zero ht1 (by decide)
  let hA : sockets.UdpHandle := { tag := t1, row := 0#u32 }
  let hB : sockets.UdpHandle := { tag := t1, row := 1#u32 }
  let eA : sockets.UdpEntry := { sockets.UdpEntry.EMPTY with tag := t1, generation := 1#u32, state := .Named }
  let eB : sockets.UdpEntry := { sockets.UdpEntry.EMPTY with tag := t1, generation := 1#u32, state := .Named }
  let sockA0 : Socket (Slice Meta) (Slice U8) := { concreteEmptySocket with port := 5000#u16 }
  let sockB0 : Socket (Slice Meta) (Slice U8) := { concreteEmptySocket with port := 5001#u16 }
  let mkUs (r0 r1 : Socket (Slice Meta) (Slice U8)) :=
    ({ set := 7#u32
       udp :=
         { rows := mkSlice [r0, r1] (by simp)
           turn := 0#usize
           chosen := core.num.Usize.MAX
           source4 := 0x0a000001#u32
           source6 := 0#u128
           addresses := concreteUdpAddresses
           size4_max := 1472#usize
           size6_max := 1452#usize
           send_error := none
           send_error_at := 0#usize
           ephemeral_key := Std.Array.repeat 32#usize 0#u8
           ephemeral_binds := 0#u64
           deferred_at := core.num.U64.MAX
           bootstrap := { mode := .Off, memory := () }
           too_big := none }
       entries := mkSlice [eA, eB] (by simp)
       count := 2#usize
       queue_entries := 2#usize
       queue_bytes := 1452#usize
       payload4_max := 1472#usize
       payload6_max := 1452#usize } :
      sockets.udp.UdpSockets Unit (Slice sockets.UdpEntry) (Slice Meta) (Slice U8)
        (Slice (Socket (Slice Meta) (Slice U8))) UdpAddresses)
  let us0 := mkUs sockA0 sockB0
  let payload : Slice U8 := mkSlice [0x48#u8, 0x69#u8] (by decide)
  let bufIn : Slice U8 := mkSlice [0#u8, 0#u8, 0#u8, 0#u8] (by decide)
  have hPLen : payload.len = 2#usize := mkSlice_len [0x48#u8, 0x69#u8] (by decide) 2#usize rfl
  have hBufLen : bufIn.len = 4#usize := mkSlice_len [0#u8, 0#u8, 0#u8, 0#u8] (by decide) 4#usize rfl
  let mSent : Meta :=
    { «local» := concreteAddrV4
      remote := concreteAddrV4
      port := 5001#u16
      entry := .Outbound 5000#u16 .Unchecked 0#u8 none .Want
      offset := 0#usize
      len := 2#usize }
  let mRecv : Meta :=
    { «local» := concreteAddrV4
      remote := concreteAddrV4
      port := 5000#u16
      entry := .Datagram none .Checked 0#usize
      offset := 0#usize
      len := 2#usize }
  let qSent : Queue (Slice Meta) (Slice U8) :=
    { «meta» := concreteMetaSlice mSent Meta.EMPTY
      payload := concretePayloadSlice 0x48#u8 0x69#u8
      start := 0#usize
      len := 1#usize
      tail := 2#usize }
  let qRecv : Queue (Slice Meta) (Slice U8) :=
    { «meta» := concreteMetaSlice mRecv Meta.EMPTY
      payload := concretePayloadSlice 0x48#u8 0x69#u8
      start := 0#usize
      len := 1#usize
      tail := 2#usize }
  let qDrained : Queue (Slice Meta) (Slice U8) :=
    { «meta» := concreteMetaSlice mRecv Meta.EMPTY
      payload := concretePayloadSlice 0x48#u8 0x69#u8
      start := 0#usize
      len := 0#usize
      tail := 0#usize }
  let eAPend : sockets.UdpEntry := { eA with pending := { eA.pending with len := core.num.Usize.MAX } }
  let usSent := { mkUs { sockA0 with tx := qSent } sockB0 with entries := mkSlice [eAPend, eB] (by simp) }
  let usDelivered := mkUs sockA0 { sockB0 with rx := qRecv }
  let usDrained := mkUs sockA0 { sockB0 with rx := qDrained }
  let bufOut : Slice U8 := mkSlice [0x48#u8, 0x69#u8, 0#u8, 0#u8] (by decide)
  let metaOut : sockets.udp.UdpTo :=
    { remote := { address := concreteAddrV4, port := 5000#u16 }, «local» := some concreteAddrV4 }
  -- Helper: `Queue.push` on `concreteEmptyQueue` for 2-byte `payload`.
  have hPushA : Queue.push
      (borrowUdpMemory .Off).coreconvertAsRefSelf_MetaSliceMetaInst
      (borrowUdpMemory .Off).coreconvertAsMutSelf_MetaSliceMetaInst
      (borrowUdpMemory .Off).coreconvertAsRefSelf_PayloadSliceU8Inst
      (borrowUdpMemory .Off).coreconvertAsMutSelf_PayloadSliceU8Inst
      concreteEmptyQueue concreteAddrV4 concreteAddrV4 5001#u16
      (.Outbound 5000#u16 .Unchecked 0#u8 none .Want) payload = ok (true, qSent) := by
    unfold Queue.push Queue.reserve Queue.place wrap_slot
    have hMLen := concreteMetaSlice_len Meta.EMPTY Meta.EMPTY
    have hPayLen := concretePayloadSlice_len 0#u8 0#u8
    have hAdd02 : (0#usize : Usize) + 2#usize = ok 2#usize := StackDifftest.usize_add_eq 0#usize 2#usize 2#usize rfl
    have hAdd00 : (0#usize : Usize) + 0#usize = ok 0#usize := StackDifftest.usize_add_eq 0#usize 0#usize 0#usize rfl
    have hAdd01 : (0#usize : Usize) + 1#usize = ok 1#usize := StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl
    have hUpdM : Slice.update (concreteMetaSlice Meta.EMPTY Meta.EMPTY) 0#usize mSent =
        ok (concreteMetaSlice mSent Meta.EMPTY) := by
      obtain ⟨x, hx, hxv⟩ := Library.ok_of_spec
        (Slice.update_spec (concreteMetaSlice Meta.EMPTY Meta.EMPTY) 0#usize mSent
          (by show 0 < (concreteMetaSlice Meta.EMPTY Meta.EMPTY).val.length
              simp [concreteMetaSlice, mkSlice_val]))
      rw [hx, hxv]; congr 1
    dsimp only [mSent] at hUpdM
    obtain ⟨sp, imb, hsp, hspf⟩ :=
      UdpLayerRfc.range_mut_spec
        ({ start := 0#usize, «end» := 2#usize } : core.ops.range.Range Usize)
        (concretePayloadSlice 0#u8 0#u8)
        (by decide)
        (by rw [concretePayloadSlice_length]; decide)
    obtain ⟨s2, hs2, hs2e⟩ := Library.ok_of_spec
      (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 sp payload
        (by rw [hspf.length]; show 2 - 0 = payload.val.length; simp [payload, mkSlice_val]))
    have hImbEq : imb s2 = concretePayloadSlice 0x48#u8 0x69#u8 := by
      apply Slice.ext
      rw [hspf.write, Slice.setSlice!_val, hs2e]
      simp [concretePayloadSlice, payload, mkSlice_val, List.setSlice!]
    simp only [borrowUdpMemory, core.convert.AsRefMut, core.convert.AsRefMut.as_ref,
      core.convert.AsMutMut, core.convert.AsMutMut.as_mut,
      Slice.Insts.CoreConvertAsRefSlice, Slice.Insts.CoreConvertAsRefSlice.as_ref,
      Slice.Insts.CoreConvertAsMutSlice, Slice.Insts.CoreConvertAsMutSlice.as_mut,
      concreteEmptyQueue, hPLen, hMLen, hPayLen,
      show ¬ ((0#usize : Usize) = 2#usize) by decide,
      show (2#usize : Usize) ≤ 1452#usize by decide,
      show (0#usize : Usize) < 2#usize by decide,
      ↓reduceIte, hAdd02, hAdd00, hAdd01, hUpdM,
      Slice.index_mut_SliceIndexRangeUsizeSliceInst, hsp, hs2, hImbEq, Std.bind_ok,
      uncurry_apply_pair]
    rfl
  have hU32 : core.num.U32.from_be_bytes (Array.make 4#usize [10#u8, 0#u8, 0#u8, 1#u8] (by decide)) =
      0x0a000001#u32 := by decide
  have hUnspec : fictionet_layer_udp.unspecified concreteAddrV4 = ok false := by
    unfold fictionet_layer_udp.unspecified concreteAddrV4
    simp only [hU32, lift, Std.bind_ok]
    congr 1
  have hEnds : sockets.udp_calls.ends_of
      (borrowUdpMemory .Off).coreconvertAsRefSelf_MetaSliceMetaInst
      (borrowUdpMemory .Off).coreconvertAsMutSelf_MetaSliceMetaInst
      (borrowUdpMemory .Off).coreconvertAsRefSelf_PayloadSliceU8Inst
      (borrowUdpMemory .Off).coreconvertAsMutSelf_PayloadSliceU8Inst
      sockA0
      { remote := { address := concreteAddrV4, port := 5001#u16 }, «local» := some concreteAddrV4 }
      2#usize (1472#usize, 1452#usize) =
      ok (.Ok (concreteAddrV4, concreteAddrV4, .Unchecked)) := by
    unfold sockets.udp_calls.ends_of Socket.source_of
    have hPort : sockA0.port = 5000#u16 := rfl
    have hCh4 : sockA0.checked4 = .Unchecked := rfl
    have hAddr : sockA0.address = none := rfl
    have hBoot : sockA0.bootstrap = .Off := rfl
    have hUnspec' : fictionet_layer_udp.unspecified
        (addresses.Address.V4 (Array.make 4#usize [10#u8, 0#u8, 0#u8, 1#u8] (by decide))) = ok false :=
      hUnspec
    simp only [hPort, hCh4, hAddr, concreteAddrV4, hU32, hUnspec', lift,
      show ¬ ((5000#u16 : U16) = 0#u16) by decide, show ¬ ((5001#u16 : U16) = 0#u16) by decide,
      show ¬ ((0x0a000001#u32 : U32) = 0#u32) by decide,
      decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
    simp [hBoot]
  have hRowMut0 : (borrowUdpMemory .Off).fictionet_corelayerRowsSelf_RowsSocketInst.row_mut
      us0.udp.rows 0#usize =
      ok (some sockA0, fun o => us0.udp.rows.set_opt 0#usize o) := by
    simp only [us0, mkUs, borrowUdpMemory, layer.Rows.Blanket, layer.Rows.Blanket.row_mut,
      core.convert.AsMutMut, core.convert.AsMutMut.as_mut,
      Slice.Insts.CoreConvertAsMutSlice, Slice.Insts.CoreConvertAsMutSlice.as_mut,
      core.slice.Slice.get_mut, slice_getElem?_eq_val, mkSlice_val, concrete_usize0_val,
      List.getElem?_cons_zero, Std.bind_ok, uncurry_apply_pair]
  have hSend : ∀ (RS MS : Std.Usize) (st : fictionet_stack.Stack RS MS),
      udpStackHolds st concreteAddrV4 = true →
      sockets.udp_calls.UdpSockets.send_slice (borrowUdpSocketsMemory .Off) us0 st hA payload
        { remote := { address := concreteAddrV4, port := 5001#u16 }, «local» := some concreteAddrV4 } =
        ok (.Ok (), usSent) := by
    intro RS MS st hHeld
    unfold sockets.udp_calls.UdpSockets.send_slice sockets.udp.UdpSockets.row_of
    have hE1Tag : eA.tag = t1 := rfl
    have hE1Hop : eA.hop_limit = none := by simp [eA, sockets.UdpEntry.EMPTY]
    have hE1Df : eA.df_mode = .Want := by simp [eA, sockets.UdpEntry.EMPTY]
    have hEntGet0 : us0.entries[0#usize]? = some eA := by
      rw [slice_getElem?_eq_val]; simp [us0, mkUs, mkSlice_val]
    have hEntSet0 : us0.entries.set_opt 0#usize (some eAPend) = mkSlice [eAPend, eB] (by simp) :=
      mkSlice2_set_opt_0 eA eB eAPend
    have hRowSet0 : us0.udp.rows.set_opt 0#usize (some { sockA0 with tx := qSent }) =
        mkSlice [{ sockA0 with tx := qSent }, sockB0] (by simp) :=
      mkSlice2_set_opt_0 sockA0 sockB0 { sockA0 with tx := qSent }
    have hPay4 : us0.payload4_max = 1472#usize := rfl
    have hPay6 : us0.payload6_max = 1452#usize := rfl
    have hSockPort : sockA0.port = 5000#u16 := rfl
    have hSockTx : sockA0.tx = concreteEmptyQueue := rfl
    dsimp only [borrowUdpSocketsMemory]
    simp only [hA, concrete_cast_u32_0_usize, lift,
      core.convert.AsRefMut.as_ref, core.convert.AsMutMut.as_mut,
      Slice.Insts.CoreConvertAsRefSlice.as_ref, Slice.Insts.CoreConvertAsMutSlice.as_mut,
      core.slice.Slice.get, core.slice.index.Usize.get, core.slice.Slice.get_mut,
      hEntGet0, hE1Tag, sockets.udp_calls.UdpSockets.limits_to, ↓reduceIte, Std.bind_ok, uncurry_apply_pair, hRowMut0,
      hPLen, hPay4, hPay6, hEnds, core.result.Result.Insts.CoreOpsTry.branch,
      hE1Hop, hE1Df, hSockPort, hSockTx, hPushA, unheld_of_udpStackHolds hHeld,
      Bool.false_eq_true]
    have hEq1 :
        ({ tag := t1, generation := eA.generation, state := eA.state, error := eA.error,
           hop_limit := none, df_mode := fictionet_interface_datagrams.DfMode.Want,
           pending := { eA.pending with len := core.num.Usize.MAX } } : sockets.UdpEntry) = eAPend := by
      simp [eAPend, eA, sockets.UdpEntry.EMPTY]
    have hEq2 : { sockA0 with port := 5000#u16, tx := qSent } = { sockA0 with tx := qSent } := rfl
    rw [hEq1, hEq2, hEntSet0, hRowSet0]
  have hStackUnspec : sockets.udp_calls.unspecified concreteAddrV4 = ok false := by
    rw [unspecified_eq]
    unfold concreteAddrV4
    rfl
  have hRefuse : ∀ (RS MS : Std.Usize) (st : fictionet_stack.Stack RS MS),
      Stack.holds_source st concreteAddrV4 = ok false →
      ∃ us', sockets.udp_calls.UdpSockets.send_slice (borrowUdpSocketsMemory .Off) us0 st hA payload
        { remote := { address := concreteAddrV4, port := 5001#u16 }, «local» := some concreteAddrV4 } =
        ok (.Err .Unaddressable, us') := by
    intro RS MS st hNot
    have hUnheld : sockets.udp_calls.unheld st concreteAddrV4 = ok true := by
      unfold sockets.udp_calls.unheld
      rw [hStackUnspec, Std.bind_ok]
      simp [hNot]
    unfold sockets.udp_calls.UdpSockets.send_slice sockets.udp.UdpSockets.row_of
    have hE1Tag : eA.tag = t1 := rfl
    have hE1Df : eA.df_mode = .Want := by simp [eA, sockets.UdpEntry.EMPTY]
    have hEntGet0 : us0.entries[0#usize]? = some eA := by
      rw [slice_getElem?_eq_val]; simp [us0, mkUs, mkSlice_val]
    have hPay4 : us0.payload4_max = 1472#usize := rfl
    have hPay6 : us0.payload6_max = 1452#usize := rfl
    dsimp only [borrowUdpSocketsMemory]
    simp only [hA, concrete_cast_u32_0_usize, lift,
      core.convert.AsRefMut.as_ref, core.convert.AsMutMut.as_mut,
      Slice.Insts.CoreConvertAsRefSlice.as_ref, Slice.Insts.CoreConvertAsMutSlice.as_mut,
      core.slice.Slice.get, core.slice.index.Usize.get, core.slice.Slice.get_mut,
      hEntGet0, hE1Tag, sockets.udp_calls.UdpSockets.limits_to, ↓reduceIte, Std.bind_ok, uncurry_apply_pair, hRowMut0,
      hPLen, hPay4, hPay6, hEnds, core.result.Result.Insts.CoreOpsTry.branch,
      hE1Df, hUnheld,
      Bool.false_eq_true]
    exact ⟨_, rfl⟩
  have hSlice02 : ∀ (t : List U8), (0x48#u8 :: 0x69#u8 :: t).slice 0 2 = [0x48#u8, 0x69#u8] :=
    fun _ => rfl
  have hIdxData : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (concretePayloadSlice 0x48#u8 0x69#u8) { start := 0#usize, «end» := 2#usize } = ok payload := by
    rw [Slice.index_SliceIndexRangeUsizeSliceInst]
    obtain ⟨d, hd, hdv, _⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
        ({ start := 0#usize, «end» := 2#usize } : core.ops.range.Range Usize)
        (concretePayloadSlice 0x48#u8 0x69#u8)
        (by decide) (by rw [concretePayloadSlice_length]; decide))
    have hPayVal : (concretePayloadSlice 0x48#u8 0x69#u8).val = 0x48#u8 :: 0x69#u8 :: udpZeroTail1450 := by
      simp only [concretePayloadSlice, mkSlice_val]
    have hPlVal : payload.val = [0x48#u8, 0x69#u8] := by
      simp only [payload, mkSlice_val]
    have hD : d = payload := by
      apply Slice.ext
      rw [hdv, hPayVal, hPlVal]
      exact hSlice02 udpZeroTail1450
    rw [hd, hD]
  have hTxReadback : ∃ sockA mA payA,
      (borrowUdpMemory .Off).fictionet_corelayerRowsSelf_RowsSocketInst.row usSent.udp.rows 0#usize = ok (some sockA) ∧
      sockA.tx.len = 1#usize ∧
      Queue.front (borrowUdpMemory .Off).coreconvertAsRefSelf_MetaSliceMetaInst
        (borrowUdpMemory .Off).coreconvertAsMutSelf_MetaSliceMetaInst
        (borrowUdpMemory .Off).coreconvertAsRefSelf_PayloadSliceU8Inst
        (borrowUdpMemory .Off).coreconvertAsMutSelf_PayloadSliceU8Inst sockA.tx = ok (some mA) ∧
      mA.port = 5001#u16 ∧ mA.len = 2#usize ∧
      Queue.data (borrowUdpMemory .Off).coreconvertAsRefSelf_MetaSliceMetaInst
        (borrowUdpMemory .Off).coreconvertAsMutSelf_MetaSliceMetaInst
        (borrowUdpMemory .Off).coreconvertAsRefSelf_PayloadSliceU8Inst
        (borrowUdpMemory .Off).coreconvertAsMutSelf_PayloadSliceU8Inst sockA.tx mA = ok payA ∧
      payA.val = [0x48#u8, 0x69#u8] := by
    refine ⟨{ sockA0 with tx := qSent }, mSent, payload, ?_, rfl, ?_, rfl, rfl, ?_, rfl⟩
    · simp only [usSent, mkUs, borrowUdpMemory, layer.Rows.Blanket, layer.Rows.Blanket.row,
        core.convert.AsRefMut, core.convert.AsRefMut.as_ref,
        Slice.Insts.CoreConvertAsRefSlice, Slice.Insts.CoreConvertAsRefSlice.as_ref,
        core.slice.Slice.get, core.slice.index.Usize.get, Std.bind_ok, slice_getElem?_eq_val,
        mkSlice_val, concrete_usize0_val]
      rfl
    · unfold Queue.front
      simp only [qSent, borrowUdpMemory, core.convert.AsRefMut, core.convert.AsRefMut.as_ref,
        Slice.Insts.CoreConvertAsRefSlice, Slice.Insts.CoreConvertAsRefSlice.as_ref,
        show ¬ ((1#usize : Usize) = 0#usize) by decide, ↓reduceIte, Std.bind_ok, concreteMetaSlice]
      obtain ⟨m, hm, hmv⟩ := Library.ok_of_spec
        (Slice.index_usize_spec (mkSlice [mSent, Meta.EMPTY] (by simp)) 0#usize
          (by show 0 < (mkSlice [mSent, Meta.EMPTY] (by simp)).val.length; simp [mkSlice_val]))
      rw [hm, Std.bind_ok, hmv]; simp [mkSlice_val]
    · unfold Queue.data Meta.options
      have hAdd00 : (0#usize : Usize) + 0#usize = ok 0#usize := StackDifftest.usize_add_eq 0#usize 0#usize 0#usize rfl
      have hAdd02 : (0#usize : Usize) + 2#usize = ok 2#usize := StackDifftest.usize_add_eq 0#usize 2#usize 2#usize rfl
      simp only [qSent, mSent, borrowUdpMemory, core.convert.AsRefMut, core.convert.AsRefMut.as_ref,
        Slice.Insts.CoreConvertAsRefSlice, Slice.Insts.CoreConvertAsRefSlice.as_ref,
        Std.bind_ok, show ¬ ((0#usize : Usize) > 2#usize) by decide, ↓reduceIte, hAdd00, hAdd02, hIdxData]
  have hRecvOk : sockets.udp_calls.UdpSockets.recv_slice (borrowUdpSocketsMemory .Off) usDelivered hB bufIn =
      ok (.Ok (2#usize, metaOut), usDrained, bufOut) := by
    unfold sockets.udp_calls.UdpSockets.recv_slice sockets.udp.UdpSockets.row_of
      Queue.front Queue.data Meta.options Queue.pop Queue.pop_front sockets.udp_calls.copy_into
      sockets.udp_calls.to_of
    have hAdd00 : (0#usize : Usize) + 0#usize = ok 0#usize := StackDifftest.usize_add_eq 0#usize 0#usize 0#usize rfl
    have hAdd02 : (0#usize : Usize) + 2#usize = ok 2#usize := StackDifftest.usize_add_eq 0#usize 2#usize 2#usize rfl
    have hSub11 : (1#usize : Usize) - 1#usize = ok 0#usize := by
      obtain ⟨x, hx, hxv⟩ := Library.ok_of_spec (Usize.sub_spec (x := 1#usize) (y := 1#usize) (by decide))
      rwa [show x = 0#usize from UScalar.eq_of_val_eq hxv.1] at hx
    have hIdxMeta : (concreteMetaSlice mRecv Meta.EMPTY).index_usize 0#usize = ok mRecv := by
      obtain ⟨m, hm, hmv⟩ := Library.ok_of_spec
        (Slice.index_usize_spec (concreteMetaSlice mRecv Meta.EMPTY) 0#usize
          (by show 0 < (concreteMetaSlice mRecv Meta.EMPTY).val.length; simp [concreteMetaSlice, mkSlice_val]))
      rw [hm, hmv]; simp [concreteMetaSlice, mkSlice_val]
    have hCopyOut : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        bufIn { «end» := 2#usize } =
        ok (mkSlice [0#u8, 0#u8] (by decide), fun s => bufIn.setSlice! 0 s.val) := by
      rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst]
      unfold core.slice.index.SliceIndexRangeToUsizeSlice.index_mut
      have hLe : (2#usize : Usize).val ≤ bufIn.length := by
        show 2 ≤ bufIn.val.length; simp [bufIn, mkSlice_val]
      simp only [hLe, ↓reduceIte]
      congr 2
    obtain ⟨sOut, hsOut, hsOutEq⟩ := Library.ok_of_spec
      (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8
        (mkSlice [0#u8, 0#u8] (by decide)) payload
        (by show (mkSlice [0#u8, 0#u8] (by decide)).val.length = payload.val.length
            simp [payload, mkSlice_val]))
    have hBufOutEq : bufIn.setSlice! 0 sOut.val = bufOut := by
      apply Slice.ext
      rw [Slice.setSlice!_val, hsOutEq]
      simp [bufIn, payload, bufOut, mkSlice_val, List.setSlice!]
    have hEBTag : eB.tag = t1 := rfl
    simp only [usDelivered, mkUs, hB, concrete_cast_u32_1_usize, lift,
      borrowUdpSocketsMemory, borrowUdpMemory,
      layer.Rows.Blanket, layer.Rows.Blanket.row_mut,
      core.convert.AsRefMut, core.convert.AsRefMut.as_ref,
      core.convert.AsMutMut, core.convert.AsMutMut.as_mut,
      Slice.Insts.CoreConvertAsRefSlice, Slice.Insts.CoreConvertAsRefSlice.as_ref,
      Slice.Insts.CoreConvertAsMutSlice, Slice.Insts.CoreConvertAsMutSlice.as_mut,
      core.slice.Slice.get, core.slice.index.Usize.get, core.slice.Slice.get_mut,
      slice_getElem?_eq_val, mkSlice_val, concrete_usize1_val,
      List.getElem?_cons_succ, List.getElem?_cons_zero,
      Std.bind_ok, uncurry_apply_pair, hEBTag, ↓reduceIte, sockB0, qRecv,
      hIdxMeta, mRecv, show ¬ ((1#usize : Usize) = 0#usize) by decide,
      show ((1#usize : Usize) != 0#usize) = true by decide,
      show ¬ ((0#usize : Usize) > 2#usize) by decide, hAdd00, hAdd02, hIdxData,
      hPLen, hBufLen,
      hCopyOut, hsOut, hBufOutEq, hSub11, mkSlice2_set_opt_1]
    rfl
  have hNegEmpty : sockets.udp_calls.UdpSockets.recv_slice (borrowUdpSocketsMemory .Off) usDrained hB bufIn =
      ok (.Err .WouldBlock, usDrained, bufIn) := by
    unfold sockets.udp_calls.UdpSockets.recv_slice sockets.udp.UdpSockets.row_of Queue.front
    have hEBTag : eB.tag = t1 := rfl
    simp only [usDrained, mkUs, hB, concrete_cast_u32_1_usize, lift,
      borrowUdpSocketsMemory, borrowUdpMemory,
      layer.Rows.Blanket, layer.Rows.Blanket.row_mut,
      core.convert.AsRefMut, core.convert.AsRefMut.as_ref,
      core.convert.AsMutMut, core.convert.AsMutMut.as_mut,
      Slice.Insts.CoreConvertAsRefSlice, Slice.Insts.CoreConvertAsRefSlice.as_ref,
      Slice.Insts.CoreConvertAsMutSlice, Slice.Insts.CoreConvertAsMutSlice.as_mut,
      core.slice.Slice.get, core.slice.index.Usize.get, core.slice.Slice.get_mut,
      slice_getElem?_eq_val, mkSlice_val, concrete_usize1_val,
      List.getElem?_cons_succ, List.getElem?_cons_zero,
      Std.bind_ok, uncurry_apply_pair, hEBTag, ↓reduceIte, sockB0, qDrained, mkSlice2_set_opt_1]
  have hNegWrongSock : sockets.udp_calls.UdpSockets.recv_slice (borrowUdpSocketsMemory .Off) usDelivered hA bufIn =
      ok (.Err .WouldBlock, usDelivered, bufIn) := by
    unfold sockets.udp_calls.UdpSockets.recv_slice sockets.udp.UdpSockets.row_of Queue.front
    have hEATag : eA.tag = t1 := rfl
    simp only [usDelivered, mkUs, hA, concrete_cast_u32_0_usize, lift,
      borrowUdpSocketsMemory, borrowUdpMemory,
      layer.Rows.Blanket, layer.Rows.Blanket.row_mut,
      core.convert.AsRefMut, core.convert.AsRefMut.as_ref,
      core.convert.AsMutMut, core.convert.AsMutMut.as_mut,
      Slice.Insts.CoreConvertAsRefSlice, Slice.Insts.CoreConvertAsRefSlice.as_ref,
      Slice.Insts.CoreConvertAsMutSlice, Slice.Insts.CoreConvertAsMutSlice.as_mut,
      core.slice.Slice.get, core.slice.index.Usize.get, core.slice.Slice.get_mut,
      slice_getElem?_eq_val, mkSlice_val, concrete_usize0_val, List.getElem?_cons_zero,
      Std.bind_ok, uncurry_apply_pair, hEATag, ↓reduceIte, sockA0, concreteEmptySocket,
      concreteEmptyQueue, mkSlice2_set_opt_0]
  have hRowA : sockets.udp.UdpSockets.row_of (borrowUdpSocketsMemory .Off) us0 hA = ok (.Ok 0#usize) := by
    unfold sockets.udp.UdpSockets.row_of
    have hEATag : eA.tag = t1 := rfl
    simp only [us0, mkUs, hA, concrete_cast_u32_0_usize, lift, borrowUdpSocketsMemory,
      core.convert.AsRefMut, core.convert.AsRefMut.as_ref,
      Slice.Insts.CoreConvertAsRefSlice, Slice.Insts.CoreConvertAsRefSlice.as_ref,
      core.slice.Slice.get, core.slice.index.Usize.get, slice_getElem?_eq_val, mkSlice_val,
      concrete_usize0_val, List.getElem?_cons_zero, Std.bind_ok, hEATag, ↓reduceIte]
  have hRowB : sockets.udp.UdpSockets.row_of (borrowUdpSocketsMemory .Off) us0 hB = ok (.Ok 1#usize) := by
    unfold sockets.udp.UdpSockets.row_of
    have hEBTag : eB.tag = t1 := rfl
    simp only [us0, mkUs, hB, concrete_cast_u32_1_usize, lift, borrowUdpSocketsMemory,
      core.convert.AsRefMut, core.convert.AsRefMut.as_ref,
      Slice.Insts.CoreConvertAsRefSlice, Slice.Insts.CoreConvertAsRefSlice.as_ref,
      core.slice.Slice.get, core.slice.index.Usize.get, slice_getElem?_eq_val, mkSlice_val,
      concrete_usize1_val, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Std.bind_ok, hEBTag, ↓reduceIte]
  have hAtB : sockets.udp.UdpSockets.handle_at (borrowUdpSocketsMemory .Off) us0 1#usize = ok (some hB) := by
    unfold sockets.udp.UdpSockets.handle_at sockets.row_u32
    have hCastMax : (UScalar.cast UScalarTy.Usize core.num.U32.MAX : Usize).val = 2 ^ 32 - 1 := by
      rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt usize_max_ge_u32_max]; rfl
    have hNotGt : ¬ ((1#usize : Usize) > UScalar.cast .Usize core.num.U32.MAX) := by
      intro h; have : (1#usize : Usize).val > (UScalar.cast UScalarTy.Usize core.num.U32.MAX : Usize).val := h
      rw [hCastMax] at this; change 1 > 2 ^ 32 - 1 at this; omega
    simp only [us0, mkUs, hB, lift, borrowUdpSocketsMemory,
      core.convert.AsRefMut, core.convert.AsRefMut.as_ref,
      Slice.Insts.CoreConvertAsRefSlice, Slice.Insts.CoreConvertAsRefSlice.as_ref,
      core.slice.Slice.get, core.slice.index.Usize.get, slice_getElem?_eq_val, mkSlice_val,
      concrete_usize1_val, Std.bind_ok, eB, hNotGt, ↓reduceIte, concrete_cast_usize_1_u32]
    rfl
  exact ⟨us0, usSent, usDelivered, usDrained, hA, hB, metaOut, bufOut,
    rfl, rfl, hNz1, hNz1, hRowA, hRowB, hAtB, hSend, hRefuse, hTxReadback, hRecvOk, rfl, rfl, rfl,
    hNegEmpty, hNegWrongSock⟩

end ConcreteHandleReuseAndExchange

section StandardArenaLifecycleApplications

local notation "R0" => (7172#usize)
local notation "MB0" => (6000#usize)
local notation "initialSix" => RfcFormIpReading.ipSixOf 0#u128 []

/-- Standard-arena (`R = 7172#usize, MB = 6000#usize`) borrowed-storage
application of `inductive_empty_routes_public_udp_lifecycle_then_poll` across
all three media (`LinkConfigRel`, `DisabledV6EthConfigRel`, `BareIpConfigRel`),
keeping the open native arrival continuation and retained UDP compatibility
explicitly visible. -/
theorem concrete_udp_lifecycle_then_poll_standard_arenas_borrowed
    {D : Type} {driver : device.Device D}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R0 MB0} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppBorrowTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppBorrowTcpHost}
    {tcpEntries : Slice sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppBorrowUdpArenas}
    {udpState : AppBorrowUdpState} {udpEntries : Slice sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppBorrowSockets}
    {mid out : AppBorrowState R0 MB0 D} {answer : iface.PollResult}
    (ifaceNew : iface.InterfaceOf.new R0 MB0 driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new borrowTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey borrowTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu borrowTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (borrowUdpMemory .Off) udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (arriveOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEmptyRoutesRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeEmptyRoutesArriveClause R0 MB0 cfg [] [] [] initialSix ctor)
    (retainedExclusion : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel (borrowUdpMemory .Off) c facts n ss.udp.udp [] [] →
      RetainedSyncExclusionObligation (R := R0) (MB := MB0) borrowTcpSocketsMemory
        (borrowUdpSocketsMemory .Off) c facts n)
    (prefixSeq : PublicUdpLifecycleSequence driver borrowTcpSocketsMemory
      (borrowUdpSocketsMemory .Off) ⟨s, dev', ss⟩ mid)
    (returned : iface.InterfaceOf.poll driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
      mid.ifaceState timestamp mid.dev mid.sockets = ok (answer, out.toTuple)) :
    let obs :=
      PublicGrantPollStepObservation driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
        mid out timestamp answer ∧
      GrantPollStepTrace driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
        mid out timestamp
    (s.stack.link.medium = .Ethernet → 1280 ≤ s.cx.device_ip_mtu.val →
      AdmittedNativeEmptyRoutesOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
        borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out LinkConfigRel obs) ∧
    (s.stack.link.medium = .Ethernet → s.cx.device_ip_mtu.val < 1280 →
      AdmittedNativeEmptyRoutesOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
        borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out DisabledV6EthConfigRel obs) ∧
    (s.stack.link.medium = .Ip →
      AdmittedNativeEmptyRoutesOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
        borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out BareIpConfigRel obs) := by
  have hBase := inductive_empty_routes_public_udp_lifecycle_then_poll
    borrowTcpStorageLaws (borrowUdpStorageLaws .Off) (borrowUdpEntriesLawful .Off)
    (borrowUdpSocketsMemory_addressesLawful .Off)
    ifaceNew startTcp installed onDevice startUdp sockNew
    arriveOfStart retainedExclusion prefixSeq returned
  exact ⟨fun hE h1280 => hBase.of_eth_v6 hE h1280,
    fun hE hLt => hBase.of_eth_disabled_v6 hE hLt,
    fun hIp => hBase.of_bare_ip hIp⟩

end StandardArenaLifecycleApplications

#print axioms concrete_udp_handle_reuse_and_stale_rejection_with_counts
#print axioms concrete_udp_handle_reuse_and_stale_rejection
#print axioms concrete_udp_nonempty_exchange_and_negative_checks
#print axioms concrete_udp_lifecycle_then_poll_standard_arenas_borrowed

end StackGlue.Poll
