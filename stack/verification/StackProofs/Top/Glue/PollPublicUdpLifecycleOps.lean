import StackProofs.Top.Glue.PollPublicUdpLifecycleHandlesCore
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_bind
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_close
import FictionetStack.Groups.sockets_udp_calls_ends_of
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_send_written
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_recv
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_recv_slice
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_set_options
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_take_icmp_error

/-! # Per-operation `UdpSocketTableInv` preservation across `UdpSockets` facade methods

Proves `UdpSocketTableInv`, `count`, `too_big`, and `chosen` preservation for
`UdpSockets.bind`, `close`, `send_slice`, `send_room`, `send_written`, `recv`,
`recv_slice`, `set_options`, and `take_icmp_error`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section FacadeTablePreservation

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- `UdpSockets.bind` preserves `UdpSocketTableInv`, `entries`, `count`,
`too_big`, and `chosen`. -/
theorem udpSockets_bind_preserves_tableInv
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    {us us' : UdpSocks} {h : sockets.UdpHandle} {loc : sockets.ListenEndpoint}
    {res : core.result.Result Unit sockets.udp.BindError}
    (inv : UdpSocketTableInv udp us) (hNz : h.tag ≠ 0#u64)
    (hBind : sockets.udp_calls.UdpSockets.bind udp us h loc = ok (res, us')) :
    UdpSocketTableInv udp us' ∧
    us'.entries = us.entries ∧ us'.count = us.count ∧
    us'.udp.too_big = us.udp.too_big ∧ us'.udp.chosen = us.udp.chosen := by
  unfold sockets.udp_calls.UdpSockets.bind at hBind
  obtain ⟨r, hRowOf, hBind⟩ := Library.bind_ok_inv hBind
  cases r with
  | Err _ =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hBind)
    exact ⟨inv, rfl, rfl, rfl, rfl⟩
  | Ok slot =>
    dsimp only at hBind
    obtain ⟨_, es, eSlot, _, hRef, _, _, hGetSlot, hNamedSlot, _⟩ :=
      (inv.row_of_nonzero_tag_iff hNz slot).mp hRowOf
    split at hBind
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hBind)
      exact ⟨inv, rfl, rfl, rfl, rfl⟩
    · obtain ⟨oRow, rowBack, _, hRowMut⟩ := udpRows.1 us.udp.rows slot
      rw [hRowMut, Std.bind_ok] at hBind
      cases oRow with
      | none =>
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hBind)
        rw [udpRows.2.2.2 us.udp.rows slot rowBack hRowMut]
        exact ⟨inv, rfl, rfl, rfl, rfl⟩
      | some row =>
        simp only [uncurry_apply_pair] at hBind
        have hStep (rowFinal : Socket U P) :
            UdpSocketTableInv udp { us with udp := { us.udp with rows := rowBack (some rowFinal) } } := by
          obtain ⟨hc, hr⟩ := udpRows.2.1 us.udp.rows slot row rowBack hRowMut rowFinal
          exact inv.of_named_row_only hRef hGetSlot hNamedSlot hc
            (fun j hj => by rw [hr j]; simp only [hj, ↓reduceIte])
        split at hBind
        · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hBind)
          exact ⟨hStep row, rfl, rfl, rfl, rfl⟩
        · obtain ⟨⟨bo, row1⟩, _, hBind⟩ := Library.bind_ok_inv hBind
          cases bo with
          | Bound _ =>
            obtain ⟨row2, _, hTail⟩ := Library.bind_ok_inv hBind
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hTail)
            exact ⟨hStep row2, rfl, rfl, rfl, rfl⟩
          | Refused _ =>
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hBind)
            exact ⟨hStep row1, rfl, rfl, rfl, rfl⟩

/-- `UdpSockets.close` preserves `UdpSocketTableInv`, `count`, `too_big`, and
`chosen`. -/
theorem udpSockets_close_preserves_tableInv
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {us us' : UdpSocks} {h : sockets.UdpHandle} {res : core.result.Result Unit sockets.InvalidHandle}
    (inv : UdpSocketTableInv udp us) (hNz : h.tag ≠ 0#u64)
    (hClose : sockets.udp_calls.UdpSockets.close udp us h = ok (res, us')) :
    UdpSocketTableInv udp us' ∧
    us'.count = us.count ∧ us'.udp.too_big = us.udp.too_big ∧ us'.udp.chosen = us.udp.chosen := by
  unfold sockets.udp_calls.UdpSockets.close at hClose
  obtain ⟨r, hRowOf, hClose⟩ := Library.bind_ok_inv hClose
  cases r with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hClose
    obtain ⟨_, _, hClose⟩ := Library.bind_ok_inv hClose
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hClose)
    exact ⟨inv, rfl, rfl, rfl⟩
  | Ok slot =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hClose
    obtain ⟨_, es, eSlot, _, hRef, _, _, hGetSlot, hNamedSlot, _⟩ :=
      (inv.row_of_nonzero_tag_iff hNz slot).mp hRowOf
    obtain ⟨oRow, rowBack, _, hRowMut⟩ := udpRows.1 us.udp.rows slot
    rw [hRowMut, Std.bind_ok] at hClose
    obtain ⟨tRows, hTRows, hClose⟩ := Library.bind_ok_inv hClose
    obtain ⟨es0, eBack, hRef0, hMut0, hView0⟩ := entriesLaw us.entries
    obtain rfl := Library.ok_inj (hRef.symm.trans hRef0)
    rw [hMut0, Std.bind_ok] at hClose
    simp only [core.slice.Slice.get_mut, Std.bind_ok, uncurry_apply_pair, hGetSlot] at hClose
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hClose)
    have hRowsFrame : (udpRowsOf udp).count tRows = (udpRowsOf udp).count us.udp.rows ∧
        ∀ j, j ≠ slot → (udpRowsOf udp).row tRows j = (udpRowsOf udp).row us.udp.rows j := by
      cases oRow with
      | none =>
        obtain rfl := Library.ok_inj hTRows
        rw [udpRows.2.2.2 us.udp.rows slot rowBack hRowMut]; exact ⟨rfl, fun _ _ => rfl⟩
      | some row =>
        obtain ⟨row1, _, hClr⟩ := Library.bind_ok_inv hTRows
        obtain ⟨q, _, hRet⟩ := Library.bind_ok_inv hClr
        obtain rfl := Library.ok_inj hRet
        obtain ⟨hc, hr⟩ := udpRows.2.1 us.udp.rows slot row rowBack hRowMut _
        exact ⟨hc, fun j hj => by rw [hr j]; simp only [hj, ↓reduceIte]⟩
    let eUpd : sockets.UdpEntry := { eSlot with icmp := none, pending := sockets.udp.Pending.NONE }
    have hRefNew := hView0 (es.set_opt slot (some eUpd)) (by simp [Slice.length, Slice.set_opt_val_eq])
    exact ⟨inv.of_named_slot_update (eNew := eUpd) hRef hGetSlot hNamedSlot ⟨rfl, rfl, rfl⟩ hRefNew
      hRowsFrame.1 hRowsFrame.2, rfl, rfl, rfl⟩

/-- `UdpSockets.send_slice` preserves `UdpSocketTableInv`, `count`, `too_big`,
and `chosen` on every return. -/
theorem udpSockets_send_slice_preserves_tableInv
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {us us' : UdpSocks} {h : sockets.UdpHandle} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {res : core.result.Result Unit sockets.udp.UdpSendError}
    (inv : UdpSocketTableInv udp us) (hNz : h.tag ≠ 0#u64)
    (hSend : sockets.udp_calls.UdpSockets.send_slice udp us h data to_ = ok (res, us')) :
    UdpSocketTableInv udp us' ∧
    us'.count = us.count ∧ us'.udp.too_big = us.udp.too_big ∧ us'.udp.chosen = us.udp.chosen := by
  unfold sockets.udp_calls.UdpSockets.send_slice at hSend
  obtain ⟨r, hRowOf, hSend⟩ := Library.bind_ok_inv hSend
  cases r with
  | Err _ =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hSend)
    exact ⟨inv, rfl, rfl, rfl⟩
  | Ok slot =>
    dsimp only at hSend
    obtain ⟨_, es, eSlot, _, hRef, _, _, hGetSlot, hNamedSlot, _⟩ :=
      (inv.row_of_nonzero_tag_iff hNz slot).mp hRowOf
    obtain ⟨es0, eBack, hRef0, hMut0, hView0⟩ := entriesLaw us.entries
    obtain rfl := Library.ok_inj (hRef.symm.trans hRef0)
    rw [hMut0, Std.bind_ok] at hSend
    simp only [core.slice.Slice.get_mut, Std.bind_ok, uncurry_apply_pair, hGetSlot] at hSend
    obtain ⟨oRow, rowBack, _, hRowMut⟩ := udpRows.1 us.udp.rows slot
    rw [hRowMut, Std.bind_ok] at hSend
    let eUpd : sockets.UdpEntry := { eSlot with pending := { eSlot.pending with len := core.num.Usize.MAX } }
    have hRefNew := hView0 (es.set_opt slot (some eUpd)) (by simp [Slice.length, Slice.set_opt_val_eq])
    cases oRow with
    | none =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hSend)
      rw [udpRows.2.2.2 us.udp.rows slot rowBack hRowMut]
      exact ⟨inv.of_named_slot_update (eNew := eUpd) hRef hGetSlot hNamedSlot ⟨rfl, rfl, rfl⟩ hRefNew rfl
        (fun _ _ => rfl), rfl, rfl, rfl⟩
    | some row =>
      obtain ⟨r1, _, hSend⟩ := Library.bind_ok_inv hSend
      cases r1 with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hSend
        obtain ⟨_, _, hSend⟩ := Library.bind_ok_inv hSend
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hSend)
        obtain ⟨hc, hr⟩ := udpRows.2.1 us.udp.rows slot row rowBack hRowMut row
        exact ⟨inv.of_named_slot_update (eNew := eUpd) hRef hGetSlot hNamedSlot ⟨rfl, rfl, rfl⟩ hRefNew hc
          (fun j hj => by rw [hr j]; simp only [hj, ↓reduceIte]), rfl, rfl, rfl⟩
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hSend
        obtain ⟨⟨b, q⟩, _, hSend⟩ := Library.bind_ok_inv hSend
        simp only [uncurry_apply_pair] at hSend
        cases b with
        | true =>
          simp only [↓reduceIte] at hSend
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hSend)
          obtain ⟨hc, hr⟩ := udpRows.2.1 us.udp.rows slot row rowBack hRowMut { row with tx := q }
          exact ⟨inv.of_named_slot_update (eNew := eUpd) hRef hGetSlot hNamedSlot ⟨rfl, rfl, rfl⟩ hRefNew hc
            (fun j hj => by rw [hr j]; simp only [hj, ↓reduceIte]), rfl, rfl, rfl⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hSend
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hSend)
          obtain ⟨hc, hr⟩ := udpRows.2.1 us.udp.rows slot row rowBack hRowMut { row with tx := q }
          exact ⟨inv.of_named_slot_update (eNew := eUpd) hRef hGetSlot hNamedSlot ⟨rfl, rfl, rfl⟩ hRefNew hc
            (fun j hj => by rw [hr j]; simp only [hj, ↓reduceIte]), rfl, rfl, rfl⟩

/-- `UdpSockets.send_room` preserves `UdpSocketTableInv`, `count`, `too_big`,
and `chosen` for any writeback slice supplied to its continuation. -/
theorem udpSockets_send_room_preserves_tableInv
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {us : UdpSocks} {h : sockets.UdpHandle} {len : Usize} {to_ : sockets.udp.UdpTo}
    {res : core.result.Result (Slice U8) sockets.udp.UdpSendError}
    {back : core.result.Result (Slice U8) sockets.udp.UdpSendError → UdpSocks}
    (inv : UdpSocketTableInv udp us) (hNz : h.tag ≠ 0#u64)
    (hRoom : sockets.udp_calls.UdpSockets.send_room udp us h len to_ = ok (res, back))
    (written : core.result.Result (Slice U8) sockets.udp.UdpSendError) :
    UdpSocketTableInv udp (back written) ∧
    (back written).count = us.count ∧
    (back written).udp.too_big = us.udp.too_big ∧
    (back written).udp.chosen = us.udp.chosen := by
  unfold sockets.udp_calls.UdpSockets.send_room at hRoom
  obtain ⟨r, hRowOf, hRoom⟩ := Library.bind_ok_inv hRoom
  cases r with
  | Err _ =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hRoom)
    exact ⟨inv, rfl, rfl, rfl⟩
  | Ok slot =>
    dsimp only at hRoom
    obtain ⟨_, es, eSlot, _, hRef, _, _, hGetSlot, hNamedSlot, _⟩ :=
      (inv.row_of_nonzero_tag_iff hNz slot).mp hRowOf
    obtain ⟨es0, eBack0, hRef0, hMut0, hView0⟩ := entriesLaw us.entries
    obtain rfl := Library.ok_inj (hRef.symm.trans hRef0)
    rw [hMut0, Std.bind_ok] at hRoom
    simp only [core.slice.Slice.get_mut, Std.bind_ok, uncurry_apply_pair, hGetSlot] at hRoom
    let eUpd0 : sockets.UdpEntry := { eSlot with pending := { eSlot.pending with len := core.num.Usize.MAX } }
    let esMid := es.set_opt slot (some eUpd0)
    have hRefMid := hView0 esMid (by simp [esMid, Slice.length, Slice.set_opt_val_eq])
    obtain ⟨oRow, rowBack, _, hRowMut⟩ := udpRows.1 us.udp.rows slot
    rw [hRowMut, Std.bind_ok] at hRoom
    cases oRow with
    | none =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hRoom)
      dsimp only
      rw [udpRows.2.2.2 us.udp.rows slot rowBack hRowMut]
      exact ⟨inv.of_named_slot_update (eNew := eUpd0) hRef hGetSlot hNamedSlot ⟨rfl, rfl, rfl⟩ hRefMid rfl
        (fun _ _ => rfl), rfl, rfl, rfl⟩
    | some row =>
      obtain ⟨r1, _, hRoom⟩ := Library.bind_ok_inv hRoom
      cases r1 with
      | Err _ =>
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hRoom)
        obtain ⟨hc, hr⟩ := udpRows.2.1 us.udp.rows slot row rowBack hRowMut row
        exact ⟨inv.of_named_slot_update (eNew := eUpd0) hRef hGetSlot hNamedSlot ⟨rfl, rfl, rfl⟩ hRefMid hc
          (fun j hj => by rw [hr j]; simp only [hj, ↓reduceIte]), rfl, rfl, rfl⟩
      | Ok ends =>
        obtain ⟨o2, _, hRoom⟩ := Library.bind_ok_inv hRoom
        cases o2 with
        | none =>
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hRoom)
          obtain ⟨hc, hr⟩ := udpRows.2.1 us.udp.rows slot row rowBack hRowMut row
          exact ⟨inv.of_named_slot_update (eNew := eUpd0) hRef hGetSlot hNamedSlot ⟨rfl, rfl, rfl⟩ hRefMid hc
            (fun j hj => by rw [hr j]; simp only [hj, ↓reduceIte]), rfl, rfl, rfl⟩
        | some place =>
          dsimp only at hRoom
          obtain ⟨es1, eBack1, hRef1, hMut1, hView1⟩ := entriesLaw (eBack0 esMid)
          obtain rfl := Library.ok_inj (hRefMid.symm.trans hRef1)
          rw [hMut1, Std.bind_ok] at hRoom
          have hLtS : slot.val < es.val.length := by
            rw [slice_getElem?_eq_val] at hGetSlot
            exact (List.getElem?_eq_some_iff.mp hGetSlot).1
          have hGetMid : esMid[slot]? = some eUpd0 :=
            slice_set_opt_some_getElem?_self es slot eUpd0 hLtS
          simp only [Std.bind_ok, uncurry_apply_pair, hGetMid] at hRoom
          obtain ⟨_, _, hRoom⟩ := Library.bind_ok_inv hRoom
          obtain ⟨⟨_, _⟩, _, hRoom⟩ := Library.bind_ok_inv hRoom
          obtain ⟨⟨_, _⟩, _, hRoom⟩ := Library.bind_ok_inv hRoom
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hRoom)
          let eUpd1 : sockets.UdpEntry :=
            { eUpd0 with pending :=
                { «local» := ends.1, remote := ends.2.1, port := to_.remote.port,
                  source := ends.2.2, place, len } }
          have hSetEq : esMid.set_opt slot (some eUpd1) = es.set_opt slot (some eUpd1) := by
            apply Slice.ext
            simp [esMid, Slice.set_opt_val_eq, list_set_opt_some, List.set_set]
          have hRefFinal : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref
              (eBack1 (esMid.set_opt slot (some eUpd1))) = ok (es.set_opt slot (some eUpd1)) := by
            rw [← hSetEq]
            exact hView1 _ (by simp [Slice.length, Slice.set_opt_val_eq])
          obtain ⟨hc, hr⟩ := udpRows.2.1 us.udp.rows slot row rowBack hRowMut _
          exact ⟨inv.of_named_slot_update (eNew := eUpd1) hRef hGetSlot hNamedSlot ⟨rfl, rfl, rfl⟩ hRefFinal hc
            (fun j hj => by rw [hr j]; simp only [hj, ↓reduceIte]), rfl, rfl, rfl⟩

/-- `UdpSockets.send_written` preserves `UdpSocketTableInv`, `count`,
`too_big`, and `chosen`. -/
theorem udpSockets_send_written_preserves_tableInv
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {us us' : UdpSocks} {h : sockets.UdpHandle}
    {res : core.result.Result Unit sockets.udp.UdpSendError}
    (inv : UdpSocketTableInv udp us) (hNz : h.tag ≠ 0#u64)
    (hWr : sockets.udp_calls.UdpSockets.send_written udp us h = ok (res, us')) :
    UdpSocketTableInv udp us' ∧
    us'.count = us.count ∧ us'.udp.too_big = us.udp.too_big ∧ us'.udp.chosen = us.udp.chosen := by
  unfold sockets.udp_calls.UdpSockets.send_written at hWr
  obtain ⟨r, hRowOf, hWr⟩ := Library.bind_ok_inv hWr
  cases r with
  | Err _ =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hWr)
    exact ⟨inv, rfl, rfl, rfl⟩
  | Ok slot =>
    dsimp only at hWr
    obtain ⟨_, es, eSlot, _, hRef, _, _, hGetSlot, hNamedSlot, _⟩ :=
      (inv.row_of_nonzero_tag_iff hNz slot).mp hRowOf
    obtain ⟨es0, eBack, hRef0, hMut0, hView0⟩ := entriesLaw us.entries
    obtain rfl := Library.ok_inj (hRef.symm.trans hRef0)
    rw [hMut0, Std.bind_ok] at hWr
    simp only [core.slice.Slice.get_mut, Std.bind_ok, uncurry_apply_pair, hGetSlot] at hWr
    let eUpd : sockets.UdpEntry := { eSlot with pending := sockets.udp.Pending.NONE }
    have hRefNew := hView0 (es.set_opt slot (some eUpd)) (by simp [Slice.length, Slice.set_opt_val_eq])
    split at hWr
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hWr)
      exact ⟨inv.of_named_slot_update (eNew := eUpd) hRef hGetSlot hNamedSlot ⟨rfl, rfl, rfl⟩ hRefNew rfl
        (fun _ _ => rfl), rfl, rfl, rfl⟩
    · obtain ⟨_, _, hWr⟩ := Library.bind_ok_inv hWr
      obtain ⟨oRow, rowBack, _, hRowMut⟩ := udpRows.1 us.udp.rows slot
      rw [hRowMut, Std.bind_ok] at hWr
      cases oRow with
      | none =>
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hWr)
        rw [udpRows.2.2.2 us.udp.rows slot rowBack hRowMut]
        exact ⟨inv.of_named_slot_update (eNew := eUpd) hRef hGetSlot hNamedSlot ⟨rfl, rfl, rfl⟩ hRefNew rfl
          (fun _ _ => rfl), rfl, rfl, rfl⟩
      | some row =>
        obtain ⟨_, _, hWr⟩ := Library.bind_ok_inv hWr
        obtain ⟨b, _, hWr⟩ := Library.bind_ok_inv hWr
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hWr
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hWr)
          obtain ⟨hc, hr⟩ := udpRows.2.1 us.udp.rows slot row rowBack hRowMut row
          exact ⟨inv.of_named_slot_update (eNew := eUpd) hRef hGetSlot hNamedSlot ⟨rfl, rfl, rfl⟩ hRefNew hc
            (fun j hj => by rw [hr j]; simp only [hj, ↓reduceIte]), rfl, rfl, rfl⟩
        | true =>
          simp only [↓reduceIte] at hWr
          obtain ⟨⟨o3, q⟩, _, hWr⟩ := Library.bind_ok_inv hWr
          cases o3 <;>
          · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hWr)
            obtain ⟨hc, hr⟩ := udpRows.2.1 us.udp.rows slot row rowBack hRowMut { row with tx := q }
            exact ⟨inv.of_named_slot_update (eNew := eUpd) hRef hGetSlot hNamedSlot ⟨rfl, rfl, rfl⟩ hRefNew hc
              (fun j hj => by rw [hr j]; simp only [hj, ↓reduceIte]), rfl, rfl, rfl⟩

/-- `UdpSockets.recv` preserves `UdpSocketTableInv`, `entries`, `count`,
`too_big`, and `chosen`. -/
theorem udpSockets_recv_preserves_tableInv
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    {us us' : UdpSocks} {h : sockets.UdpHandle}
    {res : core.result.Result (Slice U8 × sockets.udp.UdpTo) sockets.udp.UdpRecvError}
    (inv : UdpSocketTableInv udp us) (hNz : h.tag ≠ 0#u64)
    (hRecv : sockets.udp_calls.UdpSockets.recv udp us h = ok (res, us')) :
    UdpSocketTableInv udp us' ∧
    us'.entries = us.entries ∧ us'.count = us.count ∧
    us'.udp.too_big = us.udp.too_big ∧ us'.udp.chosen = us.udp.chosen := by
  unfold sockets.udp_calls.UdpSockets.recv at hRecv
  obtain ⟨r, hRowOf, hRecv⟩ := Library.bind_ok_inv hRecv
  cases r with
  | Err _ =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hRecv)
    exact ⟨inv, rfl, rfl, rfl, rfl⟩
  | Ok slot =>
    dsimp only at hRecv
    obtain ⟨_, es, eSlot, _, hRef, _, _, hGetSlot, hNamedSlot, _⟩ :=
      (inv.row_of_nonzero_tag_iff hNz slot).mp hRowOf
    obtain ⟨oRow, rowBack, _, hRowMut⟩ := udpRows.1 us.udp.rows slot
    rw [hRowMut, Std.bind_ok] at hRecv
    cases oRow with
    | none =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hRecv)
      rw [udpRows.2.2.2 us.udp.rows slot rowBack hRowMut]
      exact ⟨inv, rfl, rfl, rfl, rfl⟩
    | some row =>
      obtain ⟨o1, _, hRecv⟩ := Library.bind_ok_inv hRecv
      cases o1 with
      | none =>
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hRecv)
        obtain ⟨hc, hr⟩ := udpRows.2.1 us.udp.rows slot row rowBack hRowMut row
        exact ⟨inv.of_named_row_only hRef hGetSlot hNamedSlot hc
          (fun j hj => by rw [hr j]; simp only [hj, ↓reduceIte]), rfl, rfl, rfl, rfl⟩
      | some m =>
        obtain ⟨q, _, hRecv⟩ := Library.bind_ok_inv hRecv
        obtain ⟨_, _, hRecv⟩ := Library.bind_ok_inv hRecv
        obtain ⟨_, _, hRecv⟩ := Library.bind_ok_inv hRecv
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hRecv)
        obtain ⟨hc, hr⟩ := udpRows.2.1 us.udp.rows slot row rowBack hRowMut { row with rx := q }
        exact ⟨inv.of_named_row_only hRef hGetSlot hNamedSlot hc
          (fun j hj => by rw [hr j]; simp only [hj, ↓reduceIte]), rfl, rfl, rfl, rfl⟩

/-- `UdpSockets.recv_slice` preserves `UdpSocketTableInv`, `entries`, `count`,
`too_big`, and `chosen`. -/
theorem udpSockets_recv_slice_preserves_tableInv
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    {us us' : UdpSocks} {h : sockets.UdpHandle} {out out' : Slice U8}
    {res : core.result.Result (Usize × sockets.udp.UdpTo) sockets.udp.UdpRecvError}
    (inv : UdpSocketTableInv udp us) (hNz : h.tag ≠ 0#u64)
    (hRecv : sockets.udp_calls.UdpSockets.recv_slice udp us h out = ok (res, us', out')) :
    UdpSocketTableInv udp us' ∧
    us'.entries = us.entries ∧ us'.count = us.count ∧
    us'.udp.too_big = us.udp.too_big ∧ us'.udp.chosen = us.udp.chosen := by
  unfold sockets.udp_calls.UdpSockets.recv_slice at hRecv
  obtain ⟨r, hRowOf, hRecv⟩ := Library.bind_ok_inv hRecv
  cases r with
  | Err _ =>
    obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Library.ok_inj hRecv)
    exact ⟨inv, rfl, rfl, rfl, rfl⟩
  | Ok slot =>
    dsimp only at hRecv
    obtain ⟨_, es, eSlot, _, hRef, _, _, hGetSlot, hNamedSlot, _⟩ :=
      (inv.row_of_nonzero_tag_iff hNz slot).mp hRowOf
    obtain ⟨oRow, rowBack, _, hRowMut⟩ := udpRows.1 us.udp.rows slot
    rw [hRowMut, Std.bind_ok] at hRecv
    cases oRow with
    | none =>
      obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Library.ok_inj hRecv)
      rw [udpRows.2.2.2 us.udp.rows slot rowBack hRowMut]
      exact ⟨inv, rfl, rfl, rfl, rfl⟩
    | some row =>
      obtain ⟨o1, _, hRecv⟩ := Library.bind_ok_inv hRecv
      cases o1 with
      | none =>
        obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Library.ok_inj hRecv)
        obtain ⟨hc, hr⟩ := udpRows.2.1 us.udp.rows slot row rowBack hRowMut row
        exact ⟨inv.of_named_row_only hRef hGetSlot hNamedSlot hc
          (fun j hj => by rw [hr j]; simp only [hj, ↓reduceIte]), rfl, rfl, rfl, rfl⟩
      | some m =>
        obtain ⟨_, _, hRecv⟩ := Library.bind_ok_inv hRecv
        obtain ⟨_, _, hRecv⟩ := Library.bind_ok_inv hRecv
        obtain ⟨q, _, hRecv⟩ := Library.bind_ok_inv hRecv
        split at hRecv
        · obtain ⟨_, _, hRecv⟩ := Library.bind_ok_inv hRecv
          obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Library.ok_inj hRecv)
          obtain ⟨hc, hr⟩ := udpRows.2.1 us.udp.rows slot row rowBack hRowMut { row with rx := q }
          exact ⟨inv.of_named_row_only hRef hGetSlot hNamedSlot hc
            (fun j hj => by rw [hr j]; simp only [hj, ↓reduceIte]), rfl, rfl, rfl, rfl⟩
        · obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Library.ok_inj hRecv)
          obtain ⟨hc, hr⟩ := udpRows.2.1 us.udp.rows slot row rowBack hRowMut { row with rx := q }
          exact ⟨inv.of_named_row_only hRef hGetSlot hNamedSlot hc
            (fun j hj => by rw [hr j]; simp only [hj, ↓reduceIte]), rfl, rfl, rfl, rfl⟩

/-- `UdpSockets.set_options` leaves `us.udp` untouched and preserves
`UdpSocketTableInv`. -/
theorem udpSockets_set_options_preserves_tableInv
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {us us' : UdpSocks} {h : sockets.UdpHandle} {opts : sockets.udp.UdpOptions}
    {res : core.result.Result Unit sockets.udp.UdpOptionsError}
    (inv : UdpSocketTableInv udp us) (hNz : h.tag ≠ 0#u64)
    (hSet : sockets.udp_calls.UdpSockets.set_options udp us h opts = ok (res, us')) :
    us'.udp = us.udp ∧ us'.count = us.count ∧ UdpSocketTableInv udp us' := by
  unfold sockets.udp_calls.UdpSockets.set_options at hSet
  obtain ⟨r, hRowOf, hSet⟩ := Library.bind_ok_inv hSet
  cases r with
  | Err _ =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hSet); exact ⟨rfl, rfl, inv⟩
  | Ok slot =>
    dsimp only at hSet
    obtain ⟨_, es, eSlot, _, hRef, _, _, hGetSlot, hNamedSlot, _⟩ :=
      (inv.row_of_nonzero_tag_iff hNz slot).mp hRowOf
    obtain ⟨⟨oHop, b⟩, _, hSet⟩ := Library.bind_ok_inv hSet
    simp only [uncurry_apply_pair] at hSet
    cases b with
    | true =>
      simp only [↓reduceIte] at hSet
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hSet); exact ⟨rfl, rfl, inv⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hSet
      obtain ⟨es0, eBack, hRef0, hMut0, hView0⟩ := entriesLaw us.entries
      obtain rfl := Library.ok_inj (hRef.symm.trans hRef0)
      rw [hMut0, Std.bind_ok] at hSet
      simp only [core.slice.Slice.get_mut, Std.bind_ok, uncurry_apply_pair, hGetSlot] at hSet
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hSet)
      let eUpd : sockets.UdpEntry := { eSlot with hop_limit := oHop, df_mode := opts.df_mode }
      have hRefNew := hView0 (es.set_opt slot (some eUpd)) (by simp [Slice.length, Slice.set_opt_val_eq])
      exact ⟨rfl, rfl, inv.of_named_slot_update (eNew := eUpd) hRef hGetSlot hNamedSlot ⟨rfl, rfl, rfl⟩
        hRefNew rfl (fun _ _ => rfl)⟩

/-- `UdpSockets.take_icmp_error` leaves `us.udp` untouched and preserves
`UdpSocketTableInv`. -/
theorem udpSockets_take_icmp_error_preserves_tableInv
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {us us' : UdpSocks} {h : sockets.UdpHandle}
    {res : core.result.Result (Option fictionet_interface_datagrams.IcmpMessage) sockets.InvalidHandle}
    (inv : UdpSocketTableInv udp us) (hNz : h.tag ≠ 0#u64)
    (hTake : sockets.udp_calls.UdpSockets.take_icmp_error udp us h = ok (res, us')) :
    us'.udp = us.udp ∧ us'.count = us.count ∧ UdpSocketTableInv udp us' := by
  unfold sockets.udp_calls.UdpSockets.take_icmp_error at hTake
  obtain ⟨r, hRowOf, hTake⟩ := Library.bind_ok_inv hTake
  cases r with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hTake
    obtain ⟨_, _, hTake⟩ := Library.bind_ok_inv hTake
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hTake); exact ⟨rfl, rfl, inv⟩
  | Ok slot =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hTake
    obtain ⟨_, es, eSlot, _, hRef, _, _, hGetSlot, hNamedSlot, _⟩ :=
      (inv.row_of_nonzero_tag_iff hNz slot).mp hRowOf
    obtain ⟨es0, eBack, hRef0, hMut0, hView0⟩ := entriesLaw us.entries
    obtain rfl := Library.ok_inj (hRef.symm.trans hRef0)
    rw [hMut0, Std.bind_ok] at hTake
    simp only [core.slice.Slice.get_mut, Std.bind_ok, uncurry_apply_pair, hGetSlot] at hTake
    cases hOpt : core.option.Option.take eSlot.icmp with
    | mk o1 o2 =>
      simp only [hOpt] at hTake
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hTake)
      let eUpd : sockets.UdpEntry := { eSlot with icmp := o2 }
      have hRefNew := hView0 (es.set_opt slot (some eUpd)) (by simp [Slice.length, Slice.set_opt_val_eq])
      exact ⟨rfl, rfl, inv.of_named_slot_update (eNew := eUpd) hRef hGetSlot hNamedSlot ⟨rfl, rfl, rfl⟩
        hRefNew rfl (fun _ _ => rfl)⟩


end FacadeTablePreservation

#print axioms udpSockets_bind_preserves_tableInv
#print axioms udpSockets_close_preserves_tableInv
#print axioms udpSockets_send_slice_preserves_tableInv
#print axioms udpSockets_send_room_preserves_tableInv
#print axioms udpSockets_send_written_preserves_tableInv
#print axioms udpSockets_recv_preserves_tableInv
#print axioms udpSockets_recv_slice_preserves_tableInv
#print axioms udpSockets_set_options_preserves_tableInv
#print axioms udpSockets_take_icmp_error_preserves_tableInv

end StackGlue.Poll
