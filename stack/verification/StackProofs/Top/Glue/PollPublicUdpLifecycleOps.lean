import StackProofs.Top.Glue.UdpSendSliceCall
import StackProofs.Top.Glue.PollPublicUdpSplitSendRoom
import StackProofs.Top.Glue.PollPublicUdpSplitSendWritten
import StackProofs.Top.Glue.PollPublicUdpLifecycleHandlesCore
import StackProofs.Top.Glue.PollPublicUdpCheckedBindNative
import UdpLayer.Lemmas.Sim.BindFrame
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_recv
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_recv_slice
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_set_options
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_take_error
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_send_room
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_send_slice

/-! # Per-operation `UdpSocketTableInv` preservation across `UdpSockets` facade methods

Proves `UdpSocketTableInv`, `count`, `too_big`, and `chosen` preservation for
`UdpSockets.bind`, `send_slice`, `send_room`, `send_written`, `recv`,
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
  cases udpSockets_checked_bind_of_run hBind with
  | invalidHandle | missingRow | occupiedRow => exact ⟨inv, rfl, rfl, rfl, rfl⟩
  | checked slot _ _ final lookup _ _ checked =>
      obtain ⟨_, _, _, _, hRef, _, _, hGetSlot, hNamedSlot, _⟩ :=
        (inv.row_of_nonzero_tag_iff hNz slot).mp lookup
      have laws : UdpLayerSim.RowsOk (udpRowsOf udp) :=
        ⟨UdpLayerRfc.RowsLaw.of_chain _ ⟨udpRows.1, udpRows.2.1⟩, udpRows.2.2.1, udpRows.2.2.2⟩
      have frame := UdpLayerSim.bind_at_frame laws checked
      have preserved := inv.of_named_row_only hRef hGetSlot hNamedSlot frame.count frame.others
      have finalInv : UdpSocketTableInv udp { us with udp := final } := ⟨preserved.count⟩
      have tooBig := congrArg Udp.too_big frame.fields
      have chosen := congrArg Udp.chosen frame.fields
      exact ⟨finalInv, rfl, rfl, tooBig, chosen⟩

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
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (hSend : sockets.udp_calls.UdpSockets.send_slice udp us st h data to_ = ok (res, us')) :
    UdpSocketTableInv udp us' ∧
    us'.count = us.count ∧ us'.udp.too_big = us.udp.too_big ∧ us'.udp.chosen = us.udp.chosen := by
  cases udpSockets_send_slice_call udpRows entriesLaw hSend with
  | invalidHandle => exact ⟨inv, rfl, rfl, rfl⟩
  | refused selected _ entries frame =>
    exact inv.of_split_write hNz selected entries ⟨rfl, rfl, rfl⟩ (by rw [frame]) (fun _ _ => by rw [frame])
      (by rw [frame])
  | full selected _ _ _ _ mutRow entries frame =>
    have same_ := udpSplitRowsSame_of_back udpRows mutRow
    exact inv.of_split_write hNz selected entries ⟨rfl, rfl, rfl⟩ (by rw [frame]; exact same_.count)
      (fun j _ => by rw [frame]; exact same_.rows j) (by rw [frame])
  | queued selected _ _ _ rows entries frame =>
    exact inv.of_split_write hNz selected entries ⟨rfl, rfl, rfl⟩ rows.count rows.other frame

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
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (hRoom : sockets.udp_calls.UdpSockets.send_room udp us st h len to_ = ok (res, back))
    (written : core.result.Result (Slice U8) sockets.udp.UdpSendError) :
    UdpSocketTableInv udp (back written) ∧
    (back written).count = us.count ∧
    (back written).udp.too_big = us.udp.too_big ∧
    (back written).udp.chosen = us.udp.chosen := by
  rcases udpSockets_send_room_writes udpRows entriesLaw hRoom written with
    same_ | ⟨_, _, _, _, _, _, _, selected, _, rows, entries, frame⟩
  · refine ⟨inv.of_frame (by rw [same_.frame]) (by rw [same_.frame]) same_.rows.count ?_ ?_,
      by rw [same_.frame], by rw [same_.frame], by rw [same_.frame]⟩
    · intro es read
      refine ⟨es, by rw [same_.frame]; exact read, rfl, fun i e e' was now => ?_⟩
      obtain rfl := Option.some.inj (was.symm.trans now)
      exact ⟨rfl, rfl, rfl⟩
    · intro i es e sock read at_ free row
      obtain ⟨n, _, es', read', len, _, each⟩ := inv.count
      obtain rfl := Library.ok_inj (read'.symm.trans read)
      have inside : i.val < n.val := by
        rw [← len, Slice.length]
        rw [slice_getElem?_eq_val] at at_
        exact (List.getElem?_eq_some_iff.mp at_).1
      exact ((each i e inside at_).2.2 free).2 sock ((same_.rows.rows i).symm.trans row)
  · exact inv.of_split_write hNz selected entries ⟨rfl, rfl, rfl⟩ rows.count rows.other frame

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
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (hWr : sockets.udp_calls.UdpSockets.send_written udp us st h = ok (res, us')) :
    UdpSocketTableInv udp us' ∧
    us'.count = us.count ∧ us'.udp.too_big = us.udp.too_big ∧ us'.udp.chosen = us.udp.chosen := by
  cases udpSockets_send_written_frame udpRows entriesLaw hWr with
  | stale => exact ⟨inv, rfl, rfl, rfl⟩
  | wrote selected entries count other frame =>
    exact inv.of_split_write hNz selected entries ⟨rfl, rfl, rfl⟩ count other frame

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
        split at hRecv
        · obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Library.ok_inj hRecv)
          obtain ⟨hc, hr⟩ := udpRows.2.1 us.udp.rows slot row rowBack hRowMut row
          exact ⟨inv.of_named_row_only hRef hGetSlot hNamedSlot hc
            (fun j hj => by rw [hr j]; simp only [hj, ↓reduceIte]), rfl, rfl, rfl, rfl⟩
        · obtain ⟨_, _, hRecv⟩ := Library.bind_ok_inv hRecv
          obtain ⟨q, _, hRecv⟩ := Library.bind_ok_inv hRecv
          obtain ⟨_, _, hRecv⟩ := Library.bind_ok_inv hRecv
          obtain ⟨_, rfl, _⟩ := Prod.mk.inj (Library.ok_inj hRecv)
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
theorem udpSockets_take_error_preserves_tableInv
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {us us' : UdpSocks} {h : sockets.UdpHandle}
    {res : core.result.Result (Option sockets.udp.UdpError) sockets.InvalidHandle}
    (inv : UdpSocketTableInv udp us) (hNz : h.tag ≠ 0#u64)
    (hTake : sockets.udp_calls.UdpSockets.take_error udp us h = ok (res, us')) :
    us'.udp = us.udp ∧ us'.count = us.count ∧ UdpSocketTableInv udp us' := by
  unfold sockets.udp_calls.UdpSockets.take_error at hTake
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
    cases hOpt : core.option.Option.take eSlot.error with
    | mk o1 o2 =>
      simp only [hOpt] at hTake
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hTake)
      let eUpd : sockets.UdpEntry := { eSlot with error := o2 }
      have hRefNew := hView0 (es.set_opt slot (some eUpd)) (by simp [Slice.length, Slice.set_opt_val_eq])
      exact ⟨rfl, rfl, inv.of_named_slot_update (eNew := eUpd) hRef hGetSlot hNamedSlot ⟨rfl, rfl, rfl⟩
        hRefNew rfl (fun _ _ => rfl)⟩


end FacadeTablePreservation

#print axioms udpSockets_bind_preserves_tableInv
#print axioms udpSockets_send_slice_preserves_tableInv
#print axioms udpSockets_send_room_preserves_tableInv
#print axioms udpSockets_send_written_preserves_tableInv
#print axioms udpSockets_recv_preserves_tableInv
#print axioms udpSockets_recv_slice_preserves_tableInv
#print axioms udpSockets_set_options_preserves_tableInv
#print axioms udpSockets_take_error_preserves_tableInv

end StackGlue.Poll
