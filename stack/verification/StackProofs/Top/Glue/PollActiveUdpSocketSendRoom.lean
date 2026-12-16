import StackProofs.Top.Glue.PollActiveUdpSocketRetainedOps

/-! # Active UDP `send_room`, `send_written`, and pending-room cancellation paths

Covers native `UdpSockets.send_room`, `UdpSockets.send_written`, and all five
native pending-room cancellation paths over retained UDP history, indexed by
exact native return values (`UdpPendingRoomReceipt`, free-tail disjointness,
and `Queue.reserve` commit). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section ActiveUdpSendRoom

variable {UM UE U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- Receipt witnessing an active staged UDP `send_room` free-tail write: records
the exact pending metadata stored in `entries[slot]`, the placement in the free
tail `[place, place + len)`, disjointness from all live TX entries `es`, and
the written payload bytes in `pay'`. -/
structure UdpPendingRoomReceipt (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (usBefore usStaged : UdpSocks) (h : sockets.UdpHandle) (len : Usize)
    (to_ : sockets.udp.UdpTo) (written : Slice U8) : Type where
  slot : Usize
  row : Socket U P
  tx' : Queue U P
  loc : fictionet_core.addresses.Address
  rem : fictionet_core.addresses.Address
  sc : SourceCheck
  place : Usize
  es : List Meta
  met : Slice Meta
  pay : Slice U8
  pay' : Slice U8
  rowOf : sockets.udp.UdpSockets.row_of udp usBefore h = ok (.Ok slot)
  rowOfAfter : sockets.udp.UdpSockets.row_of udp usStaged h = ok (.Ok slot)
  rowBefore : (udpRowsOf udp).row usBefore.udp.rows slot = ok (some row)
  rowAfter : (udpRowsOf udp).row usStaged.udp.rows slot = ok (some { row with tx := tx' })
  otherRows : ∀ j, j ≠ slot → (udpRowsOf udp).row usStaged.udp.rows j =
    (udpRowsOf udp).row usBefore.udp.rows j
  countEq : (udpRowsOf udp).count usStaged.udp.rows = (udpRowsOf udp).count usBefore.udp.rows
  txShape : tx'.meta = row.tx.meta ∧ tx'.start = row.tx.start ∧
    tx'.len = row.tx.len ∧ tx'.tail = row.tx.tail
  prov : UdpSendProvenanceClass row to_ loc sc
  placed : Placement row.tx len met pay place
  viewBefore : View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
    (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.tx es met pay
  viewAfter : View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
    (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst tx' es met pay'
  keepsLive : ∀ m ∈ es, octetsOf pay'.val m = octetsOf pay.val m
  writtenLen : written.length = len.val
  writtenAt : ((pay'.val.drop place.val).take len.val) = written.val
  pendingStored : ∃ esE e',
    udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref usStaged.entries = ok esE ∧
    esE[slot]? = some e' ∧
    e'.pending = sockets.udp.Pending.mk loc rem to_.remote.port sc place len

/-- Native `UdpSockets.send_room` indexed by its exact return value `res` and
any writeback `w`:
- On every error (`InvalidHandle`, `Unaddressable`, `TooLarge`, `WouldBlock`),
  clears `e.pending.len = Usize.MAX` (post-`row_of`) and proves `UdpRowsExtEq`,
  preserving `UdpSocketTableInv`, `RetainedTableAccepted`, `UdpConfiguredStable`,
  and `RetainedUdpStable`.
- On `Ok s3` with any writeback `written : Slice U8` (`written.length = len.val`),
  produces `UdpPendingRoomReceipt`, keeps `Queue.View` entries `es` and every
  live entry's octets untouched, preserves `UdpSocketTableInv`,
  `RetainedTableAccepted`, `TableAcceptedTags`, and all rows `j ≠ slot`. -/
theorem udpSockets_send_room_retained_outcome
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpLaws : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {us : UdpSocks} {h : sockets.UdpHandle} {len : Usize} {to_ : sockets.udp.UdpTo}
    {res : core.result.Result (Slice U8) sockets.udp.UdpSendError}
    {back : core.result.Result (Slice U8) sockets.udp.UdpSendError → UdpSocks}
    (inv : UdpSocketTableInv udp us) (hNz : h.tag ≠ 0#u64)
    (hRoom : sockets.udp_calls.UdpSockets.send_room udp us h len to_ = ok (res, back))
    (w : core.result.Result (Slice U8) sockets.udp.UdpSendError) :
    UdpSocketTableInv udp (back w) ∧
    (back w).count = us.count ∧ (back w).udp.too_big = us.udp.too_big ∧
    (back w).udp.chosen = us.udp.chosen ∧
    match res with
    | .Err _ =>
      UdpRowsExtEq (udpMemOf udp) us.udp (back w).udp ∧
      (∀ (slot : Usize), sockets.udp.UdpSockets.row_of udp us h = ok (core.result.Result.Ok slot) →
        ∃ (es' : Slice sockets.UdpEntry) (e' : sockets.UdpEntry),
          udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref (back w).entries = ok es' ∧
          es'[slot]? = some e' ∧ e'.pending.len = core.num.Usize.MAX)
    | .Ok s3 =>
      ∀ (slot : Usize) (row : Socket U P) es met pay,
        sockets.udp.UdpSockets.row_of udp us h = ok (core.result.Result.Ok slot) →
        (udpRowsOf udp).row us.udp.rows slot = ok (some row) →
        View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
          (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.tx es met pay →
        pay.length + len.val ≤ Usize.max →
        ∀ (written : Slice U8),
          (w = core.result.Result.Ok written ∧ written.length = len.val) ∨
          ((∃ e, w = core.result.Result.Err e) ∧ written = s3) →
          Nonempty (UdpPendingRoomReceipt udp us (back w) h len to_ written) ∧
          (∀ cNow q n tagged,
            RetainedTableAccepted (udpMemOf udp) cNow q n us.udp tagged →
            RetainedTableAccepted (udpMemOf udp) cNow q n (back w).udp tagged) := by
  obtain ⟨inv', hCnt, hTB, hCh⟩ :=
    udpSockets_send_room_preserves_tableInv udpLaws.rows entriesLaw inv hNz hRoom w
  refine ⟨inv', hCnt, hTB, hCh, ?_⟩
  unfold sockets.udp_calls.UdpSockets.send_room at hRoom
  obtain ⟨r, hRowOf, hRoom⟩ := Library.bind_ok_inv hRoom
  cases r with
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hRoom)
    exact ⟨UdpRowsExtEq.refl (udpMemOf udp) us.udp,
      (fun slot hRo => by rw [hRowOf] at hRo; cases Library.ok_inj hRo)⟩
  | Ok slot =>
    dsimp only at hRoom
    obtain ⟨_, esE, eSlot, _, hRef, _, _, hGetSlot, _, hTagSlot⟩ :=
      (inv.row_of_nonzero_tag_iff hNz slot).mp hRowOf
    obtain ⟨es0, eBack0, hRef0, hMut0, hView0⟩ := entriesLaw us.entries
    obtain rfl := Library.ok_inj (hRef.symm.trans hRef0)
    rw [hMut0, Std.bind_ok] at hRoom
    simp only [core.slice.Slice.get_mut, Std.bind_ok, uncurry_apply_pair, hGetSlot] at hRoom
    let eUpd0 : sockets.UdpEntry := { eSlot with pending := { eSlot.pending with len := core.num.Usize.MAX } }
    let esMid := esE.set_opt slot (some eUpd0)
    have hSlotLt : slot.val < esE.val.length := by
      rw [slice_getElem?_eq_val] at hGetSlot; exact (List.getElem?_eq_some_iff.mp hGetSlot).1
    have hRefMid := hView0 esMid (by simp [esMid, Slice.length, Slice.set_opt_val_eq])
    have hGetMid : esMid[slot]? = some eUpd0 := slice_set_opt_some_getElem?_self esE slot eUpd0 hSlotLt
    have hPendErr : ∀ s0, sockets.udp.UdpSockets.row_of udp us h = ok (.Ok s0) →
        ∃ es' e', udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref (eBack0 esMid) = ok es' ∧
          es'[s0]? = some e' ∧ e'.pending.len = core.num.Usize.MAX := by
      intro s0 hRo; rw [hRowOf] at hRo
      have hS0 : s0 = slot := (core.result.Result.Ok.inj (Library.ok_inj hRo)).symm
      rw [hS0]
      exact ⟨esMid, eUpd0, hRefMid, hGetMid, rfl⟩
    obtain ⟨oRow, rowBack, hRead, hRowMut⟩ := udpLaws.rows.1 us.udp.rows slot
    rw [hRowMut, Std.bind_ok] at hRoom
    cases oRow with
    | none =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hRoom)
      dsimp only
      rw [udpLaws.rows.2.2.2 us.udp.rows slot rowBack hRowMut]
      exact ⟨UdpRowsExtEq.refl (udpMemOf udp) us.udp, hPendErr⟩
    | some row =>
      obtain ⟨r1, hEnds, hRoom⟩ := Library.bind_ok_inv hRoom
      cases r1 with
      | Err err =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hRoom)
        exact ⟨UdpRowsExtEq.of_row_write_same udpLaws.rows hRead hRowMut, hPendErr⟩
      | Ok ends =>
        rcases ends with ⟨loc, rem, sc⟩
        obtain ⟨o2, hPlace, hRoom⟩ := Library.bind_ok_inv hRoom
        cases o2 with
        | none =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hRoom)
          exact ⟨UdpRowsExtEq.of_row_write_same udpLaws.rows hRead hRowMut, hPendErr⟩
        | some place =>
          dsimp only at hRoom
          obtain ⟨es1, eBack1, hRef1, hMut1, hView1⟩ := entriesLaw (eBack0 esMid)
          obtain rfl := Library.ok_inj (hRefMid.symm.trans hRef1)
          rw [hMut1, Std.bind_ok] at hRoom
          simp only [Std.bind_ok, uncurry_apply_pair, hGetMid] at hRoom
          let eUpd1 : sockets.UdpEntry :=
            { eUpd0 with pending := sockets.udp.Pending.mk loc rem to_.remote.port sc place len }
          let esFinal := esMid.set_opt slot (some eUpd1)
          have hRefFinal : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref (eBack1 esFinal) =
              ok esFinal := hView1 esFinal (by simp [esFinal, Slice.length, Slice.set_opt_val_eq])
          have hSlotLtMid : slot.val < esMid.val.length := by
            simpa [esMid, Slice.set_opt_val_eq] using hSlotLt
          have hGetFinal : esFinal[slot]? = some eUpd1 :=
            slice_set_opt_some_getElem?_self esMid slot eUpd1 hSlotLtMid
          obtain ⟨endPos, hEndAdd, hRoom⟩ := Library.bind_ok_inv hRoom
          obtain ⟨⟨pay2, payBack⟩, hMutP, hRoom⟩ := Library.bind_ok_inv hRoom
          obtain ⟨⟨s3, imb⟩, hIdxMut, hRoom⟩ := Library.bind_ok_inv hRoom
          obtain ⟨hResEq, hBackEq⟩ := Prod.mk.inj (Library.ok_inj hRoom)
          subst hResEq
          intro s0 row0 esQ met pay hRo0 hR0 hV hOver written hW
          rw [hRowOf] at hRo0
          have hS0 : s0 = slot := (core.result.Result.Ok.inj (Library.ok_inj hRo0)).symm
          subst s0
          rw [hRead] at hR0; obtain rfl := Option.some.inj (Library.ok_inj hR0)
          have hHs : row.tx.len.val ≠ 0 → row.tx.start.val < met.length ∧
              ∀ m ∈ met.val[row.tx.start.val]?, m.offset.val ≤ pay.length := by
            intro h0
            refine ⟨hV.start, fun m' hm' => ?_⟩
            have hne : 0 < esQ.length := by have := hV.len; omega
            have h0' := hV.slots 0 hne
            rw [Nat.add_zero, Nat.mod_eq_of_lt hV.start, Option.mem_def] at *
            rw [hm', Option.some.injEq] at h0'
            have := UdpRing.layout_bounds hV.layout (run esQ[0]) (List.mem_map.2 ⟨_, List.getElem_mem _, rfl⟩)
            subst h0'; simp only [run] at this; omega
          obtain ⟨oP, hPlaceSpec, hPo⟩ := place_spec
            (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
            (udpMemOf udp).coreconvertAsMutSelf_MetaSliceMetaInst
            (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
            (udpMemOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst
            row.tx len met pay hV.hmeta hV.hpay hV.room hHs (layout_tail hV.layout) hOver
          rw [hPlace] at hPlaceSpec
          obtain rfl := Library.ok_inj hPlaceSpec
          have hPlaced : Placement row.tx len met pay place := hPo
          have hLawP := Lawful.of_chain udpLaws.payload
          obtain ⟨backP, hMutP0, hBP⟩ := lawful_of hLawP hV.hpay
          rw [hMutP0] at hMutP
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hMutP)
          have hEndVal : endPos.val = place.val + len.val := by
            obtain ⟨x, hx, hxv⟩ := ok_of_spec (Usize.add_spec (x := place) (y := len) (by
              have := hV.fitsP; have := hPlaced.fits; omega))
            rw [hx] at hEndAdd; obtain rfl := Library.ok_inj hEndAdd; exact hxv
          obtain ⟨sp, imb0, hSp, hSpf⟩ := range_mut_spec
            ({ start := place, «end» := endPos } : core.ops.range.Range Usize) pay
            (by show place.val ≤ endPos.val; omega)
            (by show endPos.val ≤ pay.length; have := hPlaced.fits; omega)
          rw [Slice.index_mut_SliceIndexRangeUsizeSliceInst, hSp] at hIdxMut
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hIdxMut)
          have hWrittenLen : written.length = len.val := by
            rcases hW with ⟨rfl, hWL⟩ | ⟨⟨_, rfl⟩, rfl⟩
            · exact hWL
            · have hL := hSpf.length; dsimp only at hL; omega
          set pay' : Slice U8 := imb0 written
          have hBackW : back w = { us with
              entries := eBack1 esFinal
              udp := { us.udp with rows := rowBack (some { row with
                tx := { row.tx with payload := backP pay' } }) } } := by
            rw [← hBackEq]
            rcases hW with ⟨rfl, _⟩ | ⟨⟨_, rfl⟩, rfl⟩ <;> rfl
          have hPay'Val : pay'.val = pay.val.setSlice! place.val written.val := by
            dsimp only [pay']; rw [hSpf.write, Slice.setSlice!_val]
          have hPay'Len : pay'.length = pay.length := by
            show pay'.val.length = pay.val.length; rw [hPay'Val, List.length_setSlice!]
          have hPayAfter : (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst.as_ref (backP pay') =
              ok pay' := hBP pay' hPay'Len
          have hViewAfter : View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
              (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
              { row.tx with payload := backP pay' } esQ met pay' :=
            ⟨hV.hmeta, hPayAfter, hV.entries, hV.len, hV.room, hV.start, hV.slots,
              by simpa [hPay'Len] using hV.layout, by rw [hPay'Len]; exact hV.fitsP, hV.fitsM⟩
          have hRingPlaced : UdpRing.Placed pay.length row.tx.tail.val len.val
              (((esQ.map run).head?.map Prod.fst).getD 0) (!(esQ.map run).isEmpty) place.val := by
            cases esQ with
            | nil => exact hPlaced.placed_empty (by have := hV.len; simpa using this)
            | cons e0 esR =>
              have h0 := hV.slots 0 (by simp)
              rw [Nat.add_zero, Nat.mod_eq_of_lt hV.start] at h0
              exact hPlaced.placed_after e0 (by have := hV.len; simp at this; omega) h0
          obtain ⟨hDis, _⟩ := UdpRing.place_layout hV.layout hRingPlaced
          have hKeeps : ∀ m ∈ esQ, octetsOf pay'.val m = octetsOf pay.val m := by
            intro m hm
            have hd := hDis (run m) (List.mem_map.2 ⟨m, hm, rfl⟩)
            unfold octetsOf; rw [hPay'Val]
            exact setSlice_keeps pay.val written.val place.val m.offset.val m.len.val
              (by show place.val + written.length ≤ pay.length; rw [hWrittenLen]; exact hPlaced.fits)
              (by show UdpRing.Disjoint (place.val, written.length) (run m); rw [hWrittenLen]; exact hd)
          have hWrittenAt : ((pay'.val.drop place.val).take len.val) = written.val := by
            rw [hPay'Val, ← hWrittenLen]
            exact setSlice_reads pay.val written.val place.val
              (by show place.val + written.length ≤ pay.length; rw [hWrittenLen]; exact hPlaced.fits)
          obtain ⟨hc, hr⟩ := udpLaws.rows.2.1 us.udp.rows slot row rowBack hRowMut
            { row with tx := { row.tx with payload := backP pay' } }
          have hRoAfter : sockets.udp.UdpSockets.row_of udp (back w) h = ok (.Ok slot) := by
            rw [hBackW]
            unfold sockets.udp.UdpSockets.row_of at hRowOf ⊢
            obtain ⟨at', hCast, hRoBody⟩ := Library.bind_ok_inv hRowOf
            rw [hCast, Std.bind_ok, hRefFinal, Std.bind_ok]
            have hAtEq : at' = slot := by
              rw [hRef, Std.bind_ok] at hRoBody
              simp only [core.slice.Slice.get, Std.bind_ok] at hRoBody
              cases hG : esE[at']? with
              | none => simp only [hG] at hRoBody; cases Library.ok_inj hRoBody
              | some eA =>
                simp only [hG] at hRoBody; split at hRoBody
                · exact core.result.Result.Ok.inj (Library.ok_inj hRoBody)
                · cases Library.ok_inj hRoBody
            subst hAtEq
            simp only [core.slice.Slice.get, Std.bind_ok, hGetFinal, eUpd1, eUpd0, hTagSlot, ↓reduceIte]
          have hProv := (ends_of_classify hEnds).2.2.2
          refine ⟨⟨⟨slot, row, { row.tx with payload := backP pay' }, loc, rem, sc, place,
            esQ, met, pay, pay', hRowOf, hRoAfter, hRead,
            by rw [hBackW]; dsimp only; rw [hr slot]; simp,
            fun j hj => by rw [hBackW]; dsimp only; rw [hr j]; simp only [hj, ↓reduceIte],
            by rw [hBackW]; exact hc,
            ⟨rfl, rfl, rfl, rfl⟩, hProv, hPlaced, hV, hViewAfter, hKeeps, hWrittenLen, hWrittenAt,
            ⟨esFinal, eUpd1, by rw [hBackW]; exact hRefFinal, hGetFinal, rfl⟩⟩⟩, ?_⟩
          intro cNow q n tagged hAcc j sj hj hRj
          rw [hBackW] at hRj; dsimp only at hRj; rw [hr j] at hRj
          by_cases hjs : j = slot
          · subst hjs; simp only [↓reduceIte] at hRj
            obtain rfl := Option.some.inj (Library.ok_inj hRj.symm)
            obtain ⟨es2, met2, pay2, hV2, hLen2, hEnt2⟩ := hAcc j row hj hRead
            obtain ⟨rfl, rfl, rfl⟩ := view_det hV hV2
            exact ⟨esQ, met, pay', hViewAfter, hLen2, hEnt2⟩
          · simp only [hjs, ↓reduceIte] at hRj; exact hAcc j sj hj hRj

/-- Native `UdpSockets.send_written` indexed by its exact return value `res`:
- Always clears `e'.pending = Pending.NONE` whenever `row_of = Ok slot`.
- On every error (`InvalidHandle`, `InvalidCount`, `WouldBlock`), proves
  `UdpRowsExtEq` (preserving `UdpSocketTableInv`, `RetainedTableAccepted`,
  `UdpConfiguredStable`, and `RetainedUdpStable`).
- On `Ok ()` from a `UdpPendingRoomReceipt`, commits the written free-tail
  bytes via `Queue.reserve`, extending `Queue.View` with `mNew` carrying exact
  `written.val` and leaving every previously queued entry and every other row
  `j ≠ slot` untouched. -/
theorem udpSockets_send_written_retained_outcome
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpLaws : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {us us' : UdpSocks} {h : sockets.UdpHandle}
    {res : core.result.Result Unit sockets.udp.UdpSendError}
    (inv : UdpSocketTableInv udp us) (hNz : h.tag ≠ 0#u64)
    (hWr : sockets.udp_calls.UdpSockets.send_written udp us h = ok (res, us')) :
    UdpSocketTableInv udp us' ∧
    us'.count = us.count ∧ us'.udp.too_big = us.udp.too_big ∧ us'.udp.chosen = us.udp.chosen ∧
    (∀ slot, sockets.udp.UdpSockets.row_of udp us h = ok (.Ok slot) →
      ∃ es' e', udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us'.entries = ok es' ∧
        es'[slot]? = some e' ∧ e'.pending = sockets.udp.Pending.NONE) ∧
    match res with
    | .Err _ => UdpRowsExtEq (udpMemOf udp) us.udp us'.udp
    | .Ok () =>
      ∀ usBefore len to_ written (rec : UdpPendingRoomReceipt udp usBefore us h len to_ written),
        rec.pay'.length + len.val ≤ Usize.max →
        ∃ (q' : Queue U P) (met' : Slice Meta) (mNew : Meta),
          (udpRowsOf udp).row us'.udp.rows rec.slot = ok (some { rec.row with tx := q' }) ∧
          (udpRowsOf udp).count us'.udp.rows = (udpRowsOf udp).count us.udp.rows ∧
          (∀ j, j ≠ rec.slot →
            (udpRowsOf udp).row us'.udp.rows j = (udpRowsOf udp).row us.udp.rows j) ∧
          mNew.local = rec.loc ∧ mNew.remote = rec.rem ∧ mNew.port = to_.remote.port ∧
          mNew.offset = rec.place ∧ mNew.len = len ∧
          View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
            (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst q' (rec.es ++ [mNew]) met' rec.pay' ∧
          (∀ m ∈ rec.es, octetsOf rec.pay'.val m = octetsOf rec.pay.val m) ∧
          octetsOf rec.pay'.val mNew = written.val := by
  obtain ⟨inv', hCnt, hTB, hCh⟩ :=
    udpSockets_send_written_preserves_tableInv udpLaws.rows entriesLaw inv hNz hWr
  refine ⟨inv', hCnt, hTB, hCh, ?_⟩
  unfold sockets.udp_calls.UdpSockets.send_written at hWr
  obtain ⟨r, hRowOf, hWr⟩ := Library.bind_ok_inv hWr
  cases r with
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hWr)
    exact ⟨(fun slot hRo => by rw [hRowOf] at hRo; cases Library.ok_inj hRo),
      UdpRowsExtEq.refl (udpMemOf udp) us.udp⟩
  | Ok slot =>
    dsimp only at hWr
    obtain ⟨_, esE, eSlot, _, hRef, _, _, hGetSlot, _, _⟩ :=
      (inv.row_of_nonzero_tag_iff hNz slot).mp hRowOf
    obtain ⟨es0, eBack, hRef0, hMut0, hView0⟩ := entriesLaw us.entries
    obtain rfl := Library.ok_inj (hRef.symm.trans hRef0)
    rw [hMut0, Std.bind_ok] at hWr
    simp only [core.slice.Slice.get_mut, Std.bind_ok, uncurry_apply_pair, hGetSlot] at hWr
    let eUpd : sockets.UdpEntry := { eSlot with pending := sockets.udp.Pending.NONE }
    have hSlotLt : slot.val < esE.val.length := by
      rw [slice_getElem?_eq_val] at hGetSlot; exact (List.getElem?_eq_some_iff.mp hGetSlot).1
    have hRefNew := hView0 (esE.set_opt slot (some eUpd)) (by simp [Slice.length, Slice.set_opt_val_eq])
    have hGetNew : (esE.set_opt slot (some eUpd))[slot]? = some eUpd :=
      slice_set_opt_some_getElem?_self esE slot eUpd hSlotLt
    have hPendNone : ∀ s0, sockets.udp.UdpSockets.row_of udp us h = ok (.Ok s0) →
        ∃ es' e', udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref (eBack (esE.set_opt slot (some eUpd))) =
          ok es' ∧ es'[s0]? = some e' ∧ e'.pending = sockets.udp.Pending.NONE := by
      intro s0 hRo; rw [hRowOf] at hRo
      have hS0 : s0 = slot := (core.result.Result.Ok.inj (Library.ok_inj hRo)).symm
      rw [hS0]
      exact ⟨esE.set_opt slot (some eUpd), eUpd, hRefNew, hGetNew, rfl⟩
    by_cases hMax : eSlot.pending.len = core.num.Usize.MAX
    · simp only [hMax, ↓reduceIte] at hWr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hWr)
      exact ⟨hPendNone, UdpRowsExtEq.refl (udpMemOf udp) us.udp⟩
    · simp only [hMax, ↓reduceIte] at hWr
      obtain ⟨entry, _, hWr⟩ := Library.bind_ok_inv hWr
      obtain ⟨oRow, rowBack, hRead, hRowMut⟩ := udpLaws.rows.1 us.udp.rows slot
      rw [hRowMut, Std.bind_ok] at hWr
      cases oRow with
      | none =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hWr)
        dsimp only
        rw [udpLaws.rows.2.2.2 us.udp.rows slot rowBack hRowMut]
        exact ⟨hPendNone, UdpRowsExtEq.refl (udpMemOf udp) us.udp⟩
      | some row =>
        obtain ⟨o2, hPlace, hWr⟩ := Library.bind_ok_inv hWr
        obtain ⟨b, hB, hWr⟩ := Library.bind_ok_inv hWr
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hWr
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hWr)
          exact ⟨hPendNone, UdpRowsExtEq.of_row_write_same udpLaws.rows hRead hRowMut⟩
        | true =>
          simp only [↓reduceIte] at hWr
          obtain ⟨⟨o3, q'⟩, hRes, hWr⟩ := Library.bind_ok_inv hWr
          cases o3 with
          | none =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hWr)
            have hQEq : q' = row.tx := by
              unfold Queue.reserve at hRes
              obtain ⟨op, _, hRes⟩ := Library.bind_ok_inv hRes
              cases op with
              | none => exact (Prod.mk.inj (Library.ok_inj hRes)).2.symm
              | some _ =>
                obtain ⟨_, _, hRes⟩ := Library.bind_ok_inv hRes
                obtain ⟨_, _, hRes⟩ := Library.bind_ok_inv hRes
                obtain ⟨_, _, hRes⟩ := Library.bind_ok_inv hRes
                obtain ⟨⟨_, _⟩, _, hRes⟩ := Library.bind_ok_inv hRes
                obtain ⟨_, _, hRes⟩ := Library.bind_ok_inv hRes
                obtain ⟨_, _, hRes⟩ := Library.bind_ok_inv hRes
                obtain ⟨_, _, hRes⟩ := Library.bind_ok_inv hRes
                cases (Prod.mk.inj (Library.ok_inj hRes)).1
            subst hQEq
            exact ⟨hPendNone, UdpRowsExtEq.of_row_write_same udpLaws.rows hRead hRowMut⟩
          | some atPos =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hWr)
            refine ⟨hPendNone, fun usBefore len to_ written rec hOver => ?_⟩
            have hSlotEq : rec.slot = slot := by
              have h1 := rec.rowOfAfter.symm.trans hRowOf
              exact core.result.Result.Ok.inj (Library.ok_inj h1)
            cases hSlotEq
            have hRowEq : row = { rec.row with tx := rec.tx' } := by
              exact Option.some.inj (Library.ok_inj (hRead.symm.trans rec.rowAfter))
            subst hRowEq
            obtain ⟨esE2, eSlot2, hRef2, hGet2, hPendEq⟩ := rec.pendingStored
            obtain rfl := Library.ok_inj (hRef.symm.trans hRef2)
            obtain rfl := Option.some.inj (hGetSlot.symm.trans hGet2)
            have hAtEq : atPos = rec.place := by
              have hPlEq : o2 = some rec.place := by
                cases o2 with
                | none => cases Library.ok_inj hB
                | some p =>
                  simp only at hB
                  split at hB
                  · rename_i hpEq; rw [hpEq, hPendEq]
                  · cases Library.ok_inj hB
              unfold Queue.reserve at hRes
              rw [hPlace, hPlEq, Std.bind_ok] at hRes
              obtain ⟨_, _, hRes⟩ := Library.bind_ok_inv hRes
              obtain ⟨_, _, hRes⟩ := Library.bind_ok_inv hRes
              obtain ⟨_, _, hRes⟩ := Library.bind_ok_inv hRes
              obtain ⟨⟨_, _⟩, _, hRes⟩ := Library.bind_ok_inv hRes
              obtain ⟨_, _, hRes⟩ := Library.bind_ok_inv hRes
              obtain ⟨_, _, hRes⟩ := Library.bind_ok_inv hRes
              obtain ⟨_, _, hRes⟩ := Library.bind_ok_inv hRes
              exact Option.some.inj (Prod.mk.inj (Library.ok_inj hRes)).1.symm
            subst hAtEq
            have hV := rec.viewAfter
            have hHs : rec.tx'.len.val ≠ 0 → rec.tx'.start.val < rec.met.length ∧
                ∀ m ∈ rec.met.val[rec.tx'.start.val]?, m.offset.val ≤ rec.pay'.length := by
              intro h0
              refine ⟨hV.start, fun m' hm' => ?_⟩
              have hne : 0 < rec.es.length := by have := hV.len; omega
              have h0' := hV.slots 0 hne
              rw [Nat.add_zero, Nat.mod_eq_of_lt hV.start, Option.mem_def] at *
              rw [hm', Option.some.injEq] at h0'
              have := UdpRing.layout_bounds hV.layout (run rec.es[0])
                (List.mem_map.2 ⟨_, List.getElem_mem _, rfl⟩)
              subst h0'; simp only [run] at this; omega
            obtain ⟨oP, hPlaceSpec, hPo⟩ := place_spec
              (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
              (udpMemOf udp).coreconvertAsMutSelf_MetaSliceMetaInst
              (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
              (udpMemOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst
              rec.tx' len rec.met rec.pay' hV.hmeta hV.hpay hV.room hHs (layout_tail hV.layout) hOver
            have hPlSome : oP = some rec.place := by
              rw [hPendEq] at hPlace
              have h1 := hPlaceSpec.symm.trans hPlace
              cases o2 with
              | none => cases Library.ok_inj hB
              | some p =>
                simp only at hB
                split at hB
                · rename_i hpEq; rw [hpEq, hPendEq] at h1; exact Library.ok_inj h1
                · cases Library.ok_inj hB
            subst hPlSome
            have hPlaced : Placement rec.tx' len rec.met rec.pay' rec.place := hPo
            have hLawM := Lawful.of_chain udpLaws.metas
            obtain ⟨backM, hMutM, hBM⟩ := lawful_of hLawM hV.hmeta
            have hn : rec.es.length < rec.met.length := by have := hV.len; have := hPlaced.room; omega
            obtain ⟨s1, hs1, hs1v⟩ := ok_of_spec (Usize.add_spec (x := rec.tx'.start) (y := rec.tx'.len)
              (by have := hV.fitsM; have := hV.start; have := hV.len; omega))
            obtain ⟨mSlot, hMSlot, hMSlotv⟩ := wrap_slot_spec s1 (Slice.len rec.met)
              (by rw [slice_len_val]; exact hV.entries)
            have hMSlotEq : mSlot.val = (rec.tx'.start.val + rec.es.length) % rec.met.length := by
              rw [hMSlotv, hs1v, slice_len_val, hV.len]
            have hMSlotLt : mSlot.val < rec.met.length := by
              rw [hMSlotEq]; exact Nat.mod_lt _ hV.entries
            let mNew : Meta := Meta.mk rec.loc rec.rem to_.remote.port rec.place len entry
            obtain ⟨met', hUpd, hMet'v⟩ := ok_of_spec (Slice.update_spec rec.met mSlot mNew hMSlotLt)
            have hMl : met'.length = rec.met.length := by
              show met'.val.length = rec.met.val.length; rw [hMet'v, Slice.set_val_eq, List.length_set]
            obtain ⟨len1, hLen1, hLen1v⟩ := ok_of_spec (Usize.add_spec (x := rec.tx'.len) (y := 1#usize)
              (by have := hV.fitsM; have := hV.len; show rec.tx'.len.val + 1 ≤ Usize.max; omega))
            obtain ⟨tail1, hTail1, hTail1v⟩ := ok_of_spec (Usize.add_spec (x := rec.place) (y := len)
              (by have := hV.fitsP; have := hPlaced.fits; omega))
            have hResEq : q' = { rec.tx' with «meta» := backM met', len := len1, tail := tail1 } := by
              unfold Queue.reserve at hRes
              rw [hPendEq] at hRes
              simp only [hPlaceSpec, Std.bind_ok, hV.hmeta, hs1, hMSlot, hMutM, hLen1, hTail1] at hRes
              change (do let s2 ← rec.met.update mSlot mNew
                         ok (some rec.place, { rec.tx' with «meta» := backM s2, len := len1, tail := tail1 })) =
                ok (some rec.place, q') at hRes
              rw [hUpd, Std.bind_ok] at hRes
              exact (Prod.mk.inj (Library.ok_inj hRes)).2.symm
            have hRingPlaced : UdpRing.Placed rec.pay'.length rec.tx'.tail.val len.val
                (((rec.es.map run).head?.map Prod.fst).getD 0) (!(rec.es.map run).isEmpty) rec.place.val := by
              cases hEs : rec.es with
              | nil => exact hPlaced.placed_empty (by have := hV.len; rw [hEs] at this; simpa using this)
              | cons e0 esR =>
                have h0 : rec.met.val[rec.tx'.start.val]? = some e0 := by
                  have h0' := hV.slots 0 (by simp [hEs])
                  rw [Nat.add_zero, Nat.mod_eq_of_lt hV.start] at h0'
                  simpa [hEs] using h0'
                exact hPlaced.placed_after e0 (by have := hV.len; rw [hEs] at this; simp at this; omega) h0
            obtain ⟨_, hLay⟩ := UdpRing.place_layout hV.layout hRingPlaced
            have hViewNew : View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
                (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
                q' (rec.es ++ [mNew]) met' rec.pay' := by
              rw [hResEq]
              refine ⟨hBM met' hMl, hV.hpay, by rw [hMl]; exact hV.entries,
                by rw [hLen1v, hV.len]; simp, by rw [hLen1v, hMl, hV.len]; simp; omega,
                by rw [hMl]; exact hV.start, ?_, ?_, hV.fitsP, by rw [hMl]; exact hV.fitsM⟩
              · intro k hk
                simp only [List.length_append, List.length_singleton] at hk
                rw [hMl, hMet'v, Slice.set_val_eq]
                by_cases hke : k = rec.es.length
                · subst hke
                  rw [← hMSlotEq, List.getElem?_set_self (by simpa [Slice.length] using hMSlotLt)]
                  simp
                · have hk' : k < rec.es.length := by omega
                  rw [List.getElem?_set_ne (by rw [hMSlotEq]; exact fun e => mod_ne hk' hn e.symm),
                    hV.slots k hk', List.getElem_append_left hk']
              · show UdpRing.Layout rec.pay'.length tail1.val ((rec.es ++ [mNew]).map run)
                rw [hTail1v, List.map_append]; simpa [run, mNew] using hLay
            obtain ⟨hc, hr⟩ := udpLaws.rows.2.1 us.udp.rows rec.slot { rec.row with tx := rec.tx' }
              rowBack hRowMut { rec.row with tx := q' }
            exact ⟨q', met', mNew, by rw [hr rec.slot]; simp, hc,
              fun j hj => by rw [hr j]; simp only [hj, ↓reduceIte],
              rfl, rfl, rfl, rfl, rfl, hViewNew, rec.keepsLive, rec.writtenAt⟩

/-- Explicit summary of all five native UDP `send_room` cancellation paths:
(1) dropped room without commit, (2) second `send_room` error/overwrite,
(3) `send_slice` clearing `pending.len = Usize.MAX`, (4) `close` resetting
`pending = Pending.NONE`, and (5) moved-queue `send_written` returning
`Err .InvalidCount` and resetting `pending = Pending.NONE`. In every non-mutating
cancellation path, no datagram is queued and `RetainedTableAccepted` is preserved. -/
theorem udpSockets_send_room_cancelled_all_paths
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpLaws : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {usBefore usStaged : UdpSocks} {h : sockets.UdpHandle} {len : Usize}
    {to_ : sockets.udp.UdpTo} {written : Slice U8}
    (invStaged : UdpSocketTableInv udp usStaged) (hNz : h.tag ≠ 0#u64)
    (rec : UdpPendingRoomReceipt udp usBefore usStaged h len to_ written) :
    -- (1) Dropped without commit: live TX queue entries are unchanged from `usBefore`.
    (View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
      (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst rec.tx' rec.es rec.met rec.pay' ∧
      ∀ m ∈ rec.es, octetsOf rec.pay'.val m = octetsOf rec.pay.val m) ∧
    -- (2) Subsequent `send_room` refusal clears `pending.len = Usize.MAX` with stutter.
    (∀ len2 to2 err back2 w2,
      sockets.udp_calls.UdpSockets.send_room udp usStaged h len2 to2 = ok (.Err err, back2) →
      UdpRowsExtEq (udpMemOf udp) usStaged.udp (back2 w2).udp ∧
      ∃ es' e', udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref (back2 w2).entries = ok es' ∧
        es'[rec.slot]? = some e' ∧ e'.pending.len = core.num.Usize.MAX) ∧
    -- (3) Subsequent `send_slice` (ok or err) clears `pending.len = Usize.MAX`.
    (∀ data2 to2 res2 us2,
      sockets.udp_calls.UdpSockets.send_slice udp usStaged h data2 to2 = ok (res2, us2) →
      ∃ es' e', udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us2.entries = ok es' ∧
        es'[rec.slot]? = some e' ∧ e'.pending.len = core.num.Usize.MAX) ∧
    -- (4) `close` resets `pending = Pending.NONE`.
    (∀ us2,
      sockets.udp_calls.UdpSockets.close udp usStaged h = ok (.Ok (), us2) →
      ∃ es' e', udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us2.entries = ok es' ∧
        es'[rec.slot]? = some e' ∧ e'.pending = sockets.udp.Pending.NONE) ∧
    -- (5) Moved-queue or invalid-count `send_written` resets `pending = Pending.NONE` with stutter.
    (∀ err us2,
      sockets.udp_calls.UdpSockets.send_written udp usStaged h = ok (.Err err, us2) →
      UdpRowsExtEq (udpMemOf udp) usStaged.udp us2.udp ∧
      ∃ es' e', udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us2.entries = ok es' ∧
        es'[rec.slot]? = some e' ∧ e'.pending = sockets.udp.Pending.NONE) := by
  refine ⟨⟨rec.viewAfter, rec.keepsLive⟩, ?_, ?_, ?_, ?_⟩
  · intro len2 to2 err back2 w2 hR2
    obtain ⟨_, _, _, _, hExt, hClr⟩ :=
      udpSockets_send_room_retained_outcome udpLaws entriesLaw invStaged hNz hR2 w2
    exact ⟨hExt, hClr rec.slot rec.rowOfAfter⟩
  · intro data2 to2 res2 us2 hS2
    obtain ⟨_, _, _, _, hClr, _⟩ :=
      udpSockets_send_slice_retained_outcome udpLaws entriesLaw invStaged hNz hS2
    exact hClr rec.slot rec.rowOfAfter
  · intro us2 hCl
    unfold sockets.udp_calls.UdpSockets.close at hCl
    rw [rec.rowOfAfter, Std.bind_ok] at hCl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hCl
    obtain ⟨⟨_, _⟩, _, hCl⟩ := Library.bind_ok_inv hCl
    obtain ⟨_, _, hCl⟩ := Library.bind_ok_inv hCl
    obtain ⟨es0, eBack, hRef0, hMut0, hView0⟩ := entriesLaw usStaged.entries
    obtain ⟨esE, eSlot, hRefE, hGetE, _⟩ := rec.pendingStored
    obtain rfl := Library.ok_inj (hRefE.symm.trans hRef0)
    rw [hMut0, Std.bind_ok] at hCl
    simp only [core.slice.Slice.get_mut, Std.bind_ok, uncurry_apply_pair, hGetE] at hCl
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hCl)
    let eUpd : sockets.UdpEntry := { eSlot with icmp := none, pending := sockets.udp.Pending.NONE }
    have hSlotLt : rec.slot.val < esE.val.length := by
      rw [slice_getElem?_eq_val] at hGetE; exact (List.getElem?_eq_some_iff.mp hGetE).1
    exact ⟨esE.set_opt rec.slot (some eUpd), eUpd,
      hView0 _ (by simp [Slice.length, Slice.set_opt_val_eq]),
      slice_set_opt_some_getElem?_self esE rec.slot eUpd hSlotLt, rfl⟩
  · intro err us2 hW2
    obtain ⟨_, _, _, _, hClr, hExt⟩ :=
      udpSockets_send_written_retained_outcome udpLaws entriesLaw invStaged hNz hW2
    exact ⟨hExt, hClr rec.slot rec.rowOfAfter⟩

end ActiveUdpSendRoom

#print axioms udpSockets_send_room_retained_outcome
#print axioms udpSockets_send_written_retained_outcome
#print axioms udpSockets_send_room_cancelled_all_paths

end StackGlue.Poll
