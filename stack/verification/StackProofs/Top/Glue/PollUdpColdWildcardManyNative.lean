import StackProofs.Top.Glue.PollUdpColdWildcardState
import StackProofs.Top.Glue.PollPublicUdpLifecycleCloseSend

/-! # A successful public wildcard send: what the native call leaves

`coldWildcard_send_slice_readback` reads a successful `UdpSockets.send_slice`
from a row bound to every address, with no local address named and the family's
source check `.Unchecked`: the occurrence it queues, its `Queue.push`, and the
returned sockets. It assumes nothing about the rest of the table.

`coldWildcard_queue_push` is that push on any queue view: one entry more, at the
end, holding the occurrence, and every older entry with its octets. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

/-- The native entry `send_slice` queues for `occ`, its run of `len` octets at
`at'`: the family's zero address, not yet checked. -/
def ColdWildcardOccurrence.queuedMeta (occ : ColdWildcardOccurrence) (len at' : Usize) : Meta :=
  UdpBuild.queueMeta (coldWildcardZeroAddr occ.family) occ.remote occ.dstPort at' len
    (.Outbound occ.srcPort .Unchecked 0#u8 occ.hop occ.df)

section QueuePush

variable {M P : Type}
  {refM : core.convert.AsRef M (Slice Meta)} {mutM : core.convert.AsMut M (Slice Meta)}
  {refP : core.convert.AsRef P (Slice U8)} {mutP : core.convert.AsMut P (Slice U8)}

private theorem usize_add_ok_val_many {x y z : Usize} (h : x + y = ok z) : z.val = x.val + y.val := by
  change UScalar.add x y = ok z at h
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at h
  split_ifs at h
  · simp [Result.ofOption] at h; rw [← h]; simp
  · simp [Result.ofOption] at h

/-- An accepted push has room for its octets. -/
private theorem push_true_data_le_many
    {q q' : Queue M P} {es : List Meta} {met : Slice Meta} {pay data : Slice U8}
    {loc rem : addresses.Address} {port : U16} {entry : Entry}
    (v : View refM refP q es met pay)
    (hPush : Queue.push refM mutM refP mutP q loc rem port entry data = ok (true, q')) :
    data.length ≤ pay.length := by
  unfold Queue.push at hPush
  obtain ⟨⟨o, self1⟩, hRes, hRest⟩ := Library.bind_ok_inv hPush
  cases o with
  | none =>
    cases (Prod.mk.inj (Library.ok_inj hRest)).1
  | some at' =>
    unfold Queue.reserve at hRes
    obtain ⟨o', hPlace, hResTail⟩ := Library.bind_ok_inv hRes
    cases o' with
    | none =>
      cases (Prod.mk.inj (Library.ok_inj hResTail)).1
    | some at'' =>
      have hRun := (UdpEffect.queue_place_effect refM mutM refP mutP q (Slice.len data) (some at'')).mp hPlace
      cases hRun with
      | @mk actualMeta actualPayload _ hv hb =>
        obtain ⟨hPay, hMeta⟩ := hv
        have payloadEq := Library.ok_inj (hPay.symm.trans v.hpay)
        have metaEq := Library.ok_inj (hMeta.symm.trans v.hmeta)
        subst actualPayload
        subst actualMeta
        cases hb with
        | empty_fits _ _ hFits =>
          have hL : (Slice.len data).val ≤ (Slice.len pay).val := hFits
          simpa [Slice.len_val] using hL
        | @nonempty m _ _ hNe hIdx hDec =>
          have hAt0 : met.val[q.start.val]? = some m := by
            obtain ⟨x, hx, hxv⟩ := Library.ok_of_spec (Slice.index_usize_spec met q.start v.start)
            have hEq := Library.ok_inj (hIdx.symm.trans hx)
            rw [List.getElem?_eq_getElem v.start]
            exact congrArg some (hEq.trans hxv).symm
          have hPos : 0 < es.length := by
            have := v.len
            have hNz : q.len.val ≠ 0 := fun hz => hNe (UScalar.eq_of_val_eq hz)
            omega
          have hSlot0 := v.slots 0 hPos
          rw [Nat.add_zero, Nat.mod_eq_of_lt v.start, hAt0, Option.some.injEq] at hSlot0
          have hBound : m.offset.val + m.len.val ≤ pay.length := by
            have hMem : run m ∈ es.map run := List.mem_map.mpr ⟨m, hSlot0 ▸ List.getElem_mem hPos, rfl⟩
            exact UdpRing.layout_bounds v.layout (run m) hMem
          cases hDec with
          | tail_ge_fits _ hAdd hFits =>
            have hEnd := usize_add_ok_val_many hAdd
            have hLe : _ ≤ (Slice.len pay).val := hFits
            rw [hEnd, Slice.len_val, Slice.len_val] at hLe
            omega
          | tail_ge_wrap _ _ _ hWrap =>
            have hW : (Slice.len data).val < m.offset.val := hWrap
            rw [Slice.len_val] at hW; omega
          | tail_lt_fits _ hAdd hFits =>
            have hEnd := usize_add_ok_val_many hAdd
            have hLt : _ < m.offset.val := hFits
            rw [hEnd, Slice.len_val] at hLt
            omega

/-- The queue `q'` holds `es`, its octets kept, and then the entry for `occ`. -/
structure ColdWildcardQueueAppend (refM : core.convert.AsRef M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (occ : ColdWildcardOccurrence) (len : Usize)
    (es : List Meta) (pay : Slice U8) (q' : Queue M P)
    (at' : Usize) (met' : Slice Meta) (pay' : Slice U8) : Prop where
  view : View refM refP q' (es ++ [occ.queuedMeta len at']) met' pay'
  payLength : pay'.length = pay.length
  keeps : ∀ e ∈ es, octetsOf pay'.val e = octetsOf pay.val e
  entry : ColdWildcardEntryMatch occ .Unchecked pay'.val (occ.queuedMeta len at')

/-- An accepted `Queue.push` of a wildcard appends it to any queue view. -/
theorem coldWildcard_queue_push (hM : Lawful refM mutM) (hP : Lawful refP mutP)
    {q q' : Queue M P} {es : List Meta} {met : Slice Meta} {pay data : Slice U8}
    {occ : ColdWildcardOccurrence} (view : View refM refP q es met pay)
    (hData : occ.payload = data.val)
    (hPush : Queue.push refM mutM refP mutP q (coldWildcardZeroAddr occ.family) occ.remote occ.dstPort
      (.Outbound occ.srcPort .Unchecked 0#u8 occ.hop occ.df) data = ok (true, q')) :
    ∃ at' met' pay', ColdWildcardQueueAppend refM refP occ (Slice.len data) es pay q' at' met' pay' := by
  have hRoom : pay.length + data.length ≤ Usize.max := by
    have := push_true_data_le_many view hPush
    have := view.fitsP
    omega
  obtain ⟨b, q₂, out⟩ := push_tx_view refM mutM refP mutP hM hP view (coldWildcardZeroAddr occ.family)
    occ.remote occ.dstPort (.Outbound occ.srcPort .Unchecked 0#u8 occ.hop occ.df) data hRoom
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (out.call.symm.trans hPush))
  obtain ⟨at', met', pay', queued⟩ := out.queued rfl
  exact ⟨at', met', pay', queued.view, queued.pay_len, queued.keeps,
    rfl, rfl, rfl, rfl, queued.reads.trans hData.symm, by
      rw [hData]; simp [ColdWildcardOccurrence.queuedMeta, UdpBuild.queueMeta]⟩

end QueuePush

section SendSlice

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- A successful `send_slice` that queued `occ`: its native reads, the accepted
push, and the returned sockets. Only the table's rows and entries change; of the
rows only `slot`, and of that row only its transmit queue. -/
structure ColdWildcardSendReadback (udp : sockets.UdpMemory UM UE U P Rows Addr) (us us' : UdpSocks)
    (handle : sockets.UdpHandle) (data : Slice U8) (to_ : sockets.udp.UdpTo) (slot : Usize)
    (row : Socket U P) (entry : sockets.UdpEntry) (occ : ColdWildcardOccurrence) (tx' : Queue U P) :
    Prop where
  rowOf : sockets.udp.UdpSockets.row_of udp us handle = ok (.Ok slot)
  entryAt : ∃ es, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us.entries = ok es ∧
    es[slot]? = some entry
  occSlot : occ.slot = slot
  srcPort : occ.srcPort = row.port
  dstPort : occ.dstPort = to_.remote.port
  remote : occ.remote = to_.remote.address
  hop : occ.hop = entry.hop_limit
  df : occ.df = entry.df_mode
  payload : occ.payload = data.val
  push : Queue.push
    (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
    (udpMemOf udp).coreconvertAsMutSelf_MetaSliceMetaInst
    (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
    (udpMemOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst
    row.tx (coldWildcardZeroAddr occ.family) occ.remote occ.dstPort
    (.Outbound occ.srcPort .Unchecked 0#u8 occ.hop occ.df) data = ok (true, tx')
  socketsFrame : us' = { us with udp := { us.udp with rows := us'.udp.rows }, entries := us'.entries }
  rowCount : (udpRowsOf udp).count us'.udp.rows = (udpRowsOf udp).count us.udp.rows
  rowAt : (udpRowsOf udp).row us'.udp.rows slot = ok (some { row with tx := tx' })
  rowOther : ∀ j, j ≠ slot → (udpRowsOf udp).row us'.udp.rows j = (udpRowsOf udp).row us.udp.rows j
  pendingClear : ∃ es' e', udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us'.entries = ok es' ∧
    es'[slot]? = some e' ∧ e'.pending.len = core.num.Usize.MAX

/-- The source `ends_of` selects for a wildcard: the zero address of the remote's
family, whose remote is nonzero, with the row's check for that family. -/
private theorem ends_of_wildcard_family {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {row : Socket U P} {to_ : sockets.udp.UdpTo} {sz : Usize} {lim : Usize × Usize}
    {loc rem : addresses.Address} {sc : SourceCheck}
    (hEnds : sockets.udp_calls.ends_of
      (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
      (udpMemOf udp).coreconvertAsMutSelf_MetaSliceMetaInst
      (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
      (udpMemOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst
      row to_ sz lim = ok (.Ok (loc, rem, sc)))
    (hAddrNone : row.address = none) (hLocNone : to_.local = none)
    (hUnchecked : (∀ o, to_.remote.address = .V4 o → row.checked4 = .Unchecked) ∧
      (∀ o, to_.remote.address = .V6 o → row.checked6 = .Unchecked)) :
    row.port ≠ 0#u16 ∧ to_.remote.port ≠ 0#u16 ∧ rem = to_.remote.address ∧ sc = .Unchecked ∧
      ∃ family, coldWildcardFamilyMatches family rem ∧ loc = coldWildcardZeroAddr family := by
  obtain ⟨lim4, lim6⟩ := lim
  unfold sockets.udp_calls.ends_of at hEnds
  split at hEnds
  · cases Library.ok_inj hEnds
  rename_i hPorts
  have hSrc : row.port ≠ 0#u16 := fun h => hPorts (by simp [h])
  have hDst : to_.remote.port ≠ 0#u16 := fun h => hPorts (by simp [h])
  cases hRem : to_.remote.address with
  | V4 r =>
    simp only [hRem, hLocNone, hAddrNone, lift, Std.bind_ok] at hEnds
    split at hEnds
    · cases Library.ok_inj hEnds
    rename_i hNz
    change (if sz > lim4 then _ else _) = _ at hEnds
    split at hEnds
    · cases Library.ok_inj hEnds
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Library.ok_inj hEnds))
    exact ⟨hSrc, hDst, rfl, hUnchecked.1 r hRem, .v4, ⟨r, rfl, hNz⟩, rfl⟩
  | V6 r =>
    simp only [hRem, hLocNone, hAddrNone, lift, Std.bind_ok] at hEnds
    split at hEnds
    · cases Library.ok_inj hEnds
    rename_i hNz
    change (if sz > lim6 then _ else _) = _ at hEnds
    split at hEnds
    · cases Library.ok_inj hEnds
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Library.ok_inj hEnds))
    exact ⟨hSrc, hDst, rfl, hUnchecked.2 r hRem, .v6, ⟨r, rfl, hNz⟩, rfl⟩

/-- The occurrence a successful wildcard `send_slice` queues, and what the call
leaves. -/
theorem coldWildcard_send_slice_readback
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {us us' : UdpSocks} {handle : sockets.UdpHandle} {slot : Usize} {row : Socket U P}
    {data : Slice U8} {to_ : sockets.udp.UdpTo}
    (hRowOf : sockets.udp.UdpSockets.row_of udp us handle = ok (.Ok slot))
    (hRow : (udpRowsOf udp).row us.udp.rows slot = ok (some row))
    (hAddrNone : row.address = none)
    (hLocNone : to_.local = none)
    (hUnchecked : (∀ o, to_.remote.address = .V4 o → row.checked4 = .Unchecked) ∧
      (∀ o, to_.remote.address = .V6 o → row.checked6 = .Unchecked))
    (hSend : sockets.udp_calls.UdpSockets.send_slice udp us handle data to_ = ok (.Ok (), us')) :
    ∃ entry occ tx', ColdWildcardSendReadback udp us us' handle data to_ slot row entry occ tx' := by
  unfold sockets.udp_calls.UdpSockets.send_slice at hSend
  rw [hRowOf, Std.bind_ok] at hSend
  dsimp only at hSend
  obtain ⟨es, eBack, hRef, hMut, hBack⟩ := entriesLaw us.entries
  rw [hMut, Std.bind_ok] at hSend
  simp only [core.slice.Slice.get_mut, Std.bind_ok, uncurry_apply_pair] at hSend
  cases hGet : es[slot]? with
  | none => rw [hGet] at hSend; cases (Prod.mk.inj (Library.ok_inj hSend)).1
  | some entry =>
    rw [hGet] at hSend; dsimp only at hSend
    obtain ⟨oRow, rowBack, hRead, hRowMut⟩ := storage.rows.1 us.udp.rows slot
    obtain rfl := Library.ok_inj (hRead.symm.trans hRow)
    simp only [hRowMut, Std.bind_ok, uncurry_apply_pair] at hSend
    obtain ⟨r1, hEnds, hSend⟩ := Library.bind_ok_inv hSend
    cases r1 with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hSend
      obtain ⟨_, hFr, hSend⟩ := Library.bind_ok_inv hSend
      unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hFr
      obtain ⟨_, _, hFr⟩ := Library.bind_ok_inv hFr
      obtain rfl := Library.ok_inj hFr
      cases (Prod.mk.inj (Library.ok_inj hSend)).1
    | Ok ends =>
      obtain ⟨loc, rem, sc⟩ := ends
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hSend
      obtain ⟨⟨b, tx'⟩, hPush, hSend⟩ := Library.bind_ok_inv hSend
      simp only [uncurry_apply_pair] at hSend
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hSend
        cases (Prod.mk.inj (Library.ok_inj hSend)).1
      | true =>
        simp only [↓reduceIte] at hSend
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hSend)
        obtain ⟨hSrc, hDst, hRemote, rfl, family, hFamily, rfl⟩ :=
          ends_of_wildcard_family (udp := udp) hEnds hAddrNone hLocNone hUnchecked
        have hWrite := storage.rows.2.1 us.udp.rows slot row rowBack hRowMut { row with tx := tx' }
        refine ⟨entry,
          { slot := slot, family := family, srcPort := row.port, dstPort := to_.remote.port,
            remote := rem, hop := entry.hop_limit, df := entry.df_mode, payload := data.val,
            remoteOk := hFamily, srcPortNz := hSrc, dstPortNz := hDst }, tx',
          { rowOf := hRowOf, entryAt := ⟨es, hRef, hGet⟩
            occSlot := rfl, srcPort := rfl, dstPort := rfl, remote := hRemote, hop := rfl, df := rfl
            payload := rfl, push := hPush, socketsFrame := rfl, rowCount := hWrite.1
            rowAt := by simpa using hWrite.2 slot
            rowOther := fun j hj => by simpa [hj] using hWrite.2 j
            pendingClear := ⟨_, { entry with pending := { entry.pending with len := core.num.Usize.MAX } }, hBack _ (by simp [Slice.length, Slice.set_opt_val_eq, list_set_opt_some]),
              ?_, rfl⟩ }⟩
        have hLt : slot.val < es.val.length := by
          rw [slice_getElem?_eq_val] at hGet
          exact (List.getElem?_eq_some_iff.mp hGet).1
        rw [slice_getElem?_eq_val, Slice.set_opt_val_eq, list_set_opt_some, List.getElem?_set_self hLt]

end SendSlice

#print axioms coldWildcard_queue_push
#print axioms coldWildcard_send_slice_readback

end StackGlue.Poll
