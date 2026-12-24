import StackProofs.Top.Glue.UdpSendSliceCall
import StackProofs.Top.Glue.PollUdpColdWildcardState
import StackProofs.Top.Glue.PollPublicUdpLifecycleCloseSend

/-! # A successful public wildcard send: what the native call leaves

`coldWildcard_send_slice_readback` reads a successful `UdpSockets.send_slice`
from a row bound to every address, with the unspecified address named and the family's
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

/-- The queue `q'` holds the datagrams of `es` (`waited`), and then the entry for `occ`. -/
structure ColdWildcardQueueAppend (refM : core.convert.AsRef M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (occ : ColdWildcardOccurrence) (len : Usize)
    (es : List Meta) (pay : Slice U8) (q' : Queue M P)
    (at' : Usize) (waited : List Meta) (met' : Slice Meta) (pay' : Slice U8) : Prop where
  view : View refM refP q' (waited ++ [occ.queuedMeta len at']) met' pay'
  payLength : pay'.length = pay.length
  keeps : waited.map (waitingOf pay'.val) = es.map (waitingOf pay.val)
  entry : ColdWildcardEntryMatch occ .Unchecked pay'.val (occ.queuedMeta len at')

/-- An accepted `Queue.push` of a wildcard appends it to any queue view. -/
theorem coldWildcard_queue_push (hM : Lawful refM mutM) (hP : Lawful refP mutP)
    {q q' : Queue M P} {es : List Meta} {met : Slice Meta} {pay data : Slice U8}
    {occ : ColdWildcardOccurrence} (view : View refM refP q es met pay)
    (hData : occ.payload = data.val)
    (hPush : Queue.push refM mutM refP mutP q (coldWildcardZeroAddr occ.family) occ.remote occ.dstPort
      (.Outbound occ.srcPort .Unchecked 0#u8 occ.hop occ.df) data = ok (true, q')) :
    ∃ at' waited met' pay', ColdWildcardQueueAppend refM refP occ (Slice.len data) es pay q' at' waited met' pay' := by
  obtain ⟨b, q₂, outRan, out⟩ := UdpLayerTop.push_joins refM mutM refP mutP hM hP view (coldWildcardZeroAddr occ.family)
    occ.remote occ.dstPort (.Outbound occ.srcPort .Unchecked 0#u8 occ.hop occ.df) data
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (outRan.symm.trans hPush))
  obtain ⟨at', waited, met', pay', queued⟩ := out.joined rfl
  exact ⟨at', waited, met', pay', queued.view, queued.pay_len, queued.older,
    rfl, rfl, rfl, rfl, queued.newest.trans hData.symm, by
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
    simp only [hRem, hLocNone, hAddrNone, lift, Std.bind_ok, uncurry_apply_pair] at hEnds
    split at hEnds
    · cases Library.ok_inj hEnds
    rename_i hNz
    have hNz : core.num.U128.from_be_bytes r ≠ 0#u128 := (by simpa using hNz : _ ∧ _).1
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
    (hLocNone : UdpNamesEvery row to_)
    (hUnchecked : (∀ o, to_.remote.address = .V4 o → row.checked4 = .Unchecked) ∧
      (∀ o, to_.remote.address = .V6 o → row.checked6 = .Unchecked))
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (hSend : sockets.udp_calls.UdpSockets.send_slice udp us st handle data to_ = ok (.Ok (), us')) :
    ∃ entry occ tx', ColdWildcardSendReadback udp us us' handle data to_ slot row entry occ tx' := by
  cases udpSockets_send_slice_call storage.rows entriesLaw hSend with
  | @queued _ _ entry row tx' loc sc selected found _ hPush rows entries frame =>
    obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (selected.selected.symm.trans hRowOf))
    obtain rfl := Option.some.inj (Library.ok_inj (rows.read.symm.trans hRow))
    obtain ⟨hSrc, hDst, _, rfl, family, hFamily, rfl⟩ :=
      ends_of_wildcard_family (udp := udp)
        ((udpEndsFrom_every hAddrNone hLocNone).symm.trans (udpSendEnds_taken found)) hAddrNone rfl hUnchecked
    obtain ⟨new, readNew, now⟩ := entries.now
    exact ⟨entry,
      { slot := _, family := family, srcPort := row.port, dstPort := to_.remote.port,
        remote := to_.remote.address, hop := entry.hop_limit, df := entry.df_mode, payload := data.val,
        remoteOk := hFamily, srcPortNz := hSrc, dstPortNz := hDst }, tx',
      { rowOf := hRowOf, entryAt := selected.read
        occSlot := rfl, srcPort := rfl, dstPort := rfl, remote := rfl, hop := rfl, df := rfl
        payload := rfl, push := hPush, socketsFrame := frame, rowCount := rows.count
        rowAt := rows.wrote, rowOther := rows.other, pendingClear := ⟨new, _, readNew, now, rfl⟩ }⟩

end SendSlice

#print axioms coldWildcard_queue_push
#print axioms coldWildcard_send_slice_readback

end StackGlue.Poll
