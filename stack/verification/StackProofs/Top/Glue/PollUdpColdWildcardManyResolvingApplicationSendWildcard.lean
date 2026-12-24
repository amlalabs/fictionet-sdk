import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingApplicationAppend

/-! # An accepted public wildcard send while IPv6 lookups are active

The new wildcard is last in its row, at the old length of the row's native FIFO.
The row may be empty, hold ordinary packets or wildcards, or have a lookup of its
own. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- A successful `send_slice` from a row bound to every address, with no local
address named and the family's source check `.Unchecked`. -/
theorem coldWildcardResolving_send_wildcard_of_run {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {history : ColdWildcardResolvingHistory}
    {set : Sockets} {us' : UdpSocks} {handle : sockets.UdpHandle} {slot : Usize} {row : Socket U P}
    {data : Slice U8} {to_ : sockets.udp.UdpTo}
    (initial : history.At udp c₀ facts₀ n set)
    (rowOf : sockets.udp.UdpSockets.row_of udp set.udp handle = ok (.Ok slot))
    (rowAt : (udpRowsOf udp).row set.udp.udp.rows slot = ok (some row))
    (everyAddress : row.address = none) (noSource : UdpNamesEvery row to_)
    (unchecked : (∀ o, to_.remote.address = .V4 o → row.checked4 = .Unchecked) ∧
      (∀ o, to_.remote.address = .V6 o → row.checked6 = .Unchecked))
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (ran : sockets.udp_calls.UdpSockets.send_slice udp set.udp st handle data to_ = ok (.Ok (), us')) :
    ∃ entry occ tx' es met at' waited met', ∃ pay pay' : Slice U8,
      ColdWildcardSendReadback udp set.udp us' handle data to_ slot row entry occ tx' ∧
      View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.tx es met pay ∧
      ColdWildcardQueueAppend (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst occ (Slice.len data) es pay tx' at' waited met' pay' ∧
      (∀ t ∈ history.base.tracked, t.KeptAhead (udpMemOf udp) set.udp.udp.rows us'.udp.rows) ∧
      (∀ t ∈ history.base.tracked, t.occ.slot = slot → t.pos < es.length) ∧
      (history.next ⟨[], [], [.enqueueUnchecked occ es.length]⟩
        (history.base.tracked ++ [⟨occ, es.length, .unchecked⟩]) history.base.refusal history.lookups []).At
        udp c₀ facts₀ n { set with udp := us' } := by
  obtain ⟨entry, occ, tx', sent⟩ := coldWildcard_send_slice_readback storage entriesLaw rowOf rowAt
    everyAddress noSource unchecked ran
  obtain rfl := sent.occSlot
  have fields : us'.udp = { set.udp.udp with rows := us'.udp.rows } :=
    congrArg sockets.udp.UdpSockets.udp sent.socketsFrame
  obtain ⟨es, met, pay, view⟩ := initial.send_reads storage rowAt
  obtain ⟨at', waited, met', pay', added⟩ := coldWildcard_queue_push (Lawful.of_chain storage.metas)
    (Lawful.of_chain storage.payload) view sent.payload sent.push
  obtain ⟨ahead, before, next⟩ := initial.wildcard_appended storage (t := ⟨occ, es.length, .unchecked⟩)
    (by rw [sent.socketsFrame]) ⟨fields, sent.rowCount, rowAt, sent.rowAt, sent.rowOther⟩ view added.view
    added.payLength added.keeps rfl (.inl rfl) rfl added.entry [.enqueueUnchecked occ es.length]
  exact ⟨entry, occ, tx', es, met, at', waited, met', pay, pay', sent, view, added, ahead, before, next⟩

#print axioms coldWildcardResolving_send_wildcard_of_run

end StackGlue.Poll
