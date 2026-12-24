import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinals
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistorySend

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- Assign one new structural ID from the exact native successful send. The new
ID records the native slot, FIFO position and literal datagram, with unchanged
older IDs and octets. Ordinary, wildcard and named edges also advance the
source history. The acquiring bootstrap branch receives an ID at the native
append, with its bootstrap permission and actual byte readback. -/
theorem publicSource_send_assigns_ordinal {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} (sendFacts : facts₀.sendFacts = sendFactsOf c₀) {n : Usize}
    {history : PublicSourceHistory} {set : Sockets} {us' : UdpSocks} {handle : sockets.UdpHandle}
    {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {ledger : List PublicUdpOrdinalEntry} {ordinary : List (Usize × Udp.Host.PendingSend)}
    (aligned : PublicUdpOrdinalAlignment ledger history ordinary)
    (initial : history.OnRows udp c₀ facts₀ n set)
    (table : UdpSocketTableInv udp set.udp) (tag : handle.tag ≠ 0#u64)
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (ran : sockets.udp_calls.UdpSockets.send_slice udp set.udp st handle data to_ = ok (.Ok (), us')) :
    ∃ slot row entry loc sc tx' es met at' waited met', ∃ pay pay' : Slice U8,
      UdpReadySendInput udp set.udp st handle data to_ slot row entry loc sc ∧
      UdpReadySendWriteback udp set.udp us' data to_ slot row entry loc sc tx' ∧
      View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.tx es met pay ∧
      View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst tx'
        (waited ++ [udpReadySendMeta row to_ entry loc sc data at']) met' pay' ∧
      (waited.map (waitingOf pay'.val) = es.map (waitingOf pay.val)) ∧
      octetsOf pay'.val (udpReadySendMeta row to_ entry loc sc data at') = data.val ∧
      (∀ e ∈ history.entries, e.KeptAhead (udpMemOf udp) set.udp.udp.rows us'.udp.rows) ∧
      (∀ e ∈ history.entries, e.slot = slot → e.pos < es.length) ∧
      ∃ queue : PublicUdpOrdinalPosition,
        let sent := publicUdpSendOf slot row entry to_ data loc sc
        let born := publicUdpOrdinalBirth sent es.length queue
        let next := ledger ++ [born]
        queue.slot = slot ∧ queue.fifo = es.length ∧
        next[ledger.length]? = some born ∧
        (∀ id, id < ledger.length → next[id]? = ledger[id]?) ∧
        ((queue = .bootstrap slot es.length ∧ sc = .Unspecified ∧ row.bootstrap = .Acquiring ∧
            to_.local = some loc ∧ loc = coldWildcardZeroAddr .v4) ∨
          ∃ (c : Cfg) (after : PublicSourceHistory) (event : Option PublicSourceEvent), c.s4 = set.udp.udp.source4 ∧ c.s6 = set.udp.udp.source6 ∧ c.z4 = set.udp.udp.size4_max ∧
            c.z6 = set.udp.udp.size6_max ∧
            UdpEffect.ReadsAs (udpMemOf udp).AddressListInst set.udp.udp.addresses c.addrs ∧
            PublicSendStep facts₀ c₀ c (Slice.len data) history sent es.length after ∧
            after.OnRows udp c₀ facts₀ n { set with udp := us' } ∧
            after.log.sends = history.log.sends ++ [sent] ∧
            after.log.sources = history.log.sources ++ event.toList ∧
            PublicUdpOrdinalAlignment next after (ordinary ++ queue.ordinaryEntry.toList)) := by
  obtain ⟨slot, row, entry, loc, sc, tx', es, met, at', waited, met', pay, pay', input, wrote, view, view',
    keeps, reads, ahead, earlier, which⟩ := publicSource_send_on_rows storage entriesLaw sendFacts initial table tag ran
  refine ⟨slot, row, entry, loc, sc, tx', es, met, at', waited, met', pay, pay', input, wrote, view, view',
    keeps, reads, ahead, earlier, ?_⟩
  rcases which with boot | ⟨c, after, s4, s6, z4, z6, readAddrs, step, onRows⟩
  · refine ⟨.bootstrap slot es.length, rfl, rfl, ?_, ?_, Or.inl ⟨rfl, boot⟩⟩
    · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    · exact fun _ inside => List.getElem?_append_left inside
  · obtain ⟨queue, event, sameSlot, samePos, sends, sources, alignment, born, older⟩ := step.ordinal_birth aligned
    exact ⟨queue, sameSlot, samePos, born, older,
      Or.inr ⟨c, after, event, s4, s6, z4, z6, readAddrs, step, onRows, sends, sources, alignment⟩⟩

#print axioms publicSource_send_assigns_ordinal

end StackGlue.Poll
