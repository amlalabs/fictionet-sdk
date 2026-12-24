import StackProofs.Top.Glue.PollUdpColdWildcardManyAppend

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- Each call takes the actual preceding native sockets, passes its real
handle and payload, and hands its exact return to the rest of the calls. -/
inductive PublicColdUdpSendRun (udp : sockets.UdpMemory UM UE U P Rows Addr) :
    UdpSocks → List (sockets.UdpHandle × Slice U8 × sockets.udp.UdpTo) → UdpSocks → Prop where
  | done {s} : PublicColdUdpSendRun udp s [] s
  | send {s middle out handle data to_ slot row calls}
      (rowOf : sockets.udp.UdpSockets.row_of udp s handle = ok (.Ok slot))
      (rowAt : (udpRowsOf udp).row s.udp.rows slot = ok (some row))
      (unbound : row.address = none) (noSource : UdpNamesEvery row to_)
      (unchecked : (∀ o, to_.remote.address = .V4 o → row.checked4 = .Unchecked) ∧
        (∀ o, to_.remote.address = .V6 o → row.checked6 = .Unchecked))
      {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
      (native : sockets.udp_calls.UdpSockets.send_slice udp s st handle data to_ = ok (.Ok (), middle))
      (tail : PublicColdUdpSendRun udp middle calls out) :
      PublicColdUdpSendRun udp s ((handle, data, to_) :: calls) out

/-- The exact occurrence and FIFO position for every native send, in order,
including separate occurrences with identical handles and bytes. -/
inductive PublicColdUdpSendObservations (udp : sockets.UdpMemory UM UE U P Rows Addr) :
    UdpSocks → List (sockets.UdpHandle × Slice U8 × sockets.udp.UdpTo) → UdpSocks →
    List (ColdWildcardOccurrence × Nat) → Prop where
  | done {s} : PublicColdUdpSendObservations udp s [] s []
  | send {s middle out handle data to_ slot row calls entry occ tx es met pay at' waited met' pay' rest}
      {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
      (native : sockets.udp_calls.UdpSockets.send_slice udp s st handle data to_ = ok (.Ok (), middle))
      (reached : ColdWildcardSendReadback udp s middle handle data to_ slot row entry occ tx)
      (view : View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.tx es met pay)
      (added : ColdWildcardQueueAppend (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst occ (Slice.len data) es pay tx at' waited met' pay')
      (tail : PublicColdUdpSendObservations udp middle calls out rest) :
      PublicColdUdpSendObservations udp s ((handle, data, to_) :: calls) out ((occ, es.length) :: rest)

/-- Follow a finite native public sequence with the physical queue and
wildcard observations in lockstep. -/
theorem PublicColdUdpSendRun.follow
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : UdpSocks} {calls}
    {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent}
    (native : PublicColdUdpSendRun udp before calls after)
    (start : ColdWildcardManyRel (udpMemOf udp) cfg facts n before.udp l h tracked refusal wcLog) :
    ∃ observed, PublicColdUdpSendObservations udp before calls after observed ∧
      observed.length = calls.length ∧
      ColdWildcardManyRel (udpMemOf udp) cfg facts n after.udp l h
        (tracked ++ observed.map fun item => ⟨item.1, item.2, .unchecked⟩) refusal
        (wcLog ++ observed.map fun item => .enqueueUnchecked item.1 item.2) := by
  induction native generalizing tracked wcLog with
  | done => exact ⟨[], .done, rfl, by simpa using start⟩
  | send rowOf rowAt unbound noSource unchecked sent _ ih =>
    obtain ⟨entry, occ, tx, es, met, pay, at', waited, met', pay', ran, view, appended, _, next⟩ :=
      coldWildcardMany_of_send_slice storage entries start rowOf rowAt unbound noSource unchecked sent
    obtain ⟨rest, seen, length, finish⟩ := ih next
    exact ⟨(occ, es.length) :: rest, .send sent ran view appended seen,
      by simp [length], by simpa only [List.map_cons, List.append_assoc, List.singleton_append] using finish⟩

/-- An ordinary initial retained table enters the indexed wildcard relation by
the same native public calls. -/
theorem PublicColdUdpSendRun.start_retained
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : UdpSocks} {calls}
    {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    (native : PublicColdUdpSendRun udp before calls after)
    (start : RetainedUdpBundleRel (udpMemOf udp) cfg facts n before.udp l h) :
    ∃ observed, PublicColdUdpSendObservations udp before calls after observed ∧
      observed.length = calls.length ∧
      ColdWildcardManyRel (udpMemOf udp) cfg facts n after.udp l h
        (observed.map fun item => ⟨item.1, item.2, .unchecked⟩) none
        (observed.map fun item => .enqueueUnchecked item.1 item.2) := by
  obtain ⟨observed, receipts, length, final⟩ :=
    native.follow storage entries ((coldWildcardMany_nil_iff (wcLog := [])).mpr start)
  exact ⟨observed, receipts, length, by simpa only [List.nil_append] using final⟩

#print axioms PublicColdUdpSendRun.follow
#print axioms PublicColdUdpSendRun.start_retained

end StackGlue.Poll
