import StackProofs.Top.Glue.PollUdpRetainedBundleSendCore
import StackProofs.Top.Glue.PollUdpColdWildcardAppendNative

/-! Retain the exact returned ordinary UDP queue after a public send. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}

local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- A successful native send appends its actual bytes at the reached row.
The rest of the retained normal table uses the same checked writeback. -/
theorem RetainedUdpNormalBody.send_slice_ready_queued
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {us us' : UdpSocks} {handle : sockets.UdpHandle} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {c : Cfg} {q : Udp.Host.RunWithResolution} {up : List Up'} {n slot : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {packet : Udp.Host.PendingSend}
    {row : Socket U P} {entry : sockets.UdpEntry} {localAddress : addresses.Address} {source : SourceCheck}
    (body : RetainedUdpNormalBody (udpMemOf udp) c us.udp q up n tagged)
    (table : UdpSocketTableInv udp us) (tag : handle.tag ≠ 0#u64)
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (read : UdpReadySendInput udp us st handle data to_ slot row entry localAddress source)
    (ready : OrdinaryReadySend c q.udp.host.ports q.udp.host.bootstrap row to_ entry localAddress source data packet)
    (native : sockets.udp_calls.UdpSockets.send_slice udp us st handle data to_ = ok (.Ok (), us')) :
    UdpSocketTableInv udp us' ∧
      RetainedUdpNormalBody (udpMemOf udp) c us'.udp
        { udp := { q.udp with sending := q.udp.sending ++ [packet.taken] },
          pending := q.pending ++ [packet] } up n (tagged ++ [(slot, packet)]) := by
  obtain ⟨output, writeback⟩ := udpSockets_send_slice_ready_writeback storage entries table tag read native
  obtain ⟨count, es, e, actualCount, entriesRead, slotIndex, slotLt, entryRead, named, tagRead⟩ :=
    (table.row_of_nonzero_tag_iff tag slot).mp read.rowOf
  have inside : slot.val < n.val := by
    have equal := Library.ok_inj (actualCount.symm.trans body.count)
    simpa only [equal] using slotLt
  obtain ⟨oldMeta, met, oldPay, oldQueue⟩ := (body.fifo slot row inside read.rowAt).tx
  obtain ⟨at', met', pay', capacity, view, keeps, _, appended⟩ := writeback.appended storage ready oldQueue.view
  have sends : List.Forall₂ (RetainedSendOf c q.udp.host.ports q.udp.host.bootstrap pay'.val)
      oldMeta (pendingAtRow slot tagged) := by
    let changePay : ∀ {ms packets}, List.Forall₂
        (RetainedSendOf c q.udp.host.ports q.udp.host.bootstrap oldPay.val) ms packets →
        (∀ m ∈ ms, octetsOf pay'.val m = octetsOf oldPay.val m) →
        List.Forall₂ (RetainedSendOf c q.udp.host.ports q.udp.host.bootstrap pay'.val) ms packets := by
      intro ms packets h
      induction h with
      | nil => intro _; exact .nil
      | cons head _ ih =>
        intro keptBytes
        exact .cons (head.with_pay (keptBytes _ List.mem_cons_self))
          (ih fun m member => keptBytes m (List.mem_cons_of_mem _ member))
    exact changePay oldQueue.sends keeps
  have queue : ∃ es metaSlice pay, RetainedTxQueue (udpMemOf udp) c q.udp.host.ports q.udp.host.bootstrap output
      (pendingAtRow slot tagged ++ [packet]) es metaSlice pay :=
    ⟨oldMeta ++ [udpReadySendMeta row to_ entry localAddress source data at'], met', pay',
      view, by rw [capacity]; exact oldQueue.cap, forall₂_append sends (.cons appended .nil)⟩
  have rows : ∀ j, (udpRowsOf udp).row us'.udp.rows j =
      if j = slot then ok (some { row with tx := output }) else (udpRowsOf udp).row us.udp.rows j := by
    intro j
    by_cases selected : j = slot
    · subst j
      rw [ite_eq_left rfl]
      exact writeback.rowAt
    · rw [ite_eq_right selected]
      exact writeback.rowOther j selected
  refine ⟨writeback.table, ?_⟩
  have next := body.append_ready_queue ready.resolution inside read.rowAt
    (writeback.rowCount.trans body.count) rows queue
  rw [writeback.udpFrame]
  exact next

/-- The existing UDP enqueue event for the exact ready packet. -/
def nativeReadyTake (facts : Udp.Host.Facts) (c : Cfg)
    (q : RunWithConfig) (packet : Udp.Host.PendingSend) : RetainedUdpEvent :=
  .configured (.pull (.base (.ordinary
    (.take ((effectiveConfigFacts facts c q.live).sendFacts q.res.udp.host.ports q.res.udp.host.bootstrap packet.request)
      packet.request packet.reportedSource))))

/-- Native enqueue evidence determines the next model state without assuming a
run extension or identifying the public socket action with a UDP layer call. -/
theorem nativeReadyTake_step {facts : Udp.Host.Facts} {c : Cfg}
    {q : RunWithConfig} {packet : Udp.Host.PendingSend}
    (agrees : q.res.agrees) (ready : packet.resolution = .ready) (fresh : packet.ended = false)
    (allowed : ∃ out, Udp.Host.SendAllowed ((effectiveConfigFacts facts c q.live).sendFacts
      q.res.udp.host.ports q.res.udp.host.bootstrap packet.request) packet.request (.sent out packet.reportedSource)) :
    RetainedUdpEvent.step facts c q (nativeReadyTake facts c q packet)
      { q with res := { udp := { q.res.udp with sending := q.res.udp.sending ++ [packet.taken] },
                        pending := q.res.pending ++ [packet] } } := by
  have exactPacket : packet = ⟨packet.request, packet.reportedSource, .ready, false⟩ := by
    cases packet
    simp_all
  have exactTaken : packet.taken = ⟨packet.request, packet.reportedSource, false⟩ := by
    cases packet
    simp_all [Udp.Host.PendingSend.taken]
  exact ⟨rfl, agrees, by
    change (q.res.pending ++ [packet]).map Udp.Host.PendingSend.taken =
      q.res.udp.sending ++ [packet.taken]
    rw [List.map_append, agrees]
    rfl,
    rfl, Udp.Host.runStep_take_iff.mpr ⟨allowed, rfl, by rw [exactTaken], rfl, rfl⟩,
    by change q.res.pending ++ [packet] = _; rw [← exactPacket]⟩

#print axioms RetainedUdpNormalBody.send_slice_ready_queued
#print axioms nativeReadyTake_step

end StackGlue.Poll
