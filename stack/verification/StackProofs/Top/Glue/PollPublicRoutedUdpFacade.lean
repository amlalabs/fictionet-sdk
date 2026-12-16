import StackProofs.Top.Glue.PollPublicRoutedMixedRecorded
import StackProofs.Top.Glue.PollActiveUdpSocketSendRoom
import StackProofs.Top.Glue.PollUdpColdWildcardState

/-! Retained UDP readbacks for actual public facade returns. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}

local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

private theorem UdpRowsExtEq.preserves_boot {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {n : Usize} {before after : UdpState} {ports : List Udp.Host.ReceivePort}
    (ext : UdpRowsExtEq mem before after) (boot : BootOk mem c before.rows ports n) :
    BootOk mem c after.rows ports n :=
  { mode := boot.mode
    ports := fun port => (boot.ports port).trans (by
      constructor
      · rintro ⟨j, row, read, equal⟩
        exact ⟨j, row, { read with row := (ext.rowEq j).trans read.row }, equal⟩
      · rintro ⟨j, row, read, equal⟩
        exact ⟨j, row, { read with row := (ext.rowEq j).symm.trans read.row }, equal⟩)
    acquiring := fun j row limit read => boot.acquiring j row limit ((ext.rowEq j).symm.trans read) }

/-- Identical row reads carry the complete retained relation to the actual
returned storage, including when native code writes the original row back. -/
theorem UdpRowsExtEq.preserves_retainedBundleRel {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    {before after : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    (unchanged : UdpRowsExtEq mem before after)
    (live : RetainedUdpBundleRel mem c facts n before l h) :
    RetainedUdpBundleRel mem c facts n after l h := by
  obtain ⟨q, tagged, st⟩ := live
  have body := st.body
  have bound : ∀ j row, BoundAt mem after.rows n j row ↔ BoundAt mem before.rows n j row :=
    fun _ _ => BoundAt.rows_iff unchanged.rowEq
  refine ⟨q, tagged, ⟨st.run, st.kept, ?_, ?_, st.slotSound⟩⟩
  · rw [unchanged.sameFields]
    exact st.notUnfit
  · rw [unchanged.sameFields]
    refine { body with
      count := unchanged.countEq.trans body.count
      slots := (udpSlotCount_of_ext (mem := mem) unchanged.countEq unchanged.rowEq).trans body.slots
      ports := fun port => (body.ports port).trans (by simp only [bound])
      apart := fun i j a b hi hj ra rb => body.apart i j a b hi hj
        ((unchanged.rowEq i).symm.trans ra) ((unchanged.rowEq j).symm.trans rb)
      boot := unchanged.preserves_boot body.boot
      heads := fun i row hi read => body.heads i row hi ((unchanged.rowEq i).symm.trans read)
      emptyRow := fun i hi read => body.emptyRow i hi ((unchanged.rowEq i).symm.trans read)
      fifo := fun i row hi read => body.fifo i row hi ((unchanged.rowEq i).symm.trans read)
      tagPresent := fun entry member => by
        obtain ⟨hi, row, read⟩ := body.tagPresent entry member
        exact ⟨hi, row, (unchanged.rowEq entry.1).trans read⟩
      emptyReady := fun i row hi read => body.emptyReady i row hi ((unchanged.rowEq i).symm.trans read) }

def NativeUdpFacadeCall.handle {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {before after : UdpSocks} (call : NativeUdpFacadeCall udp before after) : sockets.UdpHandle :=
  match call with
  | .setOptions h .. | .takeIcmpError h .. | .bindRefused h ..
  | .sendSliceRefused h .. | .sendWrittenRefused h .. => h

/-- The native facade return carries the table and exact per-row readbacks. -/
theorem NativeUdpFacadeCall.rows_of_run
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (laws : UdpStorageLaws (udpMemOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : UdpSocks} (call : NativeUdpFacadeCall udp before after)
    (table : UdpSocketTableInv udp before) (tag : call.handle.tag ≠ 0#u64) :
    UdpSocketTableInv udp after ∧ UdpRowsExtEq (udpMemOf udp) before.udp after.udp := by
  cases call with
  | setOptions handle options answer ran =>
    obtain ⟨sameUdp, _, reached⟩ := udpSockets_set_options_preserves_tableInv entries table tag ran
    exact ⟨reached, sameUdp ▸ UdpRowsExtEq.refl _ _⟩
  | takeIcmpError handle answer ran =>
    obtain ⟨sameUdp, _, reached⟩ := udpSockets_take_icmp_error_preserves_tableInv entries table tag ran
    exact ⟨reached, sameUdp ▸ UdpRowsExtEq.refl _ _⟩
  | bindRefused handle endpoint error ran =>
    obtain ⟨reached, _, _, _, _, sameRows⟩ := udpSockets_bind_retained_outcome laws.rows table tag ran
    exact ⟨reached, sameRows⟩
  | sendSliceRefused handle data destination error ran =>
    obtain ⟨reached, _, _, _, _, sameRows⟩ := udpSockets_send_slice_retained_outcome laws entries table tag ran
    exact ⟨reached, sameRows⟩
  | sendWrittenRefused handle error ran =>
    obtain ⟨reached, _, _, _, _, sameRows⟩ := udpSockets_send_written_retained_outcome laws entries table tag ran
    exact ⟨reached, sameRows⟩

/-- Actual refusal and facade results preserve the retained history and
produce the socket-table invariant on the returned storage. -/
theorem NativeUdpFacadeCall.preserves_retained
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (laws : UdpStorageLaws (udpMemOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : UdpSocks} (call : NativeUdpFacadeCall udp before after)
    {c : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    (table : UdpSocketTableInv udp before) (tag : call.handle.tag ≠ 0#u64)
    (live : RetainedUdpBundleRel (udpMemOf udp) c facts n before.udp l h) :
    UdpSocketTableInv udp after ∧
    UdpRowsExtEq (udpMemOf udp) before.udp after.udp ∧
    RetainedUdpBundleRel (udpMemOf udp) c facts n after.udp l h := by
  obtain ⟨table', ext⟩ := call.rows_of_run laws entries table tag
  exact ⟨table', ext, ext.preserves_retainedBundleRel live⟩

/-- The exact same readbacks preserve the queued wildcard occurrence and phase. -/
theorem UdpRowsExtEq.preserves_coldWildcardAdmission {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {facts : Udp.Host.Facts} {n : Usize} {before after : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {occ : ColdWildcardOccurrence} {pos : Nat} {phase : ColdWildcardPhase}
    {wcLog : List ColdWildcardEvent}
    (ext : UdpRowsExtEq mem before after)
    (live : ColdWildcardAdmissionRel mem c facts n before l h occ pos phase wcLog) :
    ColdWildcardAdmissionRel mem c facts n after l h occ pos phase wcLog := by
  obtain ⟨q, tagged, st⟩ := live
  have body := st.body
  have bound : ∀ j row, BoundAt mem after.rows n j row ↔ BoundAt mem before.rows n j row :=
    fun _ _ => BoundAt.rows_iff ext.rowEq
  refine ⟨q, tagged, ⟨st.run, st.kept, ?_, ?_, st.slotSound⟩⟩
  · rw [ext.sameFields]
    exact st.notUnfit
  · rw [ext.sameFields]
    refine { body with
      count := ext.countEq.trans body.count
      slots := (udpSlotCount_of_ext (mem := mem) ext.countEq ext.rowEq).trans body.slots
      ports := fun port => (body.ports port).trans (by simp only [bound])
      apart := fun i j a b hi hj ra rb => body.apart i j a b hi hj
        ((ext.rowEq i).symm.trans ra) ((ext.rowEq j).symm.trans rb)
      boot := ext.preserves_boot body.boot
      headsOther := fun i row hi other read => body.headsOther i row hi other ((ext.rowEq i).symm.trans read)
      headAtSlot := fun row read => by
        cases phase <;> exact body.headAtSlot row ((ext.rowEq occ.slot).symm.trans read)
      emptyRow := fun i hi read => body.emptyRow i hi ((ext.rowEq i).symm.trans read)
      fifoOther := fun i row hi other read => body.fifoOther i row hi other ((ext.rowEq i).symm.trans read)
      fifoAtSlot := ?_
      tagPresent := fun entry member => by
        obtain ⟨hi, row, read⟩ := body.tagPresent entry member
        exact ⟨hi, row, (ext.rowEq entry.1).trans read⟩
      emptyReady := fun i row hi read => body.emptyReady i row hi ((ext.rowEq i).symm.trans read) }
    obtain ⟨row, read, queue⟩ := body.fifoAtSlot
    refine ⟨row, (ext.rowEq occ.slot).trans read, ?_⟩
    cases phase <;> exact queue

/-- Public facade returns preserve the exact wildcard still queued. -/
theorem NativeUdpFacadeCall.preserves_coldWildcard
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (laws : UdpStorageLaws (udpMemOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : UdpSocks} (call : NativeUdpFacadeCall udp before after)
    {c : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {occ : ColdWildcardOccurrence} {pos : Nat} {phase : ColdWildcardPhase}
    {wcLog : List ColdWildcardEvent}
    (table : UdpSocketTableInv udp before) (tag : call.handle.tag ≠ 0#u64)
    (live : ColdWildcardAdmissionRel (udpMemOf udp) c facts n before.udp l h occ pos phase wcLog) :
    UdpSocketTableInv udp after ∧
      ColdWildcardAdmissionRel (udpMemOf udp) c facts n after.udp l h occ pos phase wcLog := by
  obtain ⟨table', ext⟩ := call.rows_of_run laws entries table tag
  exact ⟨table', ext.preserves_coldWildcardAdmission live⟩

#print axioms UdpRowsExtEq.preserves_retainedBundleRel
#print axioms NativeUdpFacadeCall.preserves_retained
#print axioms NativeUdpFacadeCall.preserves_coldWildcard

end StackGlue.Poll
