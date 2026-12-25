import StackProofs.Top.Glue.PollActiveUdpSocketSendRoom
import StackProofs.Top.Glue.PollPublicRoutedMixedRecorded
import StackProofs.Top.Glue.PollActiveUdpSocketRetainedOps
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
  refine ⟨q, tagged, ⟨st.run, st.kept, ?_, st.slotSound⟩⟩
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
    obtain ⟨sameUdp, _, reached⟩ := udpSockets_take_error_preserves_tableInv entries table tag ran
    exact ⟨reached, sameUdp ▸ UdpRowsExtEq.refl _ _⟩
  | bindRefused _ _ _ ran unchanged =>
    have reached := (udpSockets_bind_preserves_tableInv laws.rows table tag ran).1
    exact ⟨reached, unchanged ▸ UdpRowsExtEq.refl _ _⟩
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

end StackGlue.Poll
