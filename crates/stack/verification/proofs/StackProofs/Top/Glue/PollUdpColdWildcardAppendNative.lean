import StackProofs.Top.Glue.UdpSendSliceCall
import StackProofs.Top.Glue.PollUdpRetainedBundleEntry
import StackProofs.Top.Glue.PollUdpColdWildcardState
import StackProofs.Top.Glue.PollActiveUdpSocketRetainedOps

/-! # Ordinary ready UDP send behind a queued cold wildcard: the native queue

A successful public `UdpSockets.send_slice` of an ordinary packet (one that
satisfies `RetainedSendOf` at the queue's current configuration) while one cold
wildcard is still queued:
- `UdpReadySendInput` names the native reads of the call before it runs: the
  row, its table entry, and the source it goes from;
- `UdpReadySendWriteback` is what the call leaves on the returned sockets;
- `ColdWildcardReadyAppend` is the FIFO result on the chosen row, either the
  wildcard's own row (`esBefore ++ [m] ++ esAfter ++ [newMeta]`) or another one.

The packet's witness is stated before the call, on the caller's octets with the
run at offset zero (`OrdinaryReadySend`): the place in the ring is the queue's
choice and no field of `RetainedSendOf` reads it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ReadySendNative

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- What `UdpSockets.send_slice` reads before it queues anything. -/
structure UdpReadySendInput (udp : sockets.UdpMemory UM UE U P Rows Addr) (us : UdpSocks)
    {RS MS : Std.Usize} (st : fictionet_stack.Stack RS MS)
    (handle : sockets.UdpHandle) (data : Slice U8) (to_ : sockets.udp.UdpTo)
    (slot : Usize) (row : Socket U P) (entry : sockets.UdpEntry)
    (loc : addresses.Address) (sc : SourceCheck) : Prop where
  rowOf : sockets.udp.UdpSockets.row_of udp us handle = ok (.Ok slot)
  rowAt : (udpRowsOf udp).row us.udp.rows slot = ok (some row)
  entryAt : ∃ es, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us.entries = ok es ∧
    es[slot]? = some entry
  source : udpEndsFrom
    (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
    (udpMemOf udp).coreconvertAsMutSelf_MetaSliceMetaInst
    (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
    (udpMemOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst
    st row to_ (Slice.len data) (udpLimits st) (us.udp.source4, us.udp.source6) =
      ok (.Ok (loc, sc))

end ReadySendNative

end StackGlue.Poll
