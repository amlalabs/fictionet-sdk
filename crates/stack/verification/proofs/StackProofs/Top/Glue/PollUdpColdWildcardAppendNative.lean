import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.UdpSendSliceCall
import StackProofs.Top.Glue.PollUdpRetainedBundleEntry
import StackProofs.Top.Glue.PollUdpColdWildcardState
import StackProofs.Top.Glue.PollActiveUdpSocketRetainedOps

/-! # What a UDP `send_slice` reads before it queues the datagram

`UdpReadySendInput` names the row, its table entry and the source the datagram goes from. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open scoped UdpLayerRfc

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

section ReadySendNative

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- What `UdpSockets.send_slice` reads before it queues anything. -/
structure UdpReadySendInput (udp : sockets.UdpMemory UM UE U P Rows Addr) (us : UdpSocks)
    {RS MS : Std.Usize} (st : stackOn! lm RS MS)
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
