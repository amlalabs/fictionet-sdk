import StackProofs.Top.Glue.PollUdpPublicResolvingSourceIngressTaken
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceIngressReadback
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingApplicationNative

/-! # Public `recv` and `recv_slice` on the public history

Every answer of both calls, at any stage: lookups active or not, a report owed or
not, named entries queued or not. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- A read that found nothing leaves every row as it was. -/
theorem UdpNoHead.same_rows {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst) {us us' : UdpSocks}
    {handle : sockets.UdpHandle} {why : sockets.udp.UdpRecvError} (none_ : UdpNoHead udp us handle why us') :
    UdpRowsExtEq udp.fictionet_layer_udpmemoryMemoryInst us.udp us'.udp := by
  cases none_ with
  | stale | missing => exact .refl _ _
  | empty _ read access => exact .of_row_write_same storage.rows read access

end StackGlue.Poll
