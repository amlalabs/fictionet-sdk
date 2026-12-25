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

def NativeUdpFacadeCall.handle {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {before after : UdpSocks} (call : NativeUdpFacadeCall udp before after) : sockets.UdpHandle :=
  match call with
  | .setOptions h .. | .takeIcmpError h .. | .bindRefused h ..
  | .sendSliceRefused h .. | .sendWrittenRefused h .. => h

end StackGlue.Poll
