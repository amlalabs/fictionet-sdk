import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapTable
import StackProofs.Top.Glue.PollNetTraceUdpSendMade
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapPlain

/-! # What every call that sends or gives a permission keeps

A place taken from 0.0.0.0 stands only while its row has the permission:
`end_ipv4_bootstrap` takes it back, a bound row cannot be bound again, and a close takes
every place. That is part of `UdpRoomsMade`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpQueue Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}

/-- The records, the send queues and the standing places together. -/
structure UdpBootstrapKept (udp : sockets.UdpMemory UM UE U P Rows Addr) (n : Usize)
    (entries : List BootstrapUdpTracked) (table : sockets.udp.UdpSockets UM UE U P Rows Addr) : Prop where
  records : BootstrapUdpTable (udp.fictionet_layer_udpmemoryMemoryInst) n table.udp entries
  plain : UdpTxPlain (udp.fictionet_layer_udpmemoryMemoryInst) table.udp
  rooms : UdpRoomsMade udp table

end StackGlue.Poll
