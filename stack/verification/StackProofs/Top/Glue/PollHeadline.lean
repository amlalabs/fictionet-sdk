import StackProofs.Top.HeadlineJoinSettle
import StackProofs.Effect.Stack.New
import StackProofs.Top.Glue.PollClosingTcpCalls
import StackProofs.Top.Glue.PollEgressUdpCalls
import StackProofs.Top.Glue.PollEntryPrefix
import StackProofs.Top.Glue.PollHistoryAssemblyCore
import StackProofs.Top.Glue.PollInterfaceApart
import StackProofs.Effect.Stack.LastNow
import StackProofs.Effect.Tx.TcpFirst

/-! The calls the poll makes beside the two transports, as one api of the joined layers. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_core
open Machines.Calls StackHeadlineJoin StackIpTold StackIpLessons

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Input" => PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "rowOps" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

local notation "ipMem" => StackEffect.Tx.ipMem R MB

/-- The socket APIs, addressed report pulls, TCP settlement and idle
lower prepares performed by the native scheduler. -/
abbrev openPollApi
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (deviceMtu : U32) : Api Layers
      (Sum (layer.Either TcpLayerTopJoin.TcpSettleCall UdpLayerTop.UdpPullCall) ChainScheduleCall)
      (Sum (layer.Either TcpLayerTopJoin.TcpSettleAnswer UdpLayerTop.UdpPullAnswer) Bool) :=
  chainScheduleApi (StackDriven.Prepare.networkTakes R MB)
    (StackDriven.Prepare.transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst).LayerInst
    (pollUdpCallsApi udp (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu))

end StackGlue.Poll
