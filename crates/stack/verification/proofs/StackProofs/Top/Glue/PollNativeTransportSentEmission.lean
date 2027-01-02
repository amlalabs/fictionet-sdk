import StackProofs.Top.Glue.PollTransportChoice
import StackProofs.Top.Glue.PollIpHeader
import StackProofs.Top.Glue.PollEntryRoutesSpec
import StackProofs.Top.Glue.PollUdpRetryClock
import StackProofs.Top.Glue.PollRankUdp
import StackProofs.Top.Glue.PollLowerStepReplay
import StackProofs.Top.Glue.PollUdpSentOperationLeaves
import StackProofs.Top.Glue.PollDeviceGrantLengths

/-! Exact transport emitters and device traces from a successful native member step. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines Machines.Calls Machines.Storage
open StackEffect.Tx (ipMem)
open StackGlue (tcpLayer)
open StackIpTold (ipLessonCall)
open fictionet_layer_link (HEADER MIN_FRAME)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Layers" => Joined lm im TM UM B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "NetworkOps" => StackDriven.Prepare.networkTakes lm im
local notation "TransportOps" => StackDriven.Prepare.transportsTakes
  tcp.fictionet_layer_tcpmemoryMemoryInst udp.fictionet_layer_udpmemoryMemoryInst

/-- The actual native prepared transport, network header, and emit return
at the selected transport's poll tick. -/
abbrev NativeTransportEmission (before after : Layers) (tick : U64) (frame : Slice U8) : Prop :=
  ∃ (upper : TransportPair TM UM B G C O U P Rows Addr) (lower : Network lm im)
    (unit : layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))
    (outer : layer.Header fictionet_interface_frames.Device) (total : Usize) (input : Slice U8),
    (TransportOps).LayerInst.prepare before.upper tick =
      ok (some unit, upper) ∧
    (NetworkOps).LayerInst.header before.lower unit.requested = ok (.Now outer, lower) ∧
    total.val = outer.len.val + unit.len.val ∧
    input.length = max total.val outer.least.val ∧
    StackDriven.Prepare.ifaceEmit Tcp udp.fictionet_layer_udpmemoryMemoryInst lm im
        ⟨lower, upper, .Upper outer.len unit.requested total⟩ tick input = ok (after, frame) ∧
    after.pending = .Nothing

end StackGlue.Poll
