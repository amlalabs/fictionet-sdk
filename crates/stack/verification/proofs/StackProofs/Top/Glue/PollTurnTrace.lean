import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollTcpTurn
import StackProofs.Top.Glue.PollUdpTurn

/-! # What a turn does at the device

`FrameOp` is one frame sent or refused. `TransportRetryNetworkWrite` is what a step that answers `.Retry` writes in IP
and Link. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend SendRefusal)
open fictionet_interface_packets (Frame)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

open StackDriven.Prepare (ifaceEmit ipLayer networkTakes)
open StackGlue (tcpLayer udpLayer)

section TurnTraces

variable {D : Type} {im : IpMemory}

/-- Observable record of one transmitted frame: input device, requested length,
exact granted buffer, emitted wire octets, and post-send device state. -/
structure FrameOp (D : Type) where
  devIn : D
  len : Usize
  grantBuf : Slice U8
  bytes : Slice U8
  devOut : D

/-- Network writes on a transport retry before the shared lower prepare. -/
inductive TransportRetryNetworkWrite (before after : stackOn! lm im) : Prop
  | unchanged (link : after.link = before.link) (ip : after.ip = before.ip)
  | ipWant (request : IpSend U32 fictionet_interface_datagrams.Leading)
      (link : after.link = before.link)
      (run : (ipLayer im).want before.ip before.last_now request = ok after.ip)
  | linkWant (request : Frame U32)
      (ip : after.ip = before.ip)
      (run : lm.takes.LayerInst.want before.link before.last_now request = ok after.link)


end TurnTraces

end StackGlue.Poll
