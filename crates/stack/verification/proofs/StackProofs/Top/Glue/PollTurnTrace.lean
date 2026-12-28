import StackProofs.Top.Glue.PollTcpTurn
import StackProofs.Top.Glue.PollUdpTurn

/-! # Ordered joined traces for typed TCP and UDP turns

Lifts finite `TcpTurnRun` and `UdpTurnRun` executions to ordered per-iteration
joined witnesses recording each `ifacePrepare`, `ifaceEmit`, `Device.transmit`,
`Device.send`, transmitted frame slice, TX denial (both `none` and short-buffer
denial), and retry `Control` handoff, with `changed` threaded across all exits. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend SendRefusal)
open fictionet_interface_packets (Frame)

set_option autoImplicit false

namespace StackGlue.Poll

open StackDriven.Prepare (ifaceEmit ipLayer linkTakes networkTakes)
open StackGlue (tcpLayer udpLayer)

section TurnTraces

variable {D : Type} {R MB : Usize}

/-- Observable record of one transmitted frame: input device, requested length,
exact granted buffer, emitted wire octets, and post-send device state. -/
structure FrameOp (D : Type) where
  devIn : D
  len : Usize
  grantBuf : Slice U8
  bytes : Slice U8
  devOut : D

/-- Network writes on a transport retry before the shared lower prepare. -/
inductive TransportRetryNetworkWrite (before after : Stack R MB) : Prop
  | unchanged (link : after.link = before.link) (ip : after.ip = before.ip)
  | ipWant (request : IpSend U32 Unit)
      (link : after.link = before.link)
      (run : (ipLayer R MB).want before.ip before.last_now request = ok after.ip)
  | linkWant (request : Frame U32)
      (ip : after.ip = before.ip)
      (run : linkTakes.LayerInst.want before.link before.last_now request = ok after.link)

end TurnTraces

end StackGlue.Poll
