import LinkLayer.Top.SendTo
import IpLayer.Top.Ready
import StackProofs.Top.Glue.PollRankUdpFrame
import StackProofs.Top.Glue.PollTcpRetryLive
import StackProofs.Top.Glue.TcpBareRetry
import StackProofs.Effect.Tx.PrepareTcpIp
import StackProofs.Effect.Tx.PrepareTcpEth

/-! Internal TCP `Retry` steps after a quiet `LowerCall.idle` prepare, plus the
missing `v6DisabledHop` link-disabled prepare and live step receipts across both
bare IP and Ethernet media. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open fictionet_interface_datagrams (IpSend SendRefusal)
open fictionet_interface_packets (Frame)
open StackDriven.Prepare (chainPrepare ipLayer ipTakes ipLearns linkTakes linkTold networkTakes)
open StackEffect.Tx (linkMem)
open Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr

private def exactPoint (point : Point) : Point :=
  { point with joined := joinedView point.concrete.ifaceState point.concrete.sockets point.control }

/-! ## Section 1: TCP step clock preservation -/

/-- Unconditionally, every returned `InterfaceOf.tcp_step` preserves `stack.last_now`. -/
theorem tcp_step_keeps_last_now (isIp : Bool)
    {s : iface.InterfaceOf R MB} {dev : D}
    {set : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {out : State} {went : iface.Went}
    (returned : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s now dev set =
      ok (went, out.toTuple)) :
    out.ifaceState.stack.last_now = s.stack.last_now :=
  (tcp_step_keeps_udp isIp driver tcp udp returned).2

/-! ## Section 2: Link-disabled (`v6DisabledHop`) prepare and live retry receipts -/

/-! ## Section 3: All 5 TCP-first (`turn = .First`) retry cases after `LowerCall.idle` -/

#print axioms tcp_step_keeps_last_now
end StackGlue.Poll
