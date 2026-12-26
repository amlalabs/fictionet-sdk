import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressLoop

/-! # Indexed UDP histories with a reached interface and device invariant

One ambient predicate accompanies the indexed UDP histories. Each law advances
it along one actual local transition. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp udpEmpty tcpIdle : Bool}
variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
variable {ready : EgressState R MB D TM UM TE UE B G C O U P Rows Addr → Prop}

/-- Both components describe the same returned state. -/
def ColdWildcardEgressHistory.ReachesGuarded
    (history : ColdWildcardEgressHistory) (ready : State → Prop)
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (out : State) : Prop :=
  ready out ∧ history.Reaches udp c₀ facts₀ n out.sockets

/-- Local correspondence at actual run boundaries. The round law can use the
full reached interface/device invariant and receives the actual complete
native round result, including any lower transitions and retry pull. -/
structure ColdWildcardEgressGuardedLaws
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp udpEmpty : Bool) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (ready : State → Prop) : Prop where
  lower : ∀ {start : State} {stack : Stack R MB} {dev : D} {before continues changed : Bool},
    LowerDrain driver now start.ifaceState.stack start.dev before stack dev continues changed →
    ready start → ready { start with ifaceState := { start.ifaceState with stack }, dev }
  /-- The reassemblies past their deadline end when the device refuses a frame of the drain. -/
  expire : ∀ {start : State} {ip : StackEffect.StackIp R MB},
    fictionet_layer_ip.Ip.expire (StackEffect.Tx.ipMem R MB) start.ifaceState.stack.ip start.ifaceState.stack.last_now = ok ip →
    ready start → ready (start.withIp ip)
  round : ∀ idle {start : State} {before : Bool} {result : EgressAdvance State}
    {history : ColdWildcardEgressHistory},
    egressRound isIp udpEmpty idle driver now tcp udp start before = ok result →
    ready start → history.At udp c₀ facts₀ n start.sockets →
    match result with
    | .next next _ => history.ReachesGuarded ready udp c₀ facts₀ n next
    | .stop out _ _ => history.ReachesGuarded ready udp c₀ facts₀ n out
  pull : ∀ {start : State} {set : Sockets} {history : ColdWildcardEgressHistory},
    udpPulled udp start = ok set →
    ready start → history.At udp c₀ facts₀ n start.sockets →
    history.ReachesGuarded ready udp c₀ facts₀ n { start with sockets := set }
  textWaits : TextWaitsKept tcp ready
  finish : ∀ {start : State} {set : Sockets} {swept : Bool},
    sockets.upper.SocketSet.finish_egress_poll tcp udp start.sockets = ok (swept, set) →
    ready start → ready { start with sockets := set }

end StackGlue.Poll
