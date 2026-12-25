import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingGuardedRoundReceipt

/-! # The native egress round and the pull before a resume, while cold wildcards wait

Both theorems start from the literal native call, the whole-stack condition at
the state it was called on, and the resolving history at its sockets. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpSockets" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- The whole-stack condition across each native call of a scheduler round. The
turn gives its own path. `pull` may use the history at the sockets the pull was
called on. What the pull does to that history is proved, not assumed. -/
structure ColdWildcardResolvingGuardedNativeLaws
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp : Bool) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (ready : State → Prop) : Prop where
  clock : ∀ {start : State} {tick : U64},
    Stack.impl.last_now start.ifaceState.stack = ok tick →
    ready start →
    ready { start with sockets := { start.sockets with tcp := { start.sockets.tcp with now := tick } } }
  lowerStep : ∀ {base : iface.InterfaceOf R MB} {before after : Stack R MB}
    {dev dev' : D} {set : Sockets} {went : iface.Went},
    iface.egress.InterfaceOf.lower_step driver before now dev = ok (went, after, dev') →
    ready ⟨{ base with stack := before }, dev, set⟩ →
    ready ⟨{ base with stack := after }, dev', set⟩
  /-- The reassemblies past their deadline end when the device refuses a frame of the drain. -/
  expire : ∀ {start : State} {ip : StackEffect.StackIp R MB},
    fictionet_layer_ip.Ip.expire (StackEffect.Tx.ipMem R MB) start.ifaceState.stack.ip start.ifaceState.stack.last_now = ok ip →
    ready start → ready (start.withIp ip)
  turn : ∀ {start : State} {s' : iface.InterfaceOf R MB} {dev' : D}
    {set' : Sockets} {tcpDue udpMay changed marked : Bool} {went : iface.Went}
    {history : ColdWildcardResolvingHistory},
    iface.egress.InterfaceOf.turn isIp driver tcp udp start.ifaceState now start.dev
      start.sockets (tcpDue, udpMay) changed = ok (went, s', dev', set', marked) →
    ready start → history.At udp c₀ facts₀ n start.sockets →
    ∃ final, ColdWildcardResolvingGuardedPath driver now tcp udp isIp c₀ facts₀ n ready start history
      ⟨s', dev', set'⟩ final
  pull : ∀ {start : State} {after : UdpSockets} {tick : U64} {history : ColdWildcardResolvingHistory} {handed : Bool},
    Stack.impl.last_now start.ifaceState.stack = ok tick →
    sockets.udp.UdpSockets.pull_all udp start.sockets.udp tick = ok (handed, after) →
    ready start → history.At udp c₀ facts₀ n start.sockets →
    ready { start with sockets := { start.sockets with udp := after } }
  textWaits : TextWaitsKept tcp ready
  finish : ∀ {start : State} {set : Sockets} {swept : Bool},
    sockets.upper.SocketSet.finish_egress_poll tcp udp start.sockets = ok (swept, set) →
    ready start → ready { start with sockets := set }

variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp udpEmpty tcpIdle : Bool}
variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
variable {ready : EgressState R MB D TM UM TE UE B G C O U P Rows Addr → Prop}

end StackGlue.Poll
