import StackProofs.Top.Glue.PollPublicRun
import StackProofs.Top.Glue.ClockedSockets

/-! # The native calls of one standalone `poll_ingress_single`, in order

The state between two calls is the interface, the device and the sockets. Each
constructor of `IngressSingleCall.Ran` is the literal native call, with what it
wrote and everything it left. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

inductive IngressSingleCall where
  /-- `advance_time`, with the time it admitted, and the TCP table's clock set to the stack's. -/
  | clock (timestamp eff : time.Instant)
  /-- `routes_due`, on an interface marked as changed. -/
  | configure
  /-- `sync_sockets_slow`. -/
  | sync
  /-- `refresh_ipv4_bootstrap`, with its answer. -/
  | mark (active : Bool)
  /-- `drain_link_up`, when Link owes a record or its deadline has come. -/
  | notices
  /-- `pull_transports`, at the stack's clock. -/
  | transports
  /-- `sync6`, and whether it installed other addresses. -/
  | addresses (changed : Bool)
  /-- `Device.receive`. -/
  | receive (eff : time.Instant) (frame : Option (Slice U8))
  /-- `set_acquiring4`. -/
  | acquiring (active : Bool)
  /-- `deliver_frame`. -/
  | deliver (frame : Slice U8)
  /-- `Device.release`. -/
  | release
  /-- `finish_poll`, at the stack's clock, with its answer. -/
  | finish (changed : Bool)
  /-- The mark that a socket changed, written for the next poll to tell. -/
  | keep (changed : Bool)

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- The frame the device gave, if this is the call that took it. -/
def IngressSingleCall.received : IngressSingleCall → List (Slice U8)
  | .receive _ frame => frame.toList
  | _ => []

/-- The frame handed to Link, if this is the call that did it. -/
def IngressSingleCall.delivered : IngressSingleCall → List (Slice U8)
  | .deliver frame => [frame]
  | _ => []

/-- One native call, from the state before it to the state it returned. -/
inductive IngressSingleCall.Ran (driver : device.Device D) (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) : IngressSingleCall → State → State → Prop
  | clock {s : State} {timestamp eff : time.Instant} {next : iface.InterfaceOf R MB}
      (run : iface.InterfaceOf.advance_time s.ifaceState timestamp = ok (eff, next)) :
      Ran driver tcp udp (.clock timestamp eff) s
        { s with ifaceState := next, sockets := clockedSockets s.sockets next.stack.last_now }
  | configure {s : State} {next : iface.InterfaceOf R MB} (marked : s.ifaceState.changed = true)
      (run : iface.InterfaceOf.routes_due s.ifaceState = ok next) :
      Ran driver tcp udp .configure s { s with ifaceState := next }
  | sync {s : State} {next : Socks}
      (run : iface.InterfaceOf.sync_sockets_slow tcp udp s.ifaceState s.sockets = ok next) :
      Ran driver tcp udp .sync s { s with sockets := next }
  | mark {s : State} {active : Bool} {next : Socks}
      (run : sockets.upper.SocketSet.refresh_ipv4_bootstrap tcp udp s.sockets = ok (active, next)) :
      Ran driver tcp udp (.mark active) s { s with sockets := next }
  | notices {s : State} {stack : Stack R MB} {next : Socks}
      (due : (s.ifaceState.stack.link.owed_up_len > 0#usize ||
        s.ifaceState.stack.last_now ≥ s.ifaceState.stack.link_due) = true)
      (run : Stack.drain_link_up (sockets.SocketSet.Insts.Fictionet_stackUpper tcp udp) s.ifaceState.stack
        s.sockets = ok (stack, next)) :
      Ran driver tcp udp .notices s { s with ifaceState := { s.ifaceState with stack }, sockets := next }
  | transports {s : State} {next : Socks}
      (run : sockets.upper.SocketSet.pull_transports tcp udp s.sockets s.ifaceState.stack.last_now = ok next) :
      Ran driver tcp udp .transports s { s with sockets := next }
  | addresses {s : State} {changed : Bool} {stack : Stack R MB}
      (run : Stack.sync6 s.ifaceState.stack = ok (changed, stack)) :
      Ran driver tcp udp (.addresses changed) s { s with ifaceState := { s.ifaceState with stack } }
  | receive {s : State} {eff : time.Instant} {frame : Option (Slice U8)} {next : D}
      (run : driver.receive s.dev eff = ok (frame, next)) :
      Ran driver tcp udp (.receive eff frame) s { s with dev := next }
  | acquiring {s : State} {active : Bool} {stack : Stack R MB}
      (run : Stack.set_acquiring4 s.ifaceState.stack active = ok stack) :
      Ran driver tcp udp (.acquiring active) s { s with ifaceState := { s.ifaceState with stack } }
  | deliver {s : State} {frame : Slice U8} {stack : Stack R MB} {next : Socks}
      (run : Stack.deliver_frame (sockets.SocketSet.Insts.Fictionet_stackUpper tcp udp) s.ifaceState.stack
        s.sockets frame = ok (stack, next)) :
      Ran driver tcp udp (.deliver frame) s { s with ifaceState := { s.ifaceState with stack }, sockets := next }
  | release {s : State} {next : D} (run : driver.release s.dev = ok next) :
      Ran driver tcp udp .release s { s with dev := next }
  | finish {s : State} {changed : Bool} {next : Socks}
      (run : sockets.upper.SocketSet.finish_poll tcp udp s.sockets s.ifaceState.stack.last_now =
        ok (changed, next)) :
      Ran driver tcp udp (.finish changed) s { s with sockets := next }
  | keep {s : State} {changed : Bool} :
      Ran driver tcp udp (.keep changed) s { s with sockets := { s.sockets with arrived_changed := changed } }

/-- Native calls one after the other, each from the state the one before returned. -/
inductive IngressSingleCalls (driver : device.Device D) (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) : State → List IngressSingleCall → State → Prop
  | done (s : State) : IngressSingleCalls driver tcp udp s [] s
  | call {a b c : State} {call : IngressSingleCall} {calls : List IngressSingleCall}
      (ran : call.Ran driver tcp udp a b) (rest : IngressSingleCalls driver tcp udp b calls c) :
      IngressSingleCalls driver tcp udp a (call :: calls) c

variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

theorem IngressSingleCall.Ran.calls {a b : State} {call : IngressSingleCall} (ran : call.Ran driver tcp udp a b) :
    IngressSingleCalls driver tcp udp a [call] b := .call ran (.done b)

theorem IngressSingleCalls.append {a b c : State} {first second : List IngressSingleCall}
    (left : IngressSingleCalls driver tcp udp a first b) (right : IngressSingleCalls driver tcp udp b second c) :
    IngressSingleCalls driver tcp udp a (first ++ second) c := by
  induction left with
  | done => exact right
  | call ran _ next => exact .call ran (next right)

#print axioms IngressSingleCalls.append

end StackGlue.Poll
