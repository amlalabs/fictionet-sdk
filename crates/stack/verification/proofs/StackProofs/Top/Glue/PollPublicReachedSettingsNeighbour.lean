import StackProofs.Effect.InterfaceSettings
import StackProofs.Effect.Stack.LearnNeighbour4
import IpLayer.Effect.Ip.Unblocked
import StackProofs.Top.Glue.PollPublicStackStep
import LinkLayer.Top.Learn

/-! # The public neighbour call needs no premise at any state of an interface

`InterfaceStep` lists the public calls on an interface but `set_ip_addrs`. A sequence of them is
the transitive closure, and each poll brings its own sockets, device and time.
After any sequence from `InterfaceOf.new`, on Ethernet or bare IP,
`learn_neighbour4` returns and does what `LinkLearn.Learned` says. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open LinkLayerTop

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

/-- One public call on an interface but `set_ip_addrs`, which configures and then tells the sockets. -/
inductive InterfaceStep (before : ifaceOn! lm im) : ifaceOn! lm im → Prop where
  /-- A call that goes to the stack. -/
  | stack {stack : stackOn! lm im} (call : StackStep before.stack stack) : InterfaceStep before { before with stack }
  /-- Any other call that leaves the link: the reads. -/
  | untouched {after : ifaceOn! lm im} (same : after.stack.link = before.stack.link) :
      InterfaceStep before after
  | poll {D TM UM TE UE B G C O U P Rows Addr : Type} {driver : device.Device D}
      {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
      {timestamp : fictionet_core.Time} {dev : D} {set : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
      {answer : iface.PollResult} {out : EgressState lm im D TM UM TE UE B G C O U P Rows Addr}
      (ran : iface.InterfaceOf.poll lm.mem im.mem driver tcp udp before timestamp dev set = ok (answer, out.toTuple)) :
      InterfaceStep before out.ifaceState
  | poll_ingress_single {D TM UM TE UE B G C O U P Rows Addr : Type} {driver : device.Device D}
      {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
      {timestamp : fictionet_core.Time} {dev : D} {set : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
      {answer : iface.PollIngressSingleResult} {out : EgressState lm im D TM UM TE UE B G C O U P Rows Addr}
      (ran : iface.ingress.InterfaceOf.poll_ingress_single lm.mem im.mem driver tcp udp before timestamp dev set =
        ok (answer, out.toTuple)) : InterfaceStep before out.ifaceState
  | poll_egress {D TM UM TE UE B G C O U P Rows Addr : Type} {driver : device.Device D}
      {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
      {timestamp : fictionet_core.Time} {dev : D} {set : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
      {answer : iface.PollResult} {out : EgressState lm im D TM UM TE UE B G C O U P Rows Addr}
      (ran : iface.egress.InterfaceOf.poll_egress lm.mem im.mem driver tcp udp before timestamp dev set =
        ok (answer, out.toTuple)) : InterfaceStep before out.ifaceState

theorem InterfaceStep.keeps_link {P : lm.State → Prop} (K : LinkKeepsAll P) {before after : ifaceOn! lm im}
    (step : InterfaceStep before after) (ready : P before.stack.link) : P after.stack.link := by
  cases step with
  | stack call => exact call.keeps_link K ready
  | untouched same => rw [same]; exact ready
  | @poll _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dev set _ _ ran =>
    exact poll_keeps_link K (start := ⟨before, dev, set⟩) ran ready
  | @poll_ingress_single _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dev set _ _ ran =>
    exact poll_ingress_single_keeps_link K (start := ⟨before, dev, set⟩) ran ready
  | @poll_egress _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dev set _ _ ran =>
    exact poll_egress_keeps_link K (start := ⟨before, dev, set⟩) ran ready

#print axioms InterfaceStep.keeps_link
end StackGlue.Poll
