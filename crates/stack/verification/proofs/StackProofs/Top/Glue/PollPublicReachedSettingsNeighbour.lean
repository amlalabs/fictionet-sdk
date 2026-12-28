import StackProofs.Effect.InterfaceSettings
import StackProofs.Effect.Stack.LearnNeighbour4
import IpLayer.Effect.Ip.Unblocked
import StackProofs.Top.Glue.PollPublicStackStep
import LinkLayer.Top.Learn

/-! # The public neighbour call needs no premise at any state of an interface

`InterfaceStep` lists the public calls on an interface. A sequence of them is
the transitive closure, and each poll brings its own sockets, device and time.
After any sequence from `InterfaceOf.new`, on Ethernet or bare IP,
`learn_neighbour4` returns and does what `LinkLearn.Learned` says. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- One public call on an interface. -/
inductive InterfaceStep (before : iface.InterfaceOf R MB) : iface.InterfaceOf R MB → Prop where
  | configure {after : iface.InterfaceOf R MB} {addressing applied}
      (ran : iface.InterfaceOf.configure before addressing = ok (applied, after)) : InterfaceStep before after
  /-- A call that goes to the stack. -/
  | stack {stack : Stack R MB} (call : StackStep before.stack stack) : InterfaceStep before { before with stack }
  /-- Any other call that leaves the link: the reads. -/
  | untouched {after : iface.InterfaceOf R MB} (same : after.stack.link = before.stack.link) :
      InterfaceStep before after
  | poll {D TM UM TE UE B G C O U P Rows Addr : Type} {driver : device.Device D}
      {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
      {timestamp : time.Instant} {dev : D} {set : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
      {answer : iface.PollResult} {out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
      (ran : iface.InterfaceOf.poll driver tcp udp before timestamp dev set = ok (answer, out.toTuple)) :
      InterfaceStep before out.ifaceState
  | poll_ingress_single {D TM UM TE UE B G C O U P Rows Addr : Type} {driver : device.Device D}
      {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
      {timestamp : time.Instant} {dev : D} {set : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
      {answer : iface.PollIngressSingleResult} {out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
      (ran : iface.ingress.InterfaceOf.poll_ingress_single driver tcp udp before timestamp dev set =
        ok (answer, out.toTuple)) : InterfaceStep before out.ifaceState
  | poll_egress {D TM UM TE UE B G C O U P Rows Addr : Type} {driver : device.Device D}
      {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
      {timestamp : time.Instant} {dev : D} {set : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
      {answer : iface.PollResult} {out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
      (ran : iface.egress.InterfaceOf.poll_egress driver tcp udp before timestamp dev set =
        ok (answer, out.toTuple)) : InterfaceStep before out.ifaceState
  | poll_maintenance {TM UM TE UE B G C O U P Rows Addr : Type}
      {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
      {after : iface.InterfaceOf R MB} {timestamp : time.Instant}
      {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
      (ran : iface.InterfaceOf.poll_maintenance tcp udp before timestamp set = ok (after, set')) :
      InterfaceStep before after

theorem InterfaceStep.keeps_linkCalled {before after : iface.InterfaceOf R MB} (step : InterfaceStep before after)
    (ready : IfaceLinkCalled before) : IfaceLinkCalled after := by
  cases step with
  | configure ran => exact iface_configure_linkCalled ran ready
  | stack call => exact call.keeps_linkCalled ready
  | untouched same => unfold IfaceLinkCalled; rw [same]; exact ready
  | @poll _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dev set _ _ ran =>
    exact poll_linkCalled (start := ⟨before, dev, set⟩) ran ready
  | @poll_ingress_single _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dev set _ _ ran =>
    exact poll_ingress_single_linkCalled (start := ⟨before, dev, set⟩) ran ready
  | @poll_egress _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dev set _ _ ran =>
    exact poll_egress_linkCalled (start := ⟨before, dev, set⟩) ran ready
  | poll_maintenance ran => exact poll_maintenance_linkCalled ran ready

/-- Any sequence of public calls on a new interface is a sequence of calls on its link. -/
theorem interface_history_linkCalled {D : Type} {driver : device.Device D} {address sources ports ipv4Ids}
    {dev dev' : D} {now : time.Instant} {start reached : iface.InterfaceOf R MB}
    (constructed : iface.InterfaceOf.new R MB driver address sources ports ipv4Ids dev now = ok (some start, dev'))
    (history : Relation.ReflTransGen InterfaceStep start reached) : LinkCalled .DEFAULT False reached.stack.link := by
  induction history with
  | refl => exact iface_new_linkCalled constructed
  | tail _ step ih => exact step.keeps_linkCalled ih

/-- The public neighbour call then returns where the transports' `unblocked` does, and does what `Learned` says at
the stack's clock. IP's deferral is cleared, and the transports are told that they may send. -/
theorem interface_history_learn_neighbour4 {D : Type} {driver : device.Device D} {address sources ports ipv4Ids}
    {dev dev' : D} {now : time.Instant} {start reached : iface.InterfaceOf R MB}
    (constructed : iface.InterfaceOf.new R MB driver address sources ports ipv4Ids dev now = ok (some start, dev'))
    (history : Relation.ReflTransGen InterfaceStep start reached) (neighbour : U32) (mac : Std.Array U8 6#usize)
    {TM UM TE UE B G C O U P Rows Addr : Type} {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {ss told : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (heard : (sockets.SocketSet.Insts.Fictionet_stackUpper tcp udp).unblocked ss = ok told) :
    ∃ link, iface.settings.InterfaceOf.learn_neighbour4 tcp udp reached ss neighbour mac =
        ok ({ reached with stack := { reached.stack with
          link := link, link_due := if link.due < link.arp_due then link.due else link.arp_due
          ip := { reached.stack.ip with deferred_at := core.num.U64.MAX, retry := none } } }, told) ∧
      LinkLearn.Learned reached.stack.link reached.stack.last_now neighbour mac link := by
  obtain ⟨_, link, ran, learned⟩ :=
    (interface_history_linkCalled constructed history).learned reached.stack.last_now neighbour mac
  exact ⟨link, StackEffect.interface_learn_neighbour4_iff.mpr ⟨_, StackEffect.learn_neighbour4_of (s := reached.stack) ran
    (IpEffect.ip_unblocked_effect (StackEffect.stackMem R MB) reached.stack.ip) heard, rfl⟩, learned⟩

#print axioms InterfaceStep.keeps_linkCalled
#print axioms interface_history_linkCalled
#print axioms interface_history_learn_neighbour4

end StackGlue.Poll
