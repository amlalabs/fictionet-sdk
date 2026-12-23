import StackProofs.Effect.Stack.LearnNeighbour4
import StackProofs.Top.Glue.PollPublicReachedSettingsNeighbourPolls
import StackProofs.Top.Glue.PollPublicInterfaceSettersNeighbourReads

/-! # The public neighbour call needs no premise at any state of an interface

`InterfaceStep` lists every public call that can change an interface's ARP
table. A sequence of them is the transitive closure, and each poll brings its
own sockets, device and time. After any sequence from `InterfaceOf.new`, on
Ethernet or bare IP, the table is ready for `learn_neighbour4`, which gives one
of the outcomes of `NeighbourLearned`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerArp LinkEffect

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- One public call on an interface. -/
inductive InterfaceStep (before : iface.InterfaceOf R MB) : iface.InterfaceOf R MB → Prop where
  | configure {after : iface.InterfaceOf R MB} {addressing applied}
      (ran : iface.InterfaceOf.configure before addressing = ok (applied, after)) : InterfaceStep before after
  /-- `learn_neighbour4`, the one setter that writes the table. -/
  | learn {U : Type} {above : Upper U} {u u' : U} {stack : Stack R MB} {address mac}
      (ran : Stack.learn_neighbour4 above before.stack u address mac = ok (stack, u')) :
      InterfaceStep before { before with stack }
  /-- Any call that leaves the table: the other setters, the groups, the reads. -/
  | untouched {after : iface.InterfaceOf R MB} (same : ArpCacheUnchanged before.stack.link after.stack.link) :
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

theorem InterfaceStep.keeps_neighbour_ready {before after : iface.InterfaceOf R MB} (step : InterfaceStep before after)
    (ready : IfaceNeighbourReady before) : IfaceNeighbourReady after := by
  cases step with
  | configure ran => exact iface_configure_neighbour ran ready
  | learn ran =>
    obtain ⟨_, _, _, learned, -, -, rfl⟩ := StackEffect.learn_neighbour4_ran ran
    exact NeighbourTableReady.learn ready learned
  | untouched same => exact NeighbourTableReady.unchanged ready same
  | @poll _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dev set _ _ ran =>
    exact poll_neighbour (start := ⟨before, dev, set⟩) ran ready
  | @poll_ingress_single _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dev set _ _ ran =>
    exact poll_ingress_single_neighbour (start := ⟨before, dev, set⟩) ran ready
  | @poll_egress _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dev set _ _ ran =>
    exact poll_egress_neighbour (start := ⟨before, dev, set⟩) ran ready
  | poll_maintenance ran => exact poll_maintenance_neighbour ran ready

/-- After any sequence of public calls on a new interface the ARP table is ready. -/
theorem interface_history_neighbour_ready {D : Type} {driver : device.Device D} {address sources ports}
    {dev dev' : D} {now : time.Instant} {start reached : iface.InterfaceOf R MB}
    (constructed : iface.InterfaceOf.new R MB driver address sources ports dev now = ok (some start, dev'))
    (history : Relation.ReflTransGen InterfaceStep start reached) : NeighbourTableReady reached.stack.link := by
  induction history with
  | refl => exact iface_new_neighbour constructed
  | tail _ step ih => exact step.keeps_neighbour_ready ih

/-- The public neighbour call then returns where the transports' `unblocked` does, with one of its
outcomes, and no premise on the table. -/
theorem interface_history_learn_neighbour4 {D : Type} {driver : device.Device D} {address sources ports}
    {dev dev' : D} {now : time.Instant} {start reached : iface.InterfaceOf R MB}
    (constructed : iface.InterfaceOf.new R MB driver address sources ports dev now = ok (some start, dev'))
    (history : Relation.ReflTransGen InterfaceStep start reached) (neighbour : U32) (mac : Std.Array U8 6#usize)
    {U : Type} {above : Upper U} {u u' : U} (heard : above.unblocked u = ok u') :
    ∃ link, (do let (stack, back) ← iface.InterfaceOf.stack_mut reached
                let (stack', told) ← Stack.learn_neighbour4 above stack u neighbour mac
                ok (back stack', told)) = ok ({ reached with stack := { reached.stack with
                  link := link, ip := { reached.stack.ip with deferred_at := core.num.U64.MAX, retry := none } } },
                  u') ∧
      NeighbourLearned reached.stack.link reached.stack.last_now neighbour mac link := by
  obtain ⟨link, ran, learned, _⟩ :=
    interface_learn_neighbour4 reached neighbour mac (interface_history_neighbour_ready constructed history) heard
  exact ⟨link, ran, learned⟩

#print axioms InterfaceStep.keeps_neighbour_ready
#print axioms interface_history_neighbour_ready
#print axioms interface_history_learn_neighbour4

end StackGlue.Poll
