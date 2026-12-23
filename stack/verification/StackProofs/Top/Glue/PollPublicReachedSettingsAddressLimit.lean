import StackProofs.Effect.SetLoopback
import StackProofs.Effect.SetReassemblyTimeout
import StackProofs.Top.Glue.PollPublicReachedSettingsIpPolls
import StackProofs.Top.Glue.PollPublicReachedSettingsAddressLimitKeep
import StackProofs.Top.Glue.PollPublicReachedSettingsAddressLimitConfigure
import StackProofs.Top.Glue.PollPublicReachedSettingsAddressLimitGroups

/-! # IP has room for four addresses of each family at any state of an interface

`InterfaceIpStep` lists the public calls that can change IP. After any sequence
of them from `InterfaceOf.new` both limits are the constructor's 4, so an
accepted configuration installs the first four IPv4 addresses asked for. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- One public call on an interface. -/
inductive InterfaceIpStep (before : iface.InterfaceOf R MB) : iface.InterfaceOf R MB → Prop where
  | configure {after : iface.InterfaceOf R MB} {addressing applied}
      (ran : iface.InterfaceOf.configure before addressing = ok (applied, after)) : InterfaceIpStep before after
  | join_group4 {stack : Stack R MB} {group answer}
      (ran : Stack.join_group4 before.stack group = ok (answer, stack)) : InterfaceIpStep before { before with stack }
  | leave_group4 {stack : Stack R MB} {group answer}
      (ran : Stack.leave_group4 before.stack group = ok (answer, stack)) : InterfaceIpStep before { before with stack }
  | join_group6 {stack : Stack R MB} {group answer}
      (ran : Stack.join_group6 before.stack group = ok (answer, stack)) : InterfaceIpStep before { before with stack }
  | leave_group6 {stack : Stack R MB} {group answer}
      (ran : Stack.leave_group6 before.stack group = ok (answer, stack)) : InterfaceIpStep before { before with stack }
  | set_any_ip {stack : Stack R MB} {any_ip : Bool}
      (ran : Stack.set_any_ip before.stack any_ip = ok stack) : InterfaceIpStep before { before with stack }
  | set_loopback {stack : Stack R MB} {loopback : Bool}
      (ran : Stack.set_loopback before.stack loopback = ok stack) : InterfaceIpStep before { before with stack }
  | set_reassembly_timeout {stack : Stack R MB} {timeout : time.Duration} {answer : Bool}
      (ran : Stack.set_reassembly_timeout before.stack timeout = ok (answer, stack)) :
      InterfaceIpStep before { before with stack }
  /-- Any call that leaves IP: the link's setters, `set_addressing`, the reads. -/
  | other {after : iface.InterfaceOf R MB} (same : after.stack.ip = before.stack.ip) : InterfaceIpStep before after
  | poll {D TM UM TE UE B G C O U P Rows Addr : Type} {driver : device.Device D}
      {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
      {timestamp : time.Instant} {dev : D} {set : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
      {answer : iface.PollResult} {out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
      (ran : iface.InterfaceOf.poll driver tcp udp before timestamp dev set = ok (answer, out.toTuple)) :
      InterfaceIpStep before out.ifaceState
  | poll_ingress_single {D TM UM TE UE B G C O U P Rows Addr : Type} {driver : device.Device D}
      {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
      {timestamp : time.Instant} {dev : D} {set : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
      {answer : iface.PollIngressSingleResult} {out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
      (ran : iface.ingress.InterfaceOf.poll_ingress_single driver tcp udp before timestamp dev set =
        ok (answer, out.toTuple)) : InterfaceIpStep before out.ifaceState
  | poll_egress {D TM UM TE UE B G C O U P Rows Addr : Type} {driver : device.Device D}
      {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
      {timestamp : time.Instant} {dev : D} {set : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
      {answer : iface.PollResult} {out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
      (ran : iface.egress.InterfaceOf.poll_egress driver tcp udp before timestamp dev set =
        ok (answer, out.toTuple)) : InterfaceIpStep before out.ifaceState
  | poll_maintenance {TM UM TE UE B G C O U P Rows Addr : Type}
      {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
      {after : iface.InterfaceOf R MB} {timestamp : time.Instant}
      {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
      (ran : iface.InterfaceOf.poll_maintenance tcp udp before timestamp set = ok (after, set')) :
      InterfaceIpStep before after

theorem InterfaceIpStep.keeps_address_limits {before after : iface.InterfaceOf R MB}
    (step : InterfaceIpStep before after) :
    after.stack.ip.host.address_limits = before.stack.ip.host.address_limits := by
  have keep := addressLimitsKeeper (R := R) (MB := MB) before.stack.ip.host.address_limits
  have configure : ConfigureKeepsIp R MB (AddressLimits before.stack.ip.host.address_limits) :=
    fun _ _ _ _ _ _ _ _ ran held => (stack_configure_keeps_address_limits ran).trans held
  cases step with
  | configure ran => exact configure.interface ran rfl
  | join_group4 ran => exact stack_join_group4_keeps_address_limits ran
  | leave_group4 ran => exact stack_leave_group4_keeps_address_limits ran
  | join_group6 ran => exact stack_join_group6_keeps_address_limits ran
  | leave_group6 ran => exact stack_leave_group6_keeps_address_limits ran
  | set_any_ip ran => exact stack_set_any_ip_keeps_address_limits ran
  | set_loopback ran =>
    rw [StackEffect.set_loopback_eq] at ran
    cases Library.ok_inj ran; rfl
  | set_reassembly_timeout ran =>
    rcases StackEffect.set_reassembly_timeout_cases ran with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  | other same => rw [same]
  | @poll _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dev set _ _ ran =>
    exact poll_keeps_ip_property keep configure (start := ⟨before, dev, set⟩) ran rfl
  | @poll_ingress_single _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dev set _ _ ran =>
    exact poll_ingress_single_keeps_ip_property keep configure (start := ⟨before, dev, set⟩) ran rfl
  | @poll_egress _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dev set _ _ ran =>
    exact poll_egress_keeps_ip_property keep configure (start := ⟨before, dev, set⟩) ran rfl
  | poll_maintenance ran => exact poll_maintenance_keeps_ip_property keep configure ran rfl

/-- After any sequence of public calls on a new interface IP has room for four
addresses of each family. -/
theorem interface_history_address_limits {D : Type} {driver : device.Device D} {address sources ports}
    {dev dev' : D} {now : time.Instant} {start reached : iface.InterfaceOf R MB}
    (constructed : iface.InterfaceOf.new R MB driver address sources ports dev now = ok (some start, dev'))
    (history : Relation.ReflTransGen InterfaceIpStep start reached) :
    reached.stack.ip.host.address_limits = (4#usize, 4#usize) := by
  induction history with
  | refl => exact iface_new_address_limits constructed
  | tail _ step ih => exact step.keeps_address_limits.trans ih

/-- `room4` of the reached state, the number of requested IPv4 addresses an
accepted configuration installs, is 4. -/
theorem interface_history_room4 {D : Type} {driver : device.Device D} {address sources ports}
    {dev dev' : D} {now : time.Instant} {start reached : iface.InterfaceOf R MB}
    (constructed : iface.InterfaceOf.new R MB driver address sources ports dev now = ok (some start, dev'))
    (history : Relation.ReflTransGen InterfaceIpStep start reached) :
    min 4 reached.stack.ip.host.address_limits.1.val = 4 := by
  rw [interface_history_address_limits constructed history]
  rfl

#print axioms InterfaceIpStep.keeps_address_limits
#print axioms interface_history_address_limits
#print axioms interface_history_room4

end StackGlue.Poll
