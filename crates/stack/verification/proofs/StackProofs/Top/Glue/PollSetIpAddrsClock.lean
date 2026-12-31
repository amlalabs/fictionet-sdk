import StackProofs.Effect.Iface.ConfigureClock
import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Top.Glue.PollNativeGivenSetters
import StackProofs.Top.Glue.PollNativePublicConfigure
import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollPublicConfigureReachedFields
import StackProofs.Top.Glue.PollPublicPollEquations
import StackProofs.Top.Glue.PollPublicPollJoinPullPhaseNative

/-! # Setting addresses leaves the clocks of the interface and its stack -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- Taking the list leaves the interface's clock. -/
theorem give_ip_addrs_now {im : IpMemory} {before given : ifaceOn! lm im} {cidrs : Slice fictionet_core.addresses.Cidr}
    {answer : Bool}
    (gives : iface.InterfaceOf.give_ip_addrs lm.mem im.mem before cidrs = ok (answer, given)) : given.now = before.now := by
  rcases set_ip_addrs_run gives with
    ⟨-, rfl⟩ | ⟨-, _, configured⟩ | ⟨-, _, _, _, configured, rfl, -⟩ | ⟨-, -, _, rfl, -⟩
  · rfl
  · exact StackEffect.iface_configure_keeps_now configured
  · exact (StackEffect.iface_configure_keeps_now configured :)
  · rfl

/-- **`set_ip_addrs`** leaves the interface's clock. -/
theorem set_ip_addrs_now {im : IpMemory} {TM UM TE UE B G C O U P Rows Addr : Type}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {before after : ifaceOn! lm im} {cidrs : Slice fictionet_core.addresses.Cidr} {answer : Bool}
    {ss told : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (ran : iface.InterfaceOf.set_ip_addrs lm.mem im.mem tcp udp before cidrs ss = ok (answer, after, told)) : after.now = before.now := by
  obtain ⟨given, gives, tells⟩ := StackEffect.set_ip_addrs_ran ran
  have heard : after.now = given.now := by
    rcases tells with ⟨-, rfl, -⟩ | ⟨-, tells⟩
    · rfl
    · obtain ⟨_, _, -, pull⟩ := tell_ip_addrs_ran tells
      obtain ⟨_, _, _, _, _, calls⟩ := pull_phase_calls pull
      rw [calls.returned]
  exact heard.trans (give_ip_addrs_now gives)

/-- Taking the list leaves the stack's. -/
theorem PublicReached.give_ip_addrs_clock {p : PublicProfile} {before : p.State} {m : PublicModel p}
    (reached : PublicReached p before m) {cidrs : Slice fictionet_core.addresses.Cidr} {answer : Bool} {given : p.Iface}
    (ran : iface.InterfaceOf.give_ip_addrs p.link.mem p.ip.mem before.ifaceState cidrs = ok (answer, given)) :
    given.stack.last_now = before.ifaceState.stack.last_now := by
  rcases set_ip_addrs_made ran with
    ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨_, rfl, rfl⟩ | ⟨_, configured⟩, rfl⟩
  · rfl
  · rfl
  · have ready := reached.lower.ready
    have fields := (native_interface_configure_of_run configured).reached_fields ready
      ⟨reached.lower.maxTime, reached.lower.timeRead, ready.linkDue⟩ reached.lower.installed
    rw [← fields.clock]
    split <;> rfl

#print axioms give_ip_addrs_now
#print axioms set_ip_addrs_now
#print axioms PublicReached.give_ip_addrs_clock

end StackGlue.Poll
