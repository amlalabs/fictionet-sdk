import FictionetStack.Groups.Stack_receive_limit
import StackProofs.Acceptance.PublicProfile
import StackProofs.Top.Glue.PollNativeGivenSetters
import StackProofs.Top.Glue.PollNetTraceReceiveLimitConfigureInterface
import StackProofs.Top.Glue.PollEgressState

/-! # The receive limit after the address and route setters

`set_ip_addrs` refuses with the interface as it was, or is one `configure`, which keeps the limit.
`set_routes` keeps the stack. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before : p.State}

/-- `setIpAddrs` keeps the receive limit Link holds. -/
theorem PublicCall.setIpAddrs_limit {cidrs : Slice fictionet_core.addresses.Cidr} {answer : Bool} {next : p.Iface}
    (ran : iface.InterfaceOf.give_ip_addrs p.link.mem p.ip.mem before.ifaceState cidrs = ok (answer, next)) :
    Stack.receive_limit p.link.mem p.ip.mem next.stack = Stack.receive_limit p.link.mem p.ip.mem before.ifaceState.stack := by
  rcases set_ip_addrs_made ran with ⟨-, -, same⟩ | ⟨addrs, v4, n4, v6, n6, routing, mid, -, -, -, -, taken, same⟩
  · rw [same]
  rcases taken with ⟨-, rfl, rfl⟩ | ⟨-, configured⟩
  · rw [same]; rfl
  · have kept := congrArg ok (interface_configure_unlimited configured).2
    rw [same]
    cases answer <;> exact kept

/-- `setRoutes` keeps the receive limit Link holds. -/
theorem PublicCall.setRoutes_limit {routes : Slice fictionet_layer_ip.given.GivenRoute} {answer : Bool} {next : p.Iface}
    (ran : iface.InterfaceOf.set_routes p.link.mem p.ip.mem before.ifaceState routes = ok (answer, next)) :
    Stack.receive_limit p.link.mem p.ip.mem next.stack = Stack.receive_limit p.link.mem p.ip.mem before.ifaceState.stack :=
  congrArg (fun s : stackOn! p.link p.ip => Stack.receive_limit p.link.mem p.ip.mem s) (set_routes_frame ran).1

end StackGlue.Poll
