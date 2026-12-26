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
theorem PublicCall.setIpAddrs_limit {cidrs : Slice fictionet_layer_ip.given.GivenCidr} {answer : Bool} {next : p.Iface}
    (ran : iface.InterfaceOf.give_ip_addrs before.ifaceState cidrs = ok (answer, next)) :
    next.stack.link.receive_limit = before.ifaceState.stack.link.receive_limit := by
  rcases set_ip_addrs_made ran with ⟨-, -, same⟩ | ⟨addrs, v4, n4, v6, n6, routing, mid, -, -, -, -, taken, same⟩
  · rw [same]
  rcases taken with ⟨-, rfl, rfl⟩ | ⟨-, configured⟩
  · rw [same]; rfl
  · have kept := (interface_configure_unbounded configured).2
    rw [same]
    cases answer <;> exact kept

/-- `setRoutes` keeps the receive limit Link holds. -/
theorem PublicCall.setRoutes_limit {routes : Slice fictionet_layer_ip.given.GivenRoute} {answer : Bool} {next : p.Iface}
    (ran : iface.InterfaceOf.set_routes before.ifaceState routes = ok (answer, next)) :
    next.stack.link.receive_limit = before.ifaceState.stack.link.receive_limit :=
  congrArg (fun s : Stack p.R p.MB => s.link.receive_limit) (set_routes_frame ran).1

#print axioms PublicCall.setIpAddrs_limit
#print axioms PublicCall.setRoutes_limit

end StackGlue.Poll
