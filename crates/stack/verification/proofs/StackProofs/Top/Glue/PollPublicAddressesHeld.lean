import StackProofs.Top.Glue.PollNetStartInterface
import StackProofs.Top.Glue.PollAddressesHeld
import StackProofs.Top.Glue.PollNetTraceStart
import StackProofs.Top.Glue.PollPublicClockContextObservationsContext
import StackProofs.Top.Glue.PollPublicContextKept

/-! # Every public call keeps the addresses ones a host may hold

`AddressesHeld` holds of a new interface, and every public call keeps it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip

set_option autoImplicit false

namespace StackGlue.Poll

theorem AddressesHeld.start {p : PublicProfile} {state : p.State} (start : PublicNetStart p state) :
    AddressesHeld state.ifaceState.cx :=
  (congrArg (·.cx) start.iface : state.ifaceState.cx = start.fresh.cx) ▸ .new start.ifaceNew

theorem AddressesHeld.step {p : PublicProfile} {before after : p.State} (held : AddressesHeld before.ifaceState.cx)
    (call : PublicCall p before after) : AddressesHeld after.ifaceState.cx := by
  have kept := call.context_kept
  cases call with
  | setIpAddrs _ _ _ _ ran =>
    obtain ⟨_, gives, context⟩ := set_ip_addrs_context ran
    exact (congrArg AddressesHeld context).mpr (held.set_ip_addrs gives)
  | setRoutes _ _ _ ran => exact held.set_routes ran
  | _ =>
    exact held.of_same (congrArg (·.addressing) kept) (congrArg (·.given_addrs) kept)
      (congrArg (·.given_routes) kept)

#print axioms AddressesHeld.start
#print axioms AddressesHeld.step

end StackGlue.Poll
