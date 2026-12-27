import StackProofs.Acceptance.WholeStack

/-! # A route refused for no reason

`refused_router_refuted`: a host that refuses the one route the program gives, by an address a router can have, is refused.
`no_routers` and `routers` have the addresses at both sides of each bound. A default route by an address of the host's own, or
by 0.0.0.0, has no reason to be refused. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

theorem refused_router_refuted {s : Settings} {g : Program} {r more : Records} {step : Step}
    {route : fictionet_layer_ip.given.GivenRoute} (call : step.call = .routes [route] false)
    (router : ¬ NotForRouters route.via_router) : ¬ SettingsAsked s g r step more := fun asked => by
  rcases asked.noRoutes _ call with many | ⟨_, mem, no⟩
  · exact absurd many (by simp)
  · exact router (List.mem_singleton.mp mem ▸ no)

/-- An IPv4 address by its first octet, the other three all `rest`. -/
def gateway4 (first rest : U8) : addresses.Address := .V4 (Array.make 4#usize [first, rest, rest, rest])

/-- An IPv6 address by its first and last octets, zeros between. -/
def gateway6 (first last : U8) : addresses.Address :=
  .V6 (Array.make 16#usize [first, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, last])

theorem no_routers : ∀ a ∈ [gateway4 127#u8 0#u8, gateway4 127#u8 255#u8, gateway4 224#u8 0#u8, gateway4 239#u8 255#u8,
    gateway6 0#u8 0#u8, gateway6 0#u8 1#u8, gateway6 255#u8 0#u8, gateway6 255#u8 255#u8], NotForRouters a := by
  unfold NotForRouters
  decide +kernel

theorem routers : ∀ a ∈ [gateway4 0#u8 0#u8, gateway4 126#u8 255#u8, gateway4 128#u8 0#u8, gateway4 223#u8 255#u8,
    gateway4 240#u8 0#u8, gateway6 0#u8 2#u8, gateway6 254#u8 255#u8], ¬ NotForRouters a := by
  unfold NotForRouters
  decide +kernel

end StackAccept
