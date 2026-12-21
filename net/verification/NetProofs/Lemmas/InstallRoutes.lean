import FictionetStack

/-! # `install_routes` with no routes

`Stack::new` configures the stack with `Routing::NONE`. On the IP host
`Ip::new` makes (no static routes, empty next-hop caches) `install_routes`
then leaves the host as it is. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace NetInstallRoutes

theorem install_routes_none_id {R MB : Usize}
    (h : fictionet_layer_ip.Host (IpArena R MB)
      (Std.Array fictionet_layer_ip.Cidr4 4#usize)
      (Std.Array fictionet_layer_ip.Cidr6 4#usize)
      (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
      (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
      (Std.Array fictionet_layer_ip.reasm.Slot 4#usize)
      (Std.Array U8 R)
      (Std.Array fictionet_layer_ip.icmp.Message 4#usize)
      (Std.Array U8 MB) (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize))
    (hr4 : h.routes4_len = 0#usize) (hr6 : h.routes6_len = 0#usize)
    (hl4 : h.last4 = (0#u32, none)) (hl4u : h.last4_until = core.num.U64.MAX)
    (hl6 : h.last6 = (0#u128, 0#u128, none)) (hl6u : h.last6_until = core.num.U64.MAX) :
    install_routes h fictionet_layer_ip.given.Routing.NONE = ok h := by
  unfold install_routes
  simp only [fictionet_layer_ip.Host.clear_routes4, bind_ok]
  rw [install_routes_loop0]
  simp [fictionet_layer_ip.given.Routing.NONE, fictionet_layer_ip.Host.clear_routes6]
  rw [install_routes_loop1]
  simp
  cases h
  simp_all

end NetInstallRoutes
