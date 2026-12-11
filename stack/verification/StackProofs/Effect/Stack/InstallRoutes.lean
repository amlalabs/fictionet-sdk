import FictionetStack

/-! # `install_routes` with no static route

`install_routes` clears IP's static routes and installs `routing`'s. With
no route to install it only clears the two route tables and their next-hop
caches, so on a host whose tables are empty and caches clear it changes
nothing. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {R MB : Usize}

/-- With no static route, `install_routes` leaves a host with empty route
tables and clear next-hop caches as it is. -/
theorem install_routes_empty_id
    (h : fictionet_layer_ip.Host (IpArena R MB)
      (Std.Array fictionet_layer_ip.Cidr4 4#usize)
      (Std.Array fictionet_layer_ip.Cidr6 4#usize)
      (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
      (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
      (Std.Array fictionet_layer_ip.reasm.Slot 4#usize)
      (Std.Array U8 R)
      (Std.Array fictionet_layer_ip.icmp.Message 2#usize)
      (Std.Array U8 MB) (Std.Array fictionet_layer_ip.PathMtu4 61#usize)
      (Std.Array fictionet_layer_ip.Pmtu6 61#usize))
    (routing : Routing)
    (none4 : routing.routes4_len = 0#usize) (none6 : routing.routes6_len = 0#usize)
    (hr4 : h.routes4_len = 0#usize) (hr6 : h.routes6_len = 0#usize)
    (hl4 : h.last4 = (0#u32, none)) (hl4u : h.last4_until = core.num.U64.MAX)
    (hl6 : h.last6 = (0#u128, 0#u128, none)) (hl6u : h.last6_until = core.num.U64.MAX) :
    install_routes h routing = ok h := by
  unfold install_routes
  simp only [fictionet_layer_ip.Host.clear_routes4, bind_ok]
  rw [install_routes_loop0]
  simp [none4, fictionet_layer_ip.Host.clear_routes6]
  rw [install_routes_loop1]
  simp [none6]
  cases h
  simp_all

/-- What `install_routes` answered, with no static route, on a host with
empty route tables and clear next-hop caches: the host as it was. -/
theorem install_routes_empty_out
    {h h' : fictionet_layer_ip.Host (IpArena R MB)
      (Std.Array fictionet_layer_ip.Cidr4 4#usize)
      (Std.Array fictionet_layer_ip.Cidr6 4#usize)
      (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
      (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
      (Std.Array fictionet_layer_ip.reasm.Slot 4#usize)
      (Std.Array U8 R)
      (Std.Array fictionet_layer_ip.icmp.Message 2#usize)
      (Std.Array U8 MB) (Std.Array fictionet_layer_ip.PathMtu4 61#usize)
      (Std.Array fictionet_layer_ip.Pmtu6 61#usize)}
    {routing : Routing} (run : install_routes h routing = ok h')
    (none4 : routing.routes4_len = 0#usize) (none6 : routing.routes6_len = 0#usize)
    (hr4 : h.routes4_len = 0#usize) (hr6 : h.routes6_len = 0#usize)
    (hl4 : h.last4 = (0#u32, none)) (hl4u : h.last4_until = core.num.U64.MAX)
    (hl6 : h.last6 = (0#u128, 0#u128, none)) (hl6u : h.last6_until = core.num.U64.MAX) :
    h' = h :=
  (Result.ok_injective
    ((install_routes_empty_id h routing none4 none6 hr4 hr6 hl4 hl4u hl6 hl6u).symm.trans run)).symm

end StackEffect
