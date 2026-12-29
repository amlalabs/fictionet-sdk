import FictionetStackCounted.IpArena
import StackWork.Loops.AddressWork
import FictionetStackCounted.install_routes_loop0

/-! # Work of the bounded route installation traversals -/

open Aeneas Aeneas.Std Result Counted
set_option autoImplicit false

namespace fictionet_stack.Counted

private abbrev routeMem (R MB : Usize) :=
  IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage16ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB

private theorem add_route4_work {R MB : Usize} (host : AddressHost R MB) (now : U64)
    (r : fictionet_layer_ip.routes.Route4) :
    Bounded (fictionet_layer_ip.Counted.Host.add_route4 (routeMem R MB) host now r)
      (2 + fictionet_layer_ip.Counted.Host.set_now.cost) := by
  have clock := fun host => fictionet_layer_ip.Counted.Host.set_now.bounded (routeMem R MB) host now
  unfold fictionet_layer_ip.Counted.Host.add_route4
  bound_done

private theorem add_route6_work {R MB : Usize} (host : AddressHost R MB) (now : U64)
    (r : fictionet_layer_ip.routes.Route6) :
    Bounded (fictionet_layer_ip.Counted.Host.add_route6 (routeMem R MB) host now r)
      (2 + fictionet_layer_ip.Counted.Host.set_now.cost) := by
  have clock := fun host => fictionet_layer_ip.Counted.Host.set_now.bounded (routeMem R MB) host now
  unfold fictionet_layer_ip.Counted.Host.add_route6
  bound_done

theorem install_routes_loop0_rounds_le {R MB : Usize} (host : AddressHost R MB) (now : U64)
    (routing : fictionet_layer_ip.given.Routing) (at_ : Usize) :
    Bounded (install_routes_loop0 host now routing at_)
      ((fictionet_layer_ip.given.IFACE_MAX_ROUTE_COUNT.val - at_.val) * (3 + fictionet_layer_ip.Counted.Host.set_now.cost)) := by
  generalize hk : fictionet_layer_ip.given.IFACE_MAX_ROUTE_COUNT.val - at_.val = k
  induction k using Nat.strong_induction_on generalizing host at_ with
  | _ k ih =>
    subst hk
    rw [install_routes_loop0]
    bound_ite
    · rename_i hlt
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ fictionet_layer_ip.given.IFACE_MAX_ROUTE_COUNT (by scalar_tac)
      have IH : ∀ host, Bounded (install_routes_loop0 host now routing nxt)
          ((fictionet_layer_ip.given.IFACE_MAX_ROUTE_COUNT.val - nxt.val) * (3 + fictionet_layer_ip.Counted.Host.set_now.cost)) :=
        fun host => ih _ (by scalar_tac) host nxt rfl
      have routeCost := add_route4_work (R := R) (MB := MB)
      clear ih
      bound_done
    · bound_done

theorem install_routes_loop1_rounds_le {R MB : Usize} (host : AddressHost R MB) (now : U64)
    (routes : Array fictionet_layer_ip.routes.Route6 8#usize)
    (limit at_ : Usize) :
    Bounded (install_routes_loop1 host now routes limit at_)
      ((fictionet_layer_ip.given.IFACE_MAX_ROUTE_COUNT.val - at_.val) * (3 + fictionet_layer_ip.Counted.Host.set_now.cost)) := by
  generalize hk : fictionet_layer_ip.given.IFACE_MAX_ROUTE_COUNT.val - at_.val = k
  induction k using Nat.strong_induction_on generalizing host at_ with
  | _ k ih =>
    subst hk
    rw [install_routes_loop1]
    bound_ite
    · rename_i hlt
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ fictionet_layer_ip.given.IFACE_MAX_ROUTE_COUNT (by scalar_tac)
      have IH : ∀ host, Bounded (install_routes_loop1 host now routes limit nxt)
          ((fictionet_layer_ip.given.IFACE_MAX_ROUTE_COUNT.val - nxt.val) * (3 + fictionet_layer_ip.Counted.Host.set_now.cost)) :=
        fun host => ih _ (by scalar_tac) host nxt rfl
      have routeCost := add_route6_work (R := R) (MB := MB)
      clear ih
      bound_done
    · bound_done

theorem install_routes_work {R MB : Usize} (host : AddressHost R MB) (now : U64) (routing : fictionet_layer_ip.given.Routing) :
    Bounded (install_routes host now routing) (51 + 16 * fictionet_layer_ip.Counted.Host.set_now.cost) := by
  unfold install_routes
  have rounds : fictionet_layer_ip.given.IFACE_MAX_ROUTE_COUNT.val - (0#usize).val = 8 := by
    unfold fictionet_layer_ip.given.IFACE_MAX_ROUTE_COUNT fictionet_layer_ip.routes.ROUTES
    scalar_tac
  unfold fictionet_layer_ip.Counted.Host.clear_routes4 fictionet_layer_ip.Counted.Host.clear_routes6
  bound_done

end fictionet_stack.Counted
