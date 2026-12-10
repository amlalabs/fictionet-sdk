import FictionetStackCounted.IpArena
import StackWork.Loops.AddressWork

/-! # Work of the bounded route installation traversals -/

open Aeneas Aeneas.Std Result Counted
set_option autoImplicit false

namespace fictionet_stack.Counted

private abbrev routeMem :=
  IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661

private theorem add_route4_work (host : AddressHost) (r : fictionet_layer_ip.routes.Route4) :
    Bounded (fictionet_layer_ip.Counted.Host.add_route4 routeMem host r) 2 := by
  unfold fictionet_layer_ip.Counted.Host.add_route4
  bound_done

private theorem add_route6_work (host : AddressHost) (r : fictionet_layer_ip.routes.Route6) :
    Bounded (fictionet_layer_ip.Counted.Host.add_route6 routeMem host r) 2 := by
  unfold fictionet_layer_ip.Counted.Host.add_route6
  bound_done

theorem install_routes_loop0_rounds_le (host : AddressHost) (routing : Routing)
    (at_ : Usize) :
    Bounded (install_routes_loop0 host routing at_)
      ((routing.routes4_len.val - at_.val) * 3) := by
  generalize hk : routing.routes4_len.val - at_.val = k
  induction k using Nat.strong_induction_on generalizing host at_ with
  | _ k ih =>
    subst hk
    rw [install_routes_loop0]
    bound_ite
    · rename_i hlt
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ routing.routes4_len (by scalar_tac)
      have IH : ∀ host, Bounded (install_routes_loop0 host routing nxt)
          ((routing.routes4_len.val - nxt.val) * 3) :=
        fun host => ih _ (by scalar_tac) host nxt rfl
      have routeCost := add_route4_work
      clear ih
      bound_done
    · bound_done

theorem install_routes_loop1_rounds_le (host : AddressHost)
    (routes : Array fictionet_layer_ip.routes.Route6 8#usize)
    (limit at_ : Usize) :
    Bounded (install_routes_loop1 host routes limit at_)
      ((limit.val - at_.val) * 3) := by
  generalize hk : limit.val - at_.val = k
  induction k using Nat.strong_induction_on generalizing host at_ with
  | _ k ih =>
    subst hk
    rw [install_routes_loop1]
    bound_ite
    · rename_i hlt
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ limit (by scalar_tac)
      have IH : ∀ host, Bounded (install_routes_loop1 host routes limit nxt)
          ((limit.val - nxt.val) * 3) :=
        fun host => ih _ (by scalar_tac) host nxt rfl
      have routeCost := add_route6_work
      clear ih
      bound_done
    · bound_done

end fictionet_stack.Counted
