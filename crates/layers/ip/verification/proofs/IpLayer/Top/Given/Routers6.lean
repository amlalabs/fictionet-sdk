import IpLayer.Top.Given.Routing

/-! # The IPv6 routers IP gets are those of the routes given

`GivenRoutes.routing` takes the default gateway and the gateway of each row from a route, and makes up none
(`routing_routers6`). -/

open Aeneas Aeneas.Std Result fictionet_layer_ip

set_option autoImplicit false

namespace IpGiven

/-- **What holds of the router of each IPv6 route holds of each router in the table**, but for a default gateway of zero,
which is none. -/
theorem routing_routers6 {P : U128 → Prop} (own : List fictionet_core.addresses.Cidr) (all rs : List given.GivenRoute)
    (each : ∀ r ∈ rs, ∀ via, r.via_router = .V6 via → P (core.num.U128.from_be_bytes via)) :
    let table := rs.foldl (routeStep own all) given.Routing.NONE
    (table.gateway6 = 0#u128 ∨ P table.gateway6) ∧
      ∀ row ∈ table.routes6.val.take table.routes6_len.val, P row.gateway := by
  induction rs using List.reverseRecOn with
  | nil => simp [given.Routing.NONE]
  | append_singleton done r ih =>
    have ⟨gateway, rows⟩ := ih fun r here => each r (List.mem_append_left _ here)
    replace each := each r (by simp)
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize done.foldl (routeStep own all) given.Routing.NONE = table at gateway rows
    obtain ⟨⟨net, len⟩, via, pref, expires⟩ := r
    cases net <;> cases via <;> simp only [routeStep]
    case V4.V4 => split_ifs <;> exact ⟨gateway, rows⟩
    case V4.V6 | V6.V4 => exact ⟨gateway, rows⟩
    split_ifs with _ room
    · exact ⟨.inr (each _ rfl), rows⟩
    · obtain ⟨_, run, (value : _ = table.routes6_len.val + 1)⟩ := ok_of_spec
        (Usize.add_spec (x := table.routes6_len) (y := 1#usize) (by scalar_tac))
      rw [succ_ok _ room, ok.injEq] at run
      subst run
      refine ⟨gateway, fun row here => ?_⟩
      simp only [value, Array.set_val_eq] at here
      rw [take_set_succ _ _ _ (by simp; omega)] at here
      rcases List.mem_append.mp here with old | new
      · exact rows row old
      · rw [List.mem_singleton.mp new]; exact each _ rfl
    · exact ⟨gateway, rows⟩

end IpGiven
