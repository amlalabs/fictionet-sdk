import IpLayer.Top.Given.Routing
import IpLayer.Top.Given.Split

/-! # The given lists' reads return on every list

`as_slice` reads no more than the 8 places a list has, whatever its length says, so `as_slice`,
`split` and `routing` return on every list (I7, I8, I9), not only on one `of` made. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
set_option autoImplicit false

namespace IpGiven

/-- The list with the length `as_slice` reads. -/
private def clampAddrs (a : given.GivenAddrs) : given.GivenAddrs :=
  { a with len := if a.len < 8#usize then a.len else 8#usize }

private def clampRoutes (r : given.GivenRoutes) : given.GivenRoutes :=
  { r with len := if r.len < 8#usize then r.len else 8#usize }

private theorem clampAddrs_le (a : given.GivenAddrs) : (clampAddrs a).len.val ≤ 8 := by
  unfold clampAddrs
  split <;> scalar_tac

private theorem clampRoutes_le (r : given.GivenRoutes) : (clampRoutes r).len.val ≤ 8 := by
  unfold clampRoutes
  split <;> scalar_tac

private theorem addrs_as_slice_clamp (a : given.GivenAddrs) :
    given.GivenAddrs.as_slice (clampAddrs a) = given.GivenAddrs.as_slice a := by
  unfold given.GivenAddrs.as_slice clampAddrs
  simp only [addr_count, bind_ok]
  by_cases hlt : a.len < 8#usize <;> simp [hlt]

private theorem routes_as_slice_clamp (r : given.GivenRoutes) :
    given.GivenRoutes.as_slice (clampRoutes r) = given.GivenRoutes.as_slice r := by
  unfold given.GivenRoutes.as_slice clampRoutes
  simp only [route_count]
  by_cases hlt : r.len < 8#usize <;> simp [hlt]

/-- I7. `as_slice` returns on every list of addresses. -/
theorem given_addrs_as_slice_ok (a : given.GivenAddrs) : ∃ s, given.GivenAddrs.as_slice a = ok s := by
  obtain ⟨s, hs, -⟩ := given_addrs_as_slice (clampAddrs a) (clampAddrs_le a)
  exact ⟨s, (addrs_as_slice_clamp a).symm.trans hs⟩

/-- I7. `as_slice` returns on every list of routes. -/
theorem given_routes_as_slice_ok (r : given.GivenRoutes) : ∃ s, given.GivenRoutes.as_slice r = ok s := by
  obtain ⟨s, hs, -⟩ := given_routes_as_slice (clampRoutes r) (clampRoutes_le r)
  exact ⟨s, (routes_as_slice_clamp r).symm.trans hs⟩

/-- I8. `split` returns on every list of addresses. -/
theorem given_addrs_split_ok (a : given.GivenAddrs) : ∃ v, given.GivenAddrs.split a = ok v := by
  obtain ⟨_, _, _, _, hs, -⟩ := given_addrs_split_spec (clampAddrs a) (clampAddrs_le a)
  have same : given.GivenAddrs.split a = given.GivenAddrs.split (clampAddrs a) := by
    unfold given.GivenAddrs.split
    rw [addrs_as_slice_clamp]
  exact ⟨_, same.trans hs⟩

private theorem holds_clamp (own : given.GivenAddrs) (address : fictionet_core.addresses.Address) :
    given.GivenAddrs.holds own address =
      ok ((clampAddrs own).list.any fun c => sameAddr c.address address) := by
  have same : given.GivenAddrs.holds own address = given.GivenAddrs.holds (clampAddrs own) address := by
    unfold given.GivenAddrs.holds
    rw [addrs_as_slice_clamp]
  rw [same, holds_ok _ (clampAddrs_le own)]

private theorem routing_loop_total (own : given.GivenAddrs) (held : List given.GivenCidr)
    (holds : ∀ address, given.GivenAddrs.holds own address = ok (held.any fun c => sameAddr c.address address))
    (list : Slice given.GivenRoute) :
    ∀ (n : Nat) (acc : given.Routing) (i : Usize), list.length - i.val ≤ n →
      i.val ≤ list.length →
      given.GivenRoutes.routing_loop own acc list i =
        ok ((list.val.drop i.val).foldl (routeStep held) acc) := by
  intro n
  induction n with
  | zero =>
    intro acc i hn hle
    rw [given.GivenRoutes.routing_loop]
    have hge : ¬ i < Slice.len list := by scalar_tac
    have heq : i.val = list.val.length := by simp [Slice.length] at hn hle ⊢; omega
    simp [hge, heq]
  | succ n ih =>
    intro acc i hn hle
    rw [given.GivenRoutes.routing_loop]
    by_cases hlt : i < Slice.len list
    · have hil : i.val < list.length := by scalar_tac
      obtain ⟨x, hxr, hx⟩ := ok_of_spec (Slice.index_usize_spec list i hil)
      obtain ⟨i2, hi2r, hi2⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have hdrop : list.val.drop i.val = x :: list.val.drop i2.val := by
        rw [hx, hi2]; exact List.drop_eq_getElem_cons (by simpa [Slice.length] using hil)
      rw [hdrop, List.foldl_cons, ← ih (routeStep held acc x) i2 (by simp at hi2; omega)
        (by simp at hi2; scalar_tac)]
      simp only [hlt, ↓reduceIte, hxr, bind_ok, holds, hi2r]
      clear ih
      rcases x with ⟨⟨addr, pl⟩, via, pu, ea⟩
      cases ea <;> cases addr <;> cases via <;>
        simp [routeStep, expiry, micros_to_ms_ok, lift, route_count, u8_zero, u32_zero, u128_zero]
      all_goals
        split_ifs <;> simp_all [update_ok, succ_ok]
    · have heq : i.val = list.val.length := by simp [Slice.length] at hle; scalar_tac
      simp [hlt, heq]

/-- I9. `routing` returns on every list of routes and every list of addresses. -/
theorem given_routes_routing_ok (r : given.GivenRoutes) (own : given.GivenAddrs) :
    ∃ x, given.GivenRoutes.routing r own = ok x := by
  obtain ⟨s, hs⟩ := given_routes_as_slice_ok r
  unfold given.GivenRoutes.routing
  rw [hs, bind_ok, routing_loop_total own _ (holds_clamp own) s s.length _ 0#usize (by simp) (by simp)]
  exact ⟨_, rfl⟩

#print axioms given_addrs_as_slice_ok
#print axioms given_routes_as_slice_ok
#print axioms given_addrs_split_ok
#print axioms given_routes_routing_ok

end IpGiven
