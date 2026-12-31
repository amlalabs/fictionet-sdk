import IpLayer.Top.Routes.Select4
import IpLayer.Top.Routes.Select6
import StackProofs.Acceptance.RoutesRight

/-! # Routing tables that do not follow the program's list

`RoutesRight` refuses each of these tables. Without a row: one that drops the default route, for IPv4 and for IPv6, one that
sends by the shorter prefix, one that takes the later of two default routes, and one with a router when no route was given.
With rows: one that has two routes of one prefix in the wrong order, and one whose row has the right prefix and the wrong
router. `one_default_right` is a table that it takes. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip fictionet_layer_ip.given IpLayerTop

set_option autoImplicit false

namespace StackAccept.WrongRoutes

/-- 192.0.2.`last`. -/
def router (last : U8) : addresses.Address := .V4 (Std.Array.make 4#usize [192#u8, 0#u8, 2#u8, last] (by simp))

/-- 198.51.100.5. -/
def far : addresses.Address := .V4 (Std.Array.make 4#usize [198#u8, 51#u8, 100#u8, 5#u8] (by simp))

/-- 2001:db8::`last`. -/
def six (last : U8) : addresses.Address :=
  .V6 (Std.Array.make 16#usize [32#u8, 1#u8, 13#u8, 184#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, last]
    (by simp))

/-- The route to the `length` first bits of `net`, by the router `via`. -/
def route (net : addresses.Address) (length : U8) (via : addresses.Address) : GivenRoute := ⟨⟨net, length⟩, via, none⟩

/-- The table with no row and these default gateways. -/
def gateways (four : U32) (six : U128) : Routing := { Routing.NONE with gateway4 := four, gateway6 := six }

/-- The octets as a number. -/
def number (a : addresses.Address) : U32 := match a with | .V4 octets => core.num.U32.from_be_bytes octets | .V6 _ => 0#u32

theorem gives4 (table : Routing) (tried : Usize) (dst : Std.Array U8 4#usize) (now : U64) :
    routerOf table tried (.V4 dst) now =
      ok ((selectRoute4 (triedOrder (·.prefix_len) tried.val (table.routes4.val.take table.routes4_len.val))
        (core.num.U32.from_be_bytes dst) now <|> if table.gateway4 = 0#u32 then none else some table.gateway4).map (·.val)) := by
  simp only [routerOf, lookup4_eq_selectRoute4, bind_ok, Array.val_to_slice]

theorem gives6 (table : Routing) (tried : Usize) (dst : Std.Array U8 16#usize) (now : U64) :
    routerOf table tried (.V6 dst) now =
      ok ((selectRoute6 (triedOrder (·.prefix_len) tried.val (table.routes6.val.take table.routes6_len.val))
        (core.num.U128.from_be_bytes dst) now <|> if table.gateway6 = 0#u128 then none else some table.gateway6).map (·.val)) := by
  simp only [routerOf, lookup6_eq_selectRoute6, bind_ok, Array.val_to_slice]

theorem gateways_give4 (four : U32) (six : U128) (tried : Usize) (dst : Std.Array U8 4#usize) (now : U64) :
    routerOf (gateways four six) tried (.V4 dst) now = ok ((if four = 0#u32 then none else some four).map (·.val)) := by
  rw [gives4]; simp [gateways, Routing.NONE, triedOrder_nil, selectRoute4_nil]

theorem gateways_give6 (four : U32) (six : U128) (tried : Usize) (dst : Std.Array U8 16#usize) (now : U64) :
    routerOf (gateways four six) tried (.V6 dst) now = ok ((if six = 0#u128 then none else some six).map (·.val)) := by
  rw [gives6]; simp [gateways, Routing.NONE, triedOrder_nil, selectRoute6_nil]

/-- What a right table gives at the start of the clock, before any router failed to answer. -/
theorem right_at {list : List GivenRoute} {table : Routing} (right : RoutesRight list table) {dst : addresses.Address}
    {router : Option Nat} (gives : routerOf table 0#usize dst 0#u64 = ok router) : ByTheList list False 0 dst router := by
  obtain ⟨_, same, by_⟩ := right 0#usize dst 0#i64 0#u64 (by simp)
  rw [gives, ok.injEq] at same
  simpa [← same] using by_

/-- To everything, by `via`. -/
def default4 (via : U8) : GivenRoute := route (.V4 (Std.Array.make 4#usize [0#u8, 0#u8, 0#u8, 0#u8] (by simp))) 0#u8 (router via)

/-- 198.51.0.0/16 by `via`. -/
def narrow (via : U8) : GivenRoute := route (.V4 (Std.Array.make 4#usize [198#u8, 51#u8, 0#u8, 0#u8] (by simp))) 16#u8 (router via)

/-- To everything of IPv6, by `via`. -/
def default6 (via : U8) : GivenRoute := route (six 0#u8) 0#u8 (six via)

theorem default4_leads : LeadsTo 0 far (default4 7#u8) :=
  ⟨rfl, rfl, by decide, by decide, fun _ never => (Option.some_ne_none _ never.symm).elim, by unfold Shares; decide⟩

theorem narrow_leads : LeadsTo 0 far (narrow 8#u8) :=
  ⟨rfl, rfl, by decide, by decide, fun _ never => (Option.some_ne_none _ never.symm).elim, by unfold Shares; decide⟩

theorem default6_leads : LeadsTo 0 (six 9#u8) (default6 7#u8) :=
  ⟨rfl, rfl, by decide, by decide, fun _ never => (Option.some_ne_none _ never.symm).elim, by unfold Shares; decide⟩

/-- A right table: one default route, and its router as the default gateway. -/
theorem one_default_right : RoutesRight [default4 7#u8] (gateways (number (router 7#u8)) 0#u128) := by
  intro tried dst clock now _
  cases dst with
  | V4 octets =>
    refine ⟨_, gateways_give4 _ _ _ _ _, [], default4 7#u8, [], rfl, ⟨rfl, rfl, by decide, Nat.zero_le _,
      fun _ never => (Option.some_ne_none _ never.symm).elim, ?_⟩, rfl, ?_, .inr fun _ no => (List.not_mem_nil no).elim⟩
    · exact (Nat.div_eq_of_lt (core.num.U32.from_be_bytes octets).hBounds).trans
        (by decide : 0 = valueOf (default4 7#u8).cidr.address / 2 ^ 32)
    · exact fun _ mem _ => List.mem_singleton.mp mem ▸ Nat.le_refl _
  | V6 octets =>
    exact ⟨_, gateways_give6 _ _ _ _ _, fun _ mem leads => by
      cases List.mem_singleton.mp mem; exact Bool.false_ne_true leads.1⟩

/-- A table that drops the default route is wrong. -/
theorem dropped_default_refuted : ¬ RoutesRight [default4 7#u8] (gateways 0#u32 0#u128) := fun right =>
  right_at right (gateways_give4 _ _ _ _ _) _ (List.mem_singleton_self _) default4_leads

/-- The same for IPv6. -/
theorem dropped_default6_refuted : ¬ RoutesRight [default6 7#u8] (gateways 0#u32 0#u128) := fun right =>
  right_at right (gateways_give6 _ _ _ _ _) _ (List.mem_singleton_self _) default6_leads

/-- A table that takes the shorter prefix is wrong: it sends to 198.51.100.5 by the default route, though 198.51.0.0/16 has a
route of its own. -/
theorem shorter_prefix_refuted : ¬ RoutesRight [default4 7#u8, narrow 8#u8] (gateways (number (router 7#u8)) 0#u128) := by
  intro right
  obtain ⟨before, r, after, split, -, same, longest, -⟩ := right_at right (dst := far) (gateways_give4 _ _ _ _ _)
  have long := longest (narrow 8#u8) (by simp) narrow_leads
  have listed : r ∈ [default4 7#u8, narrow 8#u8] := split ▸ by simp
  rcases List.mem_pair.mp listed with rfl | rfl
  · revert long; decide
  · revert same; decide

/-- Of two routes that lead there with one prefix, the router of the second is wrong. -/
theorem second_refuted {first second : GivenRoute} (leads : LeadsTo 0 far first)
    (equal : second.cidr.length = first.cidr.length) (apart : valueOf second.via_router ≠ valueOf first.via_router) :
    ¬ ByTheList [first, second] False 0 far (some (valueOf second.via_router)) := by
  rintro ⟨before, r, after, split, -, same, -, earliest⟩
  cases before with
  | nil => cases split; exact apart same
  | cons one rest =>
    obtain ⟨rfl, tail⟩ := List.cons.inj split
    have listed : r ∈ [second] := tail ▸ by simp
    cases List.mem_singleton.mp listed
    exact Nat.lt_irrefl _ (equal ▸ earliest.resolve_left (·.1) _ (List.mem_cons_self ..) leads)

/-- A table that takes the later of two default routes is wrong. -/
theorem later_default_refuted : ¬ RoutesRight [default4 7#u8, default4 8#u8] (gateways (number (router 8#u8)) 0#u128) := fun right =>
  second_refuted (second := default4 8#u8) default4_leads rfl (by decide) (right_at right (gateways_give4 _ _ _ _ _))

/-- The row of a route that never expires. -/
def row (r : GivenRoute) : routes.Route4 := ⟨number r.cidr.address, r.cidr.length, number r.via_router, core.num.U64.MAX⟩

/-- The table with these two rows and no gateway. -/
def rows (first second : routes.Route4) : Routing :=
  { Routing.NONE with
    routes4 := Std.Array.make 8#usize ([first, second] ++ List.replicate 6 routes.NO_ROUTE4) (by simp), routes4_len := 2#usize }

/-- A table that has two routes of one prefix in the wrong order is wrong. -/
theorem wrong_order_refuted : ¬ RoutesRight [narrow 8#u8, narrow 7#u8] (rows (row (narrow 7#u8)) (row (narrow 8#u8))) := fun right =>
  second_refuted (second := narrow 7#u8) narrow_leads rfl (by decide)
    (right_at right ((gives4 ..).trans (congrArg ok (by decide))))

/-- A table whose row has the right prefix and the wrong router is wrong. -/
theorem wrong_router_refuted : ¬ RoutesRight [default4 7#u8, narrow 8#u8] (rows (row (default4 7#u8)) (row (narrow 9#u8))) := by
  intro right
  obtain ⟨before, r, after, split, -, same, -⟩ := right_at right (dst := far) (router := some (valueOf (router 9#u8)))
    ((gives4 ..).trans (congrArg ok (by decide)))
  have listed : r ∈ [default4 7#u8, narrow 8#u8] := split ▸ by simp
  rcases List.mem_pair.mp listed with rfl | rfl <;> exact absurd same (by decide)

/-- A table with a router when the program gave no route is wrong. -/
theorem invented_router_refuted : ¬ RoutesRight [] (gateways (number (router 7#u8)) 0#u128) := by
  intro right
  obtain ⟨before, r, after, split, -⟩ := right_at right (dst := far) (gateways_give4 _ _ _ _ _)
  simp at split

end StackAccept.WrongRoutes
