import IpLayer.Top.Given.Chosen
import Ip.Facts.Routing
import StackProofs.Top.Accept.RouterOf
import StackProofs.Top.Accept.StationsNextHop

/-! # The routing table follows the program's list

`routing_right` proves `RoutesRight` of the table that `GivenRoutes.routing` makes of the routes given. `router6_found` says of the
rows of IPv6 also which default routes were passed over. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip fictionet_layer_ip.given IpLayerTop IpGiven
open FictionetSpec.Ip IpLayerHost

set_option autoImplicit false

namespace StackAccept

variable {clock : Int} {now : U64}

/-- An IPv4 route leads to `dst` when IP's lookup finds that its row fits. -/
private theorem leads4_iff (soon : now.val < U64.max) (is : now.val = clock.toNat / 1000)
    (octets : Std.Array U8 4#usize) (r : GivenRoute) :
    LeadsTo clock (.V4 octets) r ↔
      ∃ its, row4 r = some its ∧ route4MatchesAt now (core.num.U32.from_be_bytes octets) its = true := by
  rw [is] at soon
  rw [leadsTo_v4 rfl]
  simp only [route4MatchesAt_iff, is]
  constructor
  · intro leads
    obtain ⟨its, row⟩ := row_of_leads leads
    exact ⟨its, row, (matches_iff row soon _).mpr leads⟩
  · exact fun ⟨its, row, fits⟩ => (matches_iff row soon _).mp fits

/-- The same for IPv6. -/
theorem leads6_iff (soon : now.val < U64.max) (is : now.val = clock.toNat / 1000)
    (octets : Std.Array U8 16#usize) (r : GivenRoute) :
    LeadsTo clock (.V6 octets) r ↔
      ∃ its, row6 r = some its ∧ route6MatchesAt now (core.num.U128.from_be_bytes octets) its = true := by
  rw [is] at soon
  obtain ⟨⟨net, len⟩, via, expires⟩ := r
  cases net <;> cases via <;> simp only [LeadsTo, row6, isV6, valueOf, widthOf, Shares, reduceCtorEq, false_and, and_false,
    exists_false, Bool.false_eq_true, ↓reduceIte, true_and, Option.some.injEq, exists_eq_left', route6MatchesAt_iff,
    routeMatches6, is, live_iff soon]
  rename_i net via
  have router : (core.num.U128.from_be_bytes via).bv ≠ 0#128 ↔ (core.num.U128.from_be_bytes via).val ≠ 0 :=
    not_congr ⟨fun zero => congrArg BitVec.toNat zero, fun zero => BitVec.eq_of_toNat_eq zero⟩
  rw [router]
  constructor
  · rintro ⟨named, size, now, net⟩
    exact ⟨now, size, named, (bitvec_and_cidrMask_iff_div _ _ _ size).mpr net.symm⟩
  · rintro ⟨now, size, named, net⟩
    exact ⟨named, size, now, ((bitvec_and_cidrMask_iff_div _ _ _ size).mp net).symm⟩

/-- A default route that never expires fits every destination, if it has a router. -/
private theorem default4_iff (soon : now.val < U64.max) (dst : U32) (r : GivenRoute) (its : routes.Route4)
    (row : row4 r = some its) (zero : its.prefix_len = 0#u8) (never : r.expires_at = none) :
    route4MatchesAt now dst its = true ↔ its.gateway ≠ 0#u32 := by
  have live := never_expires soon
  rw [← never, ← (row_reads row).2.2] at live
  simp [route4MatchesAt, zero, live, maskOf, RfcFormIpReading.ipMask4]

/-- What the row of an IPv6 route has of it. -/
theorem row6_reads {r : GivenRoute} {its : routes.Route6} (row : row6 r = some its) :
    its.prefix_len = r.cidr.length ∧ its.gateway.val = valueOf r.via_router ∧ its.expires_at = expiry r.expires_at := by
  obtain ⟨⟨net, len⟩, via, expires⟩ := r
  cases net <;> cases via <;> cases row
  exact ⟨rfl, rfl, rfl⟩

/-- A default route that never expires fits every destination, if it has a router. -/
private theorem default6_iff (soon : now.val < U64.max) (dst : U128) (r : GivenRoute) (its : routes.Route6)
    (row : row6 r = some its) (zero : its.prefix_len = 0#u8) (never : r.expires_at = none) :
    route6MatchesAt now dst its = true ↔ its.gateway ≠ 0#u128 := by
  have live := never_expires soon
  rw [← never, ← (row6_reads row).2.2] at live
  simp [route6MatchesAt, zero, live, mask6Of, RfcFormIpReading.ipMask6]

/-- What the list gives, in the words of the text. `moved` holds if a route that leads there was `passed` before the one found. -/
theorem byTheList {list : List GivenRoute} {passed : GivenRoute → Prop} {moved : Prop} {dst : addresses.Address}
    {found : Option GivenRoute} (best : FirstLongest (LeadsTo clock dst) (·.cidr.length) passed list found)
    (moves : ∀ r, found = some r → ∀ before after, list = before ++ r :: after → LeadsTo clock dst r →
      (∀ other ∈ before, LeadsTo clock dst other → other.cidr.length.val = 0 ∧ passed other) → (∃ other, passed other) → moved) :
    ByTheList list moved clock dst (found.map (valueOf ·.via_router)) := by
  cases found with
  | none => exact best
  | some r =>
    obtain ⟨before, after, split, leads, longest, first⟩ := best
    refine ⟨before, r, after, split, leads, rfl, longest, or_iff_not_imp_right.mpr fun not_ => ?_⟩
    push Not at not_
    obtain ⟨other, mem, there, long⟩ := not_
    obtain ⟨zero, gone⟩ := (first other mem there).resolve_left long.not_gt
    exact ⟨moves r rfl before after split leads
      (fun x mem there => ⟨Nat.le_zero.mp ((longest x (by simp [split, mem]) there).trans_eq zero),
        ((first x mem there).resolve_left (by omega)).2⟩) ⟨other, gone⟩, zero⟩

/-- **The IPv6 router that IP's lookup finds** is the one of the list, where the round of the default routes begins at `first`. -/
theorem router6_found (own : List addresses.Cidr) {list : List GivenRoute} (few : list.length ≤ 8) (soon : now.val < U64.max)
    (is : now.val = clock.toNat / 1000) (octets : Std.Array U8 16#usize) (first : Nat) :
    let table := list.foldl (routeStep own list) given.Routing.NONE
    ∃ found, FirstLongest (LeadsTo clock (.V6 octets)) (·.cidr.length)
        (fun r => ∃ its, row6 r = some its ∧ its ∈ (rowsOf6 table).take first) list found ∧
      (selectRoute6 (triedOrder (·.prefix_len) first (rowsOf6 table)) (core.num.U128.from_be_bytes octets) now <|>
        if table.gateway6 = 0#u128 then none else some table.gateway6).map (·.val) = found.map (valueOf ·.via_router) := by
  obtain ⟨found, best, gives⟩ := (routing_kept6 own few).firstLongest (leads6_iff soon is octets)
    (fun _ _ row => (row6_reads row).1) (default6_iff soon _) first
  refine ⟨found, best, ?_⟩
  rw [selectRoute6, selectRoute6Step_eq]
  refine (congrArg (Option.map (·.val)) gives).trans ?_
  cases found with
  | none => rfl
  | some r =>
    obtain ⟨_, _, -, leads, -⟩ := best
    obtain ⟨its, row, -⟩ := (leads6_iff soon is octets r).mp leads
    simp [row, (row6_reads row).2.1]

/-- **The table that IP gets of the routes given follows their list.** -/
theorem routing_right (r : GivenRoutes) (own : GivenAddrs) :
    ∃ table, GivenRoutes.routing r own = ok table ∧ RoutesRight r.list table := by
  refine ⟨_, given_routes_routing_spec r own, fun tried dst clock now is => ?_⟩
  have few : r.list.length ≤ 8 := (List.length_take_le' ..).trans_eq (Array.length_eq _)
  have moved {α : Type} {rows : List α} {its : α} (passed : its ∈ rows.take tried.val) : tried ≠ 0#usize := by
    rintro rfl; simp at passed
  have soon : now.val < U64.max := by scalar_tac
  replace is : now.val = (clock.micros.val : Int).toNat / 1000 := is
  cases dst with
  | V4 octets =>
    obtain ⟨found, best, gives⟩ := (routing_kept4 own.list few).firstLongest (leads4_iff soon is octets)
      (fun _ _ row => (row_reads row).1) (default4_iff soon _) tried.val
    refine ⟨_, ?_, byTheList best fun _ _ _ _ _ _ _ ⟨_, _, _, passed⟩ => moved passed⟩
    rw [routerOf_v4, selectRoute4, selectRoute4Step_eq]
    refine congrArg ok ((congrArg (Option.map (·.val)) gives).trans ?_)
    cases found with
    | none => rfl
    | some r =>
      obtain ⟨_, _, -, leads, -⟩ := best
      obtain ⟨its, row, -⟩ := (leads4_iff soon is octets r).mp leads
      simp [row, (row_reads row).2.1]
  | V6 octets =>
    obtain ⟨found, best, gives⟩ := router6_found own.list few soon is octets tried.val
    exact ⟨_, by rw [routerOf_v6]; exact congrArg ok gives, byTheList best fun _ _ _ _ _ _ _ ⟨_, _, _, passed⟩ => moved passed⟩

end StackAccept
