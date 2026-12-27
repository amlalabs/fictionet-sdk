import AddressOctets
import CidrFacts
import IpLayer.Top.Given.Lists
import FictionetLayerIp.Groups.given_GivenAddrs_holds_loop
import FictionetLayerIp.Groups.given_GivenRoutes_default_routers_loop
import FictionetLayerIp.Groups.given_GivenRoutes_routing_loop
import FictionetLayerIp.Groups.given_Routing_NONE
import FictionetLayerIp.Groups.given_same_address
import FictionetLayerIp.Groups.routes_Route4

/-! # What IP routes by, from the routes an interface is given

`GivenRoutes.routing` reads the routes in the order given and builds IP's
routing from them, one route at a time. `routeStep` says what one route does:
a default route that never expires, through a router that is not one of the
host's own addresses, is the family's default gateway if it is the only
default route of the family through such a router;
any other route goes at the end of the family's static routes while there is
room; a route of one family through a router of the other is left out. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
set_option autoImplicit false

namespace IpGiven

/-- Whether two addresses are the same: one family, the same octets. -/
def sameAddr : fictionet_core.addresses.Address → fictionet_core.addresses.Address → Bool
  | .V4 x, .V4 y => decide (x = y)
  | .V6 x, .V6 y => decide (x = y)
  | _, _ => false

/-- `t` microseconds in whole milliseconds; `0` before time zero. -/
def microsMs (t : I64) : U64 := ⟨BitVec.ofNat 64 (t.val.toNat / 1000)⟩

/-- When IP lets a route expire, in milliseconds: the millisecond after the
one holding `expires_at`, or never. -/
def expiry (expires_at : Option I64) : U64 :=
  match expires_at with
  | some t => core.num.U64.saturating_add (microsMs t) 1#u64
  | none => core.num.U64.MAX

/-- Whether two addresses are of one family. -/
def sameFamily : fictionet_core.addresses.Address → fictionet_core.addresses.Address → Bool
  | .V4 _, .V4 _ | .V6 _, .V6 _ => true
  | _, _ => false

/-- `route` is a default route of the family of `like`, through a router that is not one of the host's own addresses. -/
def isDefault (own : List fictionet_core.addresses.Cidr) (like : fictionet_core.addresses.Address)
    (route : given.GivenRoute) : Bool :=
  sameFamily route.cidr.address like && sameFamily route.via_router like && route.cidr.length.val == 0 &&
    !own.any fun c => sameAddr c.address route.via_router

/-- What one of the routes `all` does to IP's routing, for a host holding `own`. -/
def routeStep (own : List fictionet_core.addresses.Cidr) (all : List given.GivenRoute) (acc : given.Routing)
    (route : given.GivenRoute) : given.Routing :=
  let held := own.any fun c => sameAddr c.address route.via_router
  let gateway := !held && route.expires_at.isNone && route.cidr.length.val == 0 &&
    all.countP (isDefault own route.via_router) == 1
  match route.cidr.address, route.via_router with
  | .V4 p, .V4 via =>
    if gateway then
      { acc with gateway4 := core.num.U32.from_be_bytes via }
    else if acc.routes4_len.val < 8 then
      { acc with
        routes4 := acc.routes4.set acc.routes4_len
          { «prefix» := core.num.U32.from_be_bytes p, prefix_len := route.cidr.length,
            gateway := core.num.U32.from_be_bytes via, expires_at := expiry route.expires_at }
        routes4_len := ⟨acc.routes4_len.bv + BitVec.ofNat _ 1⟩ }
    else acc
  | .V6 p, .V6 via =>
    if gateway then
      { acc with gateway6 := core.num.U128.from_be_bytes via }
    else if acc.routes6_len.val < 8 then
      { acc with
        routes6 := acc.routes6.set acc.routes6_len
          { «prefix» := core.num.U128.from_be_bytes p, prefix_len := route.cidr.length,
            gateway := core.num.U128.from_be_bytes via, expires_at := expiry route.expires_at }
        routes6_len := ⟨acc.routes6_len.bv + BitVec.ofNat _ 1⟩ }
    else acc
  | _, _ => acc

theorem micros_to_ms_ok (t : I64) : fictionet_core.clock.micros_to_ms t = ok (microsMs t) := by
  unfold fictionet_core.clock.micros_to_ms
  by_cases neg : t < 0#i64
  · have hv : t.val < 0 := neg
    simp only [neg, ↓reduceIte, ok.injEq]
    apply UScalar.eq_of_val_eq
    show (0#u64 : U64).val = (BitVec.ofNat 64 (t.val.toNat / 1000)).toNat
    rw [Int.toNat_of_nonpos (le_of_lt hv)]
    rfl
  · have nonneg : ¬ t.val < 0 := neg
    have cast : (IScalar.hcast .U64 t).val = t.val.toNat := by
      rw [IScalar.hcast_val_eq, Int.emod_eq_of_lt (by omega) (by scalar_tac)]
    obtain ⟨q, run, value⟩ := ok_of_spec
      (U64.div_spec (x := IScalar.hcast .U64 t) (y := 1000#u64) (by decide))
    simp only [neg, ↓reduceIte, lift, bind_ok, run, ok.injEq]
    apply UScalar.eq_of_val_eq
    have hk : (1000#u64 : U64).val = 1000 := rfl
    have hlt : t.val.toNat / 1000 < 2 ^ 64 := by
      have : t.val < 2 ^ 63 := by scalar_tac
      omega
    rw [value, hk, cast]
    show t.val.toNat / 1000 = (BitVec.ofNat 64 (t.val.toNat / 1000)).toNat
    rw [BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt hlt).symm

theorem same_address_ok (a b : fictionet_core.addresses.Address) :
    given.same_address a b = ok (sameAddr a b) := by
  cases a with
  | V4 x =>
    cases b with
    | V4 y =>
      simp only [given.same_address, lift, bind_ok, sameAddr, ok.injEq, decide_eq_decide]
      exact ⟨AddressOctets.u32_from_be_bytes_inj x y, fun h => h ▸ rfl⟩
    | V6 y => rfl
  | V6 x =>
    cases b with
    | V4 y => rfl
    | V6 y =>
      simp only [given.same_address, lift, bind_ok, sameAddr, ok.injEq, decide_eq_decide]
      exact ⟨AddressOctets.u128_from_be_bytes_inj x y, fun h => h ▸ rfl⟩

private theorem holds_loop_ok (address : fictionet_core.addresses.Address)
    (own : Slice fictionet_core.addresses.Cidr) :
    ∀ (n : Nat) (i : Usize), own.length - i.val ≤ n → i.val ≤ own.length →
      given.GivenAddrs.holds_loop address own i =
        ok ((own.val.drop i.val).any fun c => sameAddr c.address address) := by
  intro n
  induction n with
  | zero =>
    intro i hn hle
    rw [given.GivenAddrs.holds_loop]
    have hge : ¬ i < Slice.len own := by scalar_tac
    have heq : i.val = own.val.length := by simp [Slice.length] at hn hle ⊢; omega
    simp [hge, heq]
  | succ n ih =>
    intro i hn hle
    rw [given.GivenAddrs.holds_loop]
    by_cases hlt : i < Slice.len own
    · have hil : i.val < own.length := by scalar_tac
      obtain ⟨x, hxr, hx⟩ := ok_of_spec (Slice.index_usize_spec own i hil)
      obtain ⟨i2, hi2r, hi2⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have hdrop : own.val.drop i.val = x :: own.val.drop (i.val + 1) := by
        rw [hx]; exact List.drop_eq_getElem_cons (by simpa [Slice.length] using hil)
      simp only [hlt, ↓reduceIte, hxr, bind_ok, CidrFacts.address_eq, same_address_ok, hi2r, hdrop, List.any_cons]
      cases hs : sameAddr x.address address
      · simp only [↓reduceIte, Bool.false_or, Bool.false_eq_true]
        rw [ih i2 (by simp at hi2; omega) (by simp at hi2; scalar_tac), hi2]
        simp
      · simp
    · have heq : i.val = own.val.length := by simp [Slice.length] at hle; scalar_tac
      simp [hlt, heq]

/-- `holds` says whether one of the addresses held is `address`. -/
theorem holds_ok (own : given.GivenAddrs) (address : fictionet_core.addresses.Address) :
    given.GivenAddrs.holds own address = ok (own.list.any fun c => sameAddr c.address address) := by
  obtain ⟨s, hs, hv⟩ := given_addrs_as_slice own
  unfold given.GivenAddrs.holds
  rw [hs, bind_ok, holds_loop_ok address s s.length 0#usize (by simp) (by simp)]
  simp [hv]

theorem u8_zero (p : U8) : p = 0#u8 ↔ p.val = 0 :=
  ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩

theorem u32_zero (p : U32) : p = 0#u32 ↔ p.val = 0 :=
  ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩

theorem u128_zero (p : U128) : p = 0#u128 ↔ p.val = 0 :=
  ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩

theorem update_ok {α : Type} {n : Usize} (v : Std.Array α n) (i : Usize) (x : α)
    (h : i.val < n.val) : v.update i x = ok (v.set i x) := by
  obtain ⟨w, hw, hwv⟩ := ok_of_spec (Array.update_spec v i x (by simpa using h))
  rw [hw, hwv]

theorem succ_ok (a : Usize) (h : a.val < 8) :
    a + 1#usize = ok ⟨a.bv + BitVec.ofNat _ 1⟩ := by
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 1#usize) (by scalar_tac))
  rw [hz]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [hzv]
  show a.val + 1 = (a.bv + BitVec.ofNat _ 1).toNat
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hN : 8 < 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide
  show a.val + 1 = (a.val + 1 % 2 ^ System.Platform.numBits) % 2 ^ System.Platform.numBits
  generalize 2 ^ System.Platform.numBits = N at hN ⊢
  rw [Nat.mod_eq_of_lt (by omega : 1 < N), Nat.mod_eq_of_lt (by omega)]

private theorem default_routers_loop_ok (own : given.GivenAddrs) (like : fictionet_core.addresses.Address)
    (list : Slice given.GivenRoute) (count i : Usize) (read : i.val ≤ list.length) (few : count.val ≤ i.val) :
    given.GivenRoutes.default_routers_loop own like list count i ⦃ n =>
      n.val = count.val + (list.val.drop i.val).countP (isDefault own.list like) ⦄ := by
  unfold given.GivenRoutes.default_routers_loop
  by_cases more : i < Slice.len list
  · simp only [more, ↓reduceIte]
    step as ⟨route, isRoute⟩
    have rest : list.val.drop i.val = route :: list.val.drop (i.val + 1) := by
      rw [isRoute]; exact List.drop_eq_getElem_cons _
    rw [holds_ok own, rest, List.countP_cons]
    obtain ⟨⟨net, width⟩, via, _, _⟩ := route
    have width_ : width = 0#u8 ↔ width.val = 0 := u8_zero width
    cases net <;> cases via <;> cases like <;>
      simp only [bind_ok, CidrFacts.address_eq, CidrFacts.length_eq, isDefault, sameFamily, width_] <;> split <;> step*
  · have done : list.val.length ≤ i.val := by scalar_tac
    simp [more, List.drop_eq_nil_of_le done]
termination_by list.length - i.val
decreasing_by all_goals scalar_tac

private theorem default_routers_ok (given_ : given.GivenRoutes) (own : given.GivenAddrs)
    (like : fictionet_core.addresses.Address) :
    ∃ n, given.GivenRoutes.default_routers given_ own like = ok n ∧
      (n = 1#usize ↔ given_.list.countP (isDefault own.list like) = 1) := by
  obtain ⟨list, read, is⟩ := given_routes_as_slice given_
  obtain ⟨n, run, counted⟩ := ok_of_spec (default_routers_loop_ok own like list 0#usize 0#usize (by simp) (by simp))
  refine ⟨n, by simp only [given.GivenRoutes.default_routers, read, bind_ok, run], ?_⟩
  simp only [show (0#usize).val = 0 from rfl, List.drop_zero, Nat.zero_add, is] at counted
  rw [← counted]
  exact ⟨fun one => by rw [one]; rfl, fun one => UScalar.eq_of_val_eq one⟩

private theorem routing_loop_ok (given_ : given.GivenRoutes) (own : given.GivenAddrs) (list : Slice given.GivenRoute) :
    ∀ (n : Nat) (acc : given.Routing) (i : Usize), list.length - i.val ≤ n →
      i.val ≤ list.length →
      given.GivenRoutes.routing_loop given_ own acc list i =
        ok ((list.val.drop i.val).foldl (routeStep own.list given_.list) acc) := by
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
      rw [hdrop, List.foldl_cons, ← ih (routeStep own.list given_.list acc x) i2 (by simp at hi2; omega)
        (by simp at hi2; scalar_tac)]
      obtain ⟨n, counted, one⟩ := default_routers_ok given_ own x.via_router
      simp only [hlt, ↓reduceIte, hxr, bind_ok, holds_ok own, counted, hi2r]
      clear ih counted
      rcases x with ⟨⟨addr, pl⟩, via, pu, ea⟩
      cases ea <;> cases addr <;> cases via <;>
        simp [routeStep, expiry, micros_to_ms_ok, lift, route_count, u8_zero, one]
      all_goals
        split_ifs <;> simp_all [update_ok, succ_ok]
    · have heq : i.val = list.val.length := by simp [Slice.length] at hle; scalar_tac
      simp [hlt, heq]

/-- I6. `routing` is the routes given, read in order, each doing what
`routeStep` says, from no gateway and no static route. -/
theorem given_routes_routing_spec (r : given.GivenRoutes) (own : given.GivenAddrs) :
    given.GivenRoutes.routing r own =
      ok (r.list.foldl (routeStep own.list r.list) given.Routing.NONE) := by
  obtain ⟨s, hs, hv⟩ := given_routes_as_slice r
  unfold given.GivenRoutes.routing
  rw [hs, bind_ok, routing_loop_ok r own s s.length _ 0#usize (by simp) (by simp)]
  simp [hv]

/-- With no route given there is no gateway and no static route. -/
theorem routing_none (own : given.GivenAddrs) :
    given.GivenRoutes.routing given.GivenRoutes.NONE own = ok given.Routing.NONE := by
  rw [given_routes_routing_spec]
  simp [given.GivenRoutes.list, given.GivenRoutes.NONE]

end IpGiven
