import FictionetLayerIp.Groups.given_GivenRoutes
import FictionetLayerIp.Groups.given_GivenRoutes_NONE
import FictionetLayerIp.Groups.given_GivenRoutes_as_slice
import FictionetLayerIp.Groups.given_GivenRoutes_of_loop
import FictionetLayerIp.Groups.routes_is_unicast6
import FictionetLayerIp.Groups.ADDRESSES
import FictionetLayerIp.Groups.given_GivenAddrs
import FictionetLayerIp.Groups.given_GivenAddrs_as_slice
import FictionetLayerIp.Groups.given_GivenAddrs_of_loop

/-! # The addresses and routes an interface is given, as lists

`given.GivenAddrs` and `given.GivenRoutes` keep what an interface was given in
a fixed array of 8 and a length. `list` is the list they hold: the first `len`
entries, in the order given. `of` keeps a slice of at most 8 as exactly that
list and refuses a longer one or a route through a refused gateway.
`as_slice` gives the list back. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
set_option autoImplicit false

namespace fictionet_layer_ip

/-- The addresses held, in the order given. -/
def given.GivenAddrs.list (a : given.GivenAddrs) : List given.GivenCidr :=
  a.view.val.take a.len.val

/-- The routes held, in the order given. -/
def given.GivenRoutes.list (r : given.GivenRoutes) : List given.GivenRoute :=
  r.view.val.take r.len.val

end fictionet_layer_ip

namespace IpGiven

/-- The address is an IPv4 group: 224.0.0.0 to 239.255.255.255 (RFC 1112 section 4). -/
def GroupAddress4 : fictionet_core.addresses.Address → Prop
  | .V4 octets => (core.num.U32.from_be_bytes octets).val / 2 ^ 28 = 14
  | .V6 _ => False

/-- Refused gateways are IPv4 loopback and multicast, and IPv6 unspecified, loopback and multicast. -/
def RefusedGateway : fictionet_core.addresses.Address → Prop
  | .V4 octets =>
    (core.num.U32.from_be_bytes octets).val / 2 ^ 24 = 127 ∨ GroupAddress4 (.V4 octets)
  | .V6 octets =>
    let a := (core.num.U128.from_be_bytes octets).val
    a = 0 ∨ a = 1 ∨ a / 2 ^ 120 = 255

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem addr_count : given.IFACE_MAX_ADDR_COUNT = ok 8#usize := by
  unfold given.IFACE_MAX_ADDR_COUNT ADDRESSES
  have h := UScalar.mul_spec (x := 2#usize) (y := 4#usize) (by scalar_tac)
  obtain ⟨z, hz, hzv⟩ := ok_of_spec h
  rw [hz]
  congr 1
  apply UScalar.eq_of_val_eq
  simp only [hzv]
  rfl

theorem route_count : given.IFACE_MAX_ROUTE_COUNT = 8#usize := by
  unfold given.IFACE_MAX_ROUTE_COUNT routes.ROUTES
  rfl

/-- Writing `x` at `i` keeps the first `i` entries and makes `x` the next. -/
theorem take_set_succ {α : Type} (l : List α) (i : Nat) (x : α) (hi : i < l.length) :
    (l.set i x).take (i + 1) = l.take i ++ [x] := by
  rw [List.take_succ_eq_append_getElem (by simpa using hi)]
  simp [List.take_set_of_le (Nat.le_refl i)]

private theorem addrs_of_loop (cidrs : Slice given.GivenCidr) (h : cidrs.length ≤ 8) :
    ∀ (n : Nat) (list : given.GivenAddrs) (i : Usize),
      cidrs.length - i.val ≤ n → i.val ≤ cidrs.length →
      list.view.val.take i.val = cidrs.val.take i.val →
      given.GivenAddrs.of_loop cidrs list i ⦃ l' =>
        l'.view.val.take cidrs.length = cidrs.val ⦄ := by
  intro n
  induction n with
  | zero =>
    intro list i hn hle hinv
    rw [given.GivenAddrs.of_loop]
    have hge : ¬ i < Slice.len cidrs := by scalar_tac
    have heq : i.val = cidrs.length := by omega
    simp only [hge, ↓reduceIte, WP.spec_ok]
    rw [← heq, hinv, heq]
    exact List.take_length
  | succ n ih =>
    intro list i hn hle hinv
    rw [given.GivenAddrs.of_loop]
    by_cases hlt : i < Slice.len cidrs
    · simp only [hlt, ↓reduceIte]
      have hil : i.val < cidrs.length := by scalar_tac
      step with Slice.index_usize_spec cidrs i hil as ⟨x, hx⟩
      step with Array.update_spec list.view i x (by simp; omega) as ⟨v, hv⟩
      step as ⟨i2, hi2⟩
      apply ih
      · omega
      · omega
      · simp only [hv, hi2, Array.set_val_eq]
        rw [take_set_succ _ _ _ (by simp; omega), hinv, hx,
          ← List.take_succ_eq_append_getElem (by simpa [Slice.length] using hil)]
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have heq : i.val = cidrs.length := by scalar_tac
      rw [← heq, hinv, heq]
      exact List.take_length

private theorem gateway_spec (route : given.GivenRoute) :
    (match route.via_router with
    | .V4 octets => do
      let a ← lift (core.num.U32.from_be_bytes octets)
      let high ← a >>> 24#i32
      let group ← a >>> 28#i32
      ok (route.via_router, (high != 127#u32) && (group != 14#u32))
    | .V6 octets => do
      let a ← lift (core.num.U128.from_be_bytes octets)
      let valid ← routes.is_unicast6 a
      ok (route.via_router, valid)) ⦃ p => p.1 = route.via_router ∧ (p.2 = true ↔ ¬ RefusedGateway route.via_router) ⦄ := by
  cases route.via_router with
  | V4 octets =>
    simp only [lift, bind_ok]
    step as ⟨high, highVal⟩
    step as ⟨group, groupVal⟩
    rw [Nat.shiftRight_eq_div_pow] at highVal groupVal
    simp [RefusedGateway, GroupAddress4, Bool.and_eq_true, bne_iff_ne, UScalar.eq_equiv,
      highVal, groupVal]
  | V6 octets =>
    simp only [lift, bind_ok, routes.is_unicast6]
    step as ⟨high, highVal, _⟩
    rw [Nat.shiftRight_eq_div_pow] at highVal
    simp [RefusedGateway, Bool.and_eq_true, bne_iff_ne, UScalar.eq_equiv, highVal, and_assoc]

private theorem routes_of_loop (routes : Slice given.GivenRoute) (h : routes.length ≤ 8) :
    ∀ (n : Nat) (list : given.GivenRoutes) (i : Usize),
      routes.length - i.val ≤ n → i.val ≤ routes.length →
      list.view.val.take i.val = routes.val.take i.val →
      (∀ r ∈ routes.val.take i.val, ¬ RefusedGateway r.via_router) →
      given.GivenRoutes.of_loop routes list i ⦃ made => match made with
        | none => ∃ r ∈ routes.val, RefusedGateway r.via_router
        | some l' => l'.len.val = routes.length ∧ l'.view.val.take routes.length = routes.val ∧
            ∀ r ∈ routes.val, ¬ RefusedGateway r.via_router ⦄ := by
  intro n
  induction n with
  | zero =>
    intro list i hn hle hinv validPrefix
    rw [given.GivenRoutes.of_loop]
    have hge : ¬ i < Slice.len routes := by scalar_tac
    have heq : i.val = routes.val.length := by simp only [Slice.length] at hn hle; omega
    simp only [hge, ↓reduceIte, WP.spec_ok]
    rw [heq, List.take_length] at hinv validPrefix
    exact ⟨by simp, hinv, validPrefix⟩
  | succ n ih =>
    intro list i hn hle hinv validPrefix
    rw [given.GivenRoutes.of_loop]
    by_cases hlt : i < Slice.len routes
    · simp only [hlt, ↓reduceIte]
      have hil : i.val < routes.length := by scalar_tac
      step with Slice.index_usize_spec routes i hil as ⟨x, hx⟩
      obtain ⟨⟨a, valid⟩, checked, same, accepted⟩ := ok_of_spec (gateway_spec x)
      cases gateway : x.via_router <;>
        simp only [gateway] at checked ⊢ <;> rw [checked, bind_ok]
      all_goals
        simp only at same accepted
        subst a
        change (if valid = true then do
          let view ← Array.update list.view i x
          let next ← i + 1#usize
          given.GivenRoutes.of_loop routes { list with view } next
          else ok none) ⦃ _ ⦄
        split
        · rename_i yes
          step with Array.update_spec list.view i x (by simp; omega) as ⟨v, hv⟩
          step as ⟨i2, hi2⟩
          have next : routes.val.take (i.val + 1) = routes.val.take i.val ++ [x] := by
            rw [hx, ← List.take_succ_eq_append_getElem (by simpa [Slice.length] using hil)]
          apply ih
          · omega
          · omega
          · simp only [hv, hi2, Array.set_val_eq]
            rw [take_set_succ _ _ _ (by simp; omega), hinv, next]
          · rw [hi2, next]
            intro r inside
            rcases List.mem_append.mp inside with before | last
            · exact validPrefix r before
            · rw [List.mem_singleton.mp last]
              exact accepted.mp yes
        · rename_i no
          rw [WP.spec_ok]
          exact ⟨x, hx ▸ List.getElem_mem _, Classical.byContradiction fun good =>
            no (accepted.mpr good)⟩
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have heq : i.val = routes.val.length := by scalar_tac
      rw [heq, List.take_length] at hinv validPrefix
      exact ⟨by simp, hinv, validPrefix⟩

/-- I1. `GivenAddrs.of` refuses more than 8 addresses and keeps at most 8 as
exactly the list given. -/
theorem given_addrs_of_spec (cidrs : Slice given.GivenCidr) :
    (8 < cidrs.length → given.GivenAddrs.of cidrs = ok none) ∧
    (cidrs.length ≤ 8 → ∃ a : given.GivenAddrs, given.GivenAddrs.of cidrs = ok (some a) ∧
      a.len.val = cidrs.length ∧ a.list = cidrs.val) := by
  constructor
  · intro h
    unfold given.GivenAddrs.of
    have hgt : Slice.len cidrs > 8#usize := by scalar_tac
    simp only [addr_count, bind_ok, hgt, ↓reduceIte]
  · intro h
    unfold given.GivenAddrs.of
    have hng : ¬ Slice.len cidrs > 8#usize := by scalar_tac
    simp only [addr_count, bind_ok, hng, ↓reduceIte]
    obtain ⟨l', hl', hview⟩ := ok_of_spec
      (addrs_of_loop cidrs h cidrs.length given.GivenAddrs.NONE 0#usize (by simp) (by simp)
        (by simp))
    rw [hl', bind_ok]
    refine ⟨_, rfl, by simp, ?_⟩
    simp only [given.GivenAddrs.list, Slice.len_val]
    exact hview

/-- A route list is refused exactly when it is too long or contains a refused gateway.
Every other list is kept in order. -/
theorem given_routes_of_spec (routes : Slice given.GivenRoute) :
    (given.GivenRoutes.of routes = ok none ↔
      8 < routes.length ∨ ∃ r ∈ routes.val, RefusedGateway r.via_router) ∧
    (routes.length ≤ 8 → (∀ r ∈ routes.val, ¬ RefusedGateway r.via_router) →
      ∃ r : given.GivenRoutes, given.GivenRoutes.of routes = ok (some r) ∧
        r.len.val = routes.length ∧ r.list = routes.val) := by
  unfold given.GivenRoutes.of
  by_cases long : 8 < routes.length
  · have hgt : Slice.len routes > 8#usize := by scalar_tac
    simp only [route_count, hgt, ↓reduceIte]
    exact ⟨⟨fun _ => .inl long, fun _ => trivial⟩, fun short => absurd long (by omega)⟩
  · have hng : ¬ Slice.len routes > 8#usize := by scalar_tac
    simp only [route_count, hng, ↓reduceIte]
    obtain ⟨made, ran, holds⟩ := ok_of_spec
      (routes_of_loop routes (by omega) routes.length given.GivenRoutes.NONE 0#usize (by simp) (by simp)
        (by simp) (by simp))
    rw [ran]
    cases made with
    | none =>
      obtain ⟨r, inside, invalid⟩ := holds
      exact ⟨⟨fun _ => .inr ⟨r, inside, invalid⟩, fun _ => rfl⟩,
        fun _ valid => absurd invalid (valid r inside)⟩
    | some list =>
      obtain ⟨len, view, valid⟩ := holds
      refine ⟨Iff.intro (fun no => by simp only [ok.injEq, reduceCtorEq] at no) (fun why => ?_),
        fun _ _ => ⟨list, rfl, len, by rw [given.GivenRoutes.list, len, view]⟩⟩
      rcases why with past | ⟨r, inside, invalid⟩
      · exact absurd past long
      · exact absurd invalid (valid r inside)

/-- The first `len` entries of an array of 8, as `&a[..len]` takes them. -/
theorem index_to {T : Type} (a : Std.Array T 8#usize) (len : Usize) (h : len.val ≤ 8) :
    ∃ s, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice T)) a { «end» := len } = ok s ∧
      s.val = a.val.take len.val := by
  have hl : len.val ≤ a.to_slice.length := by simp; omega
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index, hl, ↓reduceIte, ok.injEq,
    exists_eq_left']
  simp [Array.to_slice, List.slice]

/-- I3. `as_slice` gives back the addresses held, whatever the length says: a list has 8 places. -/
theorem given_addrs_as_slice (a : given.GivenAddrs) :
    ∃ s, given.GivenAddrs.as_slice a = ok s ∧ s.val = a.list := by
  unfold given.GivenAddrs.as_slice
  simp only [addr_count, bind_ok]
  by_cases hlt : a.len < 8#usize
  · simp only [hlt, ↓reduceIte, bind_ok]
    exact index_to a.view a.len (by scalar_tac)
  · have all : a.list = a.view.val.take (8#usize : Usize).val := by
      have size : a.view.val.length = 8 := a.view.property
      rw [given.GivenAddrs.list, List.take_of_length_le (by scalar_tac), List.take_of_length_le (by simp)]
    simp only [hlt, ↓reduceIte, bind_ok, all]
    exact index_to a.view 8#usize (by simp)

/-- I4. `as_slice` gives back the routes held, whatever the length says: a list has 8 places. -/
theorem given_routes_as_slice (r : given.GivenRoutes) :
    ∃ s, given.GivenRoutes.as_slice r = ok s ∧ s.val = r.list := by
  unfold given.GivenRoutes.as_slice
  simp only [route_count]
  by_cases hlt : r.len < 8#usize
  · simp only [hlt, ↓reduceIte, bind_ok]
    exact index_to r.view r.len (by scalar_tac)
  · have all : r.list = r.view.val.take (8#usize : Usize).val := by
      have size : r.view.val.length = 8 := r.view.property
      rw [given.GivenRoutes.list, List.take_of_length_le (by scalar_tac), List.take_of_length_le (by simp)]
    simp only [hlt, ↓reduceIte, bind_ok, all]
    exact index_to r.view 8#usize (by simp)

end IpGiven
