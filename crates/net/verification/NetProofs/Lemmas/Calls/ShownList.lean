import NetProofs.Lemmas.Calls.Base

/-! # The lists `net` shows a user

The user reads an address or a route in `net`'s type. These are the
conversions from the stack's, field by field, and the list `net` makes of the
stack's. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace NetCalls

/-- An address of the stack as the user reads it: the same family, the same octets. -/
def shownAddress : addresses.Address → fictionet_net.wire.IpAddress
  | .V4 octets => .Ipv4 { octets }
  | .V6 octets => .Ipv6 { octets }

/-- An address and its prefix length as the user reads them. -/
def shownCidr (cidr : fictionet_layer_ip.given.GivenCidr) : fictionet_net.wire.IpCidr :=
  { address := shownAddress cidr.address, prefix_len := cidr.prefix_len }

/-- A route as the user reads it: its network, its router, and its two
optional times. -/
def shownRoute (route : fictionet_layer_ip.given.GivenRoute) : fictionet_net.iface.types.Route :=
  { cidr := shownCidr route.cidr
    via_router := shownAddress route.via_router
    preferred_until := route.preferred_until.map fun micros => { micros }
    expires_at := route.expires_at.map fun micros => { micros } }

theorem ip_of_eq (a : addresses.Address) : fictionet_net.iface.ip_of a = ok (shownAddress a) := by
  cases a <;> simp [fictionet_net.iface.ip_of, shownAddress, fictionet_net.core.net.ip_addr.Ipv4Addr.from_octets,
    fictionet_net.core.net.ip_addr.Ipv6Addr.from_octets]

theorem cidr_of_eq (cidr : fictionet_layer_ip.given.GivenCidr) : fictionet_net.iface.cidr_of cidr = ok (shownCidr cidr) := by
  simp [fictionet_net.iface.cidr_of, ip_of_eq, fictionet_net.wire.IpCidr.of_parts, shownCidr]

theorem instant_of_eq (t : Option I64) : fictionet_net.iface.instant_of t = ok (t.map fun micros => { micros }) := by
  cases t <;> simp [fictionet_net.iface.instant_of, time.Instant.from_micros]

theorem route_of_eq (route : fictionet_layer_ip.given.GivenRoute) :
    fictionet_net.iface.route_of route = ok (shownRoute route) := by
  simp [fictionet_net.iface.route_of, cidr_of_eq, ip_of_eq, instant_of_eq, shownRoute]

/-- A loop that converts each entry and puts it at the end of a list with room
for all of them returns the list with every entry added, in order. `held` is
what a list holds. -/
theorem push_loop {α β L : Type} (held : L → List β) (convert : α → β) (most : Nat)
    (loop : core.slice.iter.Iter α → L → Result L) (push : L → β → Result (core.result.Result Unit β × L))
    (ends : ∀ iter rest list, core.slice.iter.IteratorSliceIter.next iter = ok (none, rest) → loop iter list = ok list)
    (goes : ∀ iter rest list entry took next, core.slice.iter.IteratorSliceIter.next iter = ok (some entry, rest) →
      push list (convert entry) = ok (took, next) → loop iter list = loop rest next)
    (pushed : ∀ list entry, (held list).length < most → ∃ took next, push list entry = ok (took, next) ∧
      held next = held list ++ [entry])
    (iter : core.slice.iter.Iter α) (list : L)
    (room : (held list).length + (iter.slice.val.length - iter.i) ≤ most) :
    ∃ full, loop iter list = ok full ∧ held full = held list ++ (iter.slice.val.drop iter.i).map convert := by
  have len_eq : iter.slice.len.val = iter.slice.val.length := by simp
  induction left : iter.slice.val.length - iter.i generalizing iter list with
  | zero =>
    have stop : core.slice.iter.IteratorSliceIter.next iter = ok (none, iter) := by
      rw [core.slice.iter.IteratorSliceIter.next, dite_eq_right (by omega)]
    refine ⟨list, ends _ _ _ stop, ?_⟩
    rw [List.drop_eq_nil_of_le (by omega), List.map_nil, List.append_nil]
  | succ left ih =>
    have more : iter.i < iter.slice.val.length := by omega
    have step : core.slice.iter.IteratorSliceIter.next iter =
        ok (some iter.slice.val[iter.i], { iter with i := iter.i + 1 }) := by
      rw [core.slice.iter.IteratorSliceIter.next, dite_eq_left (by omega)]; rfl
    obtain ⟨_, next, run, holds⟩ := pushed list (convert iter.slice.val[iter.i]) (by omega)
    obtain ⟨full, rest, all⟩ := ih { iter with i := iter.i + 1 } next
      (by simp only [holds, List.length_append, List.length_singleton]; omega) len_eq (by simp only; omega)
    refine ⟨full, (goes _ _ _ _ _ _ step run).trans rest, ?_⟩
    rw [all, holds, List.drop_eq_getElem_cons more, List.map_cons, List.append_assoc, List.singleton_append]

/-- The first `len` places of an array, read as a slice. -/
theorem read_places {β : Type} {n : Usize} (view : Array β n) (len : Usize) (within : len.val ≤ n.val) :
    ∃ s, core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice β) (Array.to_slice view) { «end» := len } =
      ok (some s) ∧ s.val = view.val.take len.val := by
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get, Array.to_slice, Slice.length,
    Slice.from_val]
  rw [ite_eq_left (by simp only [Array.property]; omega)]
  exact ⟨_, rfl, by simp only [Slice.from_val, List.slice_zero_j]⟩

/-- Writing the place after the first `len` adds the entry to them. -/
theorem write_place {β : Type} {n : Usize} (view : Array β n) (len : Usize) (entry : β) (room : len.val < n.val) :
    ∃ next, Array.update view len entry = ok next ∧
      next.val.take (len.val + 1) = view.val.take len.val ++ [entry] := by
  have here : len.val < view.val.length := by simp only [Array.property]; omega
  refine ⟨view.set len entry, by simp only [Array.update, Array.getElem?_Usize_eq, List.getElem?_eq_getElem here]; rfl, ?_⟩
  rw [List.take_succ_eq_append_getElem (by simpa using here)]
  simp [List.take_set_of_le]

end NetCalls
