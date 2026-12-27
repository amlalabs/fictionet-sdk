import NetProofs.Lemmas.Calls.Base
import StackProofs.Effect.Time.TotalMicros

/-! # The lists `net` hands the stack

The stack keeps an address or a route in its own type. These are the
conversions, field by field, and the list `net` makes of the user's. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace NetCalls

/-- An address for the stack: the same family, the same octets (4 or 16). -/
def givenAddress : fictionet_net.wire.IpAddress → addresses.Address
  | .Ipv4 a => .V4 a.octets
  | .Ipv6 a => .V6 a.octets

/-- An address and its prefix length for the stack. -/
def givenCidr (cidr : fictionet_net.wire.IpCidr) : fictionet_layer_ip.given.GivenCidr :=
  { address := givenAddress cidr.address, prefix_len := cidr.prefix_len }

/-- A route for the stack: its network, its router, and its two optional
times in microseconds. -/
def givenRoute (route : fictionet_net.iface.types.Route) : fictionet_layer_ip.given.GivenRoute :=
  { cidr := givenCidr route.cidr
    via_router := givenAddress route.via_router
    preferred_until := route.preferred_until.map (·.micros)
    expires_at := route.expires_at.map (·.micros) }

theorem address_of_eq (a : fictionet_net.wire.IpAddress) : fictionet_net.iface.address_of a = ok (givenAddress a) := by
  cases a <;> simp [fictionet_net.iface.address_of, givenAddress, fictionet_net.core.net.ip_addr.Ipv4Addr.impl.octets,
    fictionet_net.core.net.ip_addr.Ipv6Addr.impl.octets]

theorem given_of_eq (cidr : fictionet_net.wire.IpCidr) : fictionet_net.iface.given_of cidr = ok (givenCidr cidr) := by
  simp [fictionet_net.iface.given_of, address_of_eq, givenCidr, fictionet_net.wire.IpCidr.impl.address,
    fictionet_net.wire.IpCidr.impl.prefix_len]

theorem micros_of_eq (t : Option time.Instant) : fictionet_net.iface.micros_of t = ok (t.map (·.micros)) := by
  cases t <;> simp [fictionet_net.iface.micros_of, StackTime.total_micros_eq]

theorem given_route_of_eq (route : fictionet_net.iface.types.Route) :
    fictionet_net.iface.given_route_of route = ok (givenRoute route) := by
  simp [fictionet_net.iface.given_route_of, given_of_eq, address_of_eq, micros_of_eq, givenRoute]

/-- The first `most` entries of the user's list, each converted, in order. -/
def firstOf {α β : Type} (most : Usize) (convert : α → β) (entries : Slice α) : Slice β :=
  .from ((entries.val.take most.val).map convert) (by
    have := entries.property
    simp only [List.length_map, List.length_take]; omega)

theorem firstOf_val {α β : Type} (most : Usize) (convert : α → β) (entries : Slice α) :
    (firstOf most convert entries).val = (entries.val.take most.val).map convert := by
  simp [firstOf]

/-- A list of up to `most` entries is handed over whole. -/
theorem firstOf_whole {α β : Type} {most : Usize} (convert : α → β) {entries : Slice α}
    (fits : entries.length ≤ most.val) : (firstOf most convert entries).val = entries.val.map convert := by
  rw [firstOf_val, List.take_of_length_le fits]

/-- Cut one past `holds`, a list is too long for the stack exactly when the
user's was. -/
theorem firstOf_too_long {α β : Type} {most : Usize} (convert : α → β) (entries : Slice α) {holds : Nat}
    (one_more : most.val = holds + 1) :
    holds < (firstOf most convert entries).length ↔ holds < entries.length := by
  simp only [Slice.length, firstOf_val, List.length_map, List.length_take]; omega

/-- A loop that converts `entries[at]` into `list[at]` up to `count` returns,
with the first `count` entries converted in order. -/
theorem fill_loop {α β : Type} {n : Usize} (entries : Slice α) (convert : α → β) (count : Usize)
    (loop : Array β n → Usize → Result (Array β n))
    (body : ∀ list at_, loop list at_ = if at_ < count then do
        let entry ← Slice.index_usize entries at_
        let list ← Array.update list at_ (convert entry)
        let next ← at_ + 1#usize
        loop list next
      else ok list)
    (given : count.val ≤ entries.length) (room : count.val ≤ n.val) (list : Array β n) (at_ : Usize)
    (below : at_.val ≤ count.val) (done : list.val.take at_.val = (entries.val.take at_.val).map convert) :
    ∃ filled, loop list at_ = ok filled ∧ filled.val.take count.val = (entries.val.take count.val).map convert := by
  induction left : count.val - at_.val generalizing list at_ with
  | zero =>
    have same : at_.val = count.val := by omega
    refine ⟨list, ?_, same ▸ done⟩
    rw [body, ite_eq_right (by scalar_tac)]
  | succ left ih =>
    have more : at_.val < count.val := by omega
    have inUser : at_.val < entries.val.length := Nat.lt_of_lt_of_le more given
    have inList : at_.val < list.val.length := by simp only [Array.property]; omega
    have read : Slice.index_usize entries at_ = ok entries.val[at_.val] := by
      simp [Slice.index_usize, inUser]
    have wrote : Array.update list at_ (convert entries.val[at_.val]) = ok (list.set at_ (convert entries.val[at_.val])) :=
      by simp only [Array.update, Array.getElem?_Usize_eq, List.getElem?_eq_getElem inList]; rfl
    obtain ⟨next, added, next_val⟩ :=
      Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
    replace next_val : next.val = at_.val + 1 := by simpa using next_val
    rw [body, ite_eq_left (by scalar_tac), read, Std.bind_ok, wrote, Std.bind_ok, added, Std.bind_ok]
    refine ih _ next (by omega) ?_ (by omega)
    rw [next_val, List.take_succ_eq_append_getElem inUser, List.map_append, ← done,
      List.take_succ_eq_append_getElem (by simpa using inList)]
    simp [List.take_set_of_le]

/-- Reading back the first `count` places gives the list for the stack. -/
theorem read_back {α β : Type} {n : Usize} {convert : α → β} {entries : Slice α} {count : Usize} {filled : Array β n}
    (counted : count.val = min entries.length n.val)
    (holds : filled.val.take count.val = (entries.val.take count.val).map convert) :
    core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice β) (Array.to_slice filled) { «end» := count } =
      ok (some (firstOf n convert entries)) := by
  have same : (filled.val.slice 0 count.val) = (entries.val.take n.val).map convert := by
    rw [List.slice_zero_j, holds, counted, List.take_eq_take_iff.mpr]
    simp only [Slice.length]; omega
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get, Array.to_slice, Slice.length,
    Slice.from_val, firstOf]
  rw [ite_eq_left (by simp only [Array.property]; omega)]
  simp only [same]

end NetCalls
