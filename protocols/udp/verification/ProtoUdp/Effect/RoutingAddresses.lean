module

public import FictionetProtoUdp.Groups.datagram_routing_addresses
import Library
import all FictionetProtoUdp.Groups.datagram_routing_addresses

/-! # `datagram::routing_addresses`, the one place proofs read it

`routing_addresses` replaces an IPv6 destination address with the last entry of
`route` when `segments_left` is nonzero and `route` is non-empty, leaving all
other cases unchanged.

`routing_addresses_effect` states all four outcomes as `RoutingAddressesRun`.
This is the only file that unfolds `datagram.routing_addresses`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_udp

set_option autoImplicit false

namespace ProtoUdpEffect

/-- What a run of `datagram::routing_addresses` answers. -/
inductive RoutingAddressesRun (addresses : datagram.Addresses)
    (route : Slice (Std.Array U8 16#usize)) (segments_left : Usize) :
    datagram.Addresses → Prop
  | zero_segments
      (is_zero : segments_left = 0#usize) :
      RoutingAddressesRun addresses route segments_left addresses
  | empty_route
      (nonzero : segments_left ≠ 0#usize)
      (is_empty : core.slice.Slice.is_empty route = ok true) :
      RoutingAddressesRun addresses route segments_left addresses
  | v4 {source destination : Std.Array U8 4#usize}
      (is_v4 : addresses = .V4 source destination)
      (nonzero : segments_left ≠ 0#usize)
      (non_empty : core.slice.Slice.is_empty route = ok false) :
      RoutingAddressesRun addresses route segments_left addresses
  | v6 {source destination final_dst : Std.Array U8 16#usize} {last_idx : Usize}
      (is_v6 : addresses = .V6 source destination)
      (nonzero : segments_left ≠ 0#usize)
      (non_empty : core.slice.Slice.is_empty route = ok false)
      (last_entry : Slice.len route - 1#usize = ok last_idx ∧
        Slice.index_usize route last_idx = ok final_dst) :
      RoutingAddressesRun addresses route segments_left (.V6 source final_dst)

theorem routing_addresses_to_run {addresses out : datagram.Addresses}
    {route : Slice (Std.Array U8 16#usize)} {segments_left : Usize}
    (h : datagram.routing_addresses addresses route segments_left = ok out) :
    RoutingAddressesRun addresses route segments_left out := by
  unfold datagram.routing_addresses at h
  by_cases hz : segments_left = 0#usize
  · simp only [hz, ↓reduceIte, Result.ok.injEq] at h
    subst h
    exact .zero_segments hz
  · simp only [hz, ↓reduceIte] at h
    obtain ⟨b, hb, h1⟩ := Library.bind_ok_inv h
    cases b with
    | true =>
      simp only [↓reduceIte, Result.ok.injEq] at h1
      subst h1
      exact .empty_route hz hb
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
      cases ha : addresses with
      | V4 source destination =>
        rw [ha] at h1
        have hout := Result.ok.injEq.mp h1
        subst hout
        exact .v4 rfl hz hb
      | V6 source destination =>
        rw [ha] at h1
        dsimp only at h1
        obtain ⟨i1, hi1, h2⟩ := Library.bind_ok_inv h1
        obtain ⟨a, ha2, hret⟩ := Library.bind_ok_inv h2
        have hout := Result.ok.injEq.mp hret
        subst hout
        exact .v6 rfl hz hb ⟨hi1, ha2⟩

theorem routing_addresses_of_run {addresses out : datagram.Addresses}
    {route : Slice (Std.Array U8 16#usize)} {segments_left : Usize}
    (run : RoutingAddressesRun addresses route segments_left out) :
    datagram.routing_addresses addresses route segments_left = ok out := by
  unfold datagram.routing_addresses
  match run with
  | .zero_segments (is_zero := hz) =>
    simp only [hz, ↓reduceIte]
  | .empty_route (nonzero := hnz) (is_empty := he) =>
    simp only [hnz, ↓reduceIte]
    rw [he, bind_ok]
    simp only [↓reduceIte]
  | .v4 (is_v4 := ha) (nonzero := hnz) (non_empty := hne) =>
    simp only [hnz, ↓reduceIte]
    rw [hne, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte, ha]
  | .v6 (is_v6 := ha) (nonzero := hnz) (non_empty := hne) (last_entry := hl) =>
    simp only [hnz, ↓reduceIte]
    rw [hne, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte, ha]
    rw [hl.1, bind_ok, hl.2, bind_ok]

/-- `datagram::routing_addresses` returns `out` if and only if a
`RoutingAddressesRun` yields `out`. -/
theorem routing_addresses_effect (addresses : datagram.Addresses)
    (route : Slice (Std.Array U8 16#usize)) (segments_left : Usize) (out : datagram.Addresses) :
    datagram.routing_addresses addresses route segments_left = ok out ↔
      RoutingAddressesRun addresses route segments_left out :=
  ⟨routing_addresses_to_run, routing_addresses_of_run⟩

end ProtoUdpEffect
