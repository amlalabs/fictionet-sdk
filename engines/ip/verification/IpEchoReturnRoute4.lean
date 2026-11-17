import IpEchoContext4
import IpEchoAssembly4
import IpEchoKinds4
import IpEchoEncoded
import IpEchoContext4

namespace IpSpec.Interface

open FictionetSpec.Ip

theorem routeChunk_meaning (kind : UInt8) (route : List (BitVec 32))
    (recognized : kind.toNat = 131 ∨ kind.toNat = 137)
    (small : (routeChunk kind route).length ≤ 40) :
    optionBytesMeaning4 (routeChunk kind route) =
      if kind.toNat = 131 then .looseSourceRoute 4 route else .strictSourceRoute 4 route := by
  have size := routeChunk_length kind route
  have bound : 3 + 4 * route.length < 256 := by omega
  simpa [optionBytesMeaning4, routeChunk, byteAt, Nat.mod_eq_of_lt bound]
    using decode_source_route kind.toNat route recognized

/-- Derive the protocol's complete return route from received request options
and the actual route builder and emitted semantic option list. -/
theorem echo_return_route (c : Control) (request out : Ipv4Datagram) (peerLength : c.source.length = 4)
    (peer : request.header.src = addr4 c.source)
    (framed : (frameIpv4Options 20 ((header4 c.header).drop 20)).error = none)
    (routes : request.header.options.filter Ipv4Option.isSourceRoute =
      framedSourceRoutes 20 ((header4 c.header).drop 20))
    (closed : ¬ Ipv4IncompleteSourceRoute request)
    (small : (returnRoute4 c).2.flatten.length ≤ 40)
    (destination : out.header.dst = addr4 (returnRoute4 c).1)
    (options : out.header.options.filter Ipv4Option.isSourceRoute =
      (returnRoute4 c).2.map optionBytesMeaning4) :
    ReturnRouteRule request out := by
  have builder := returnRoute4_request c request framed routes
  cases selected : request.header.options.find? Ipv4Option.isSourceRoute with
  | none => simpa [ReturnRouteRule, selected, builder, peer] using destination
  | some option =>
    have sourceKind := List.find?_some selected
    have complete := complete_return_route request closed option selected
    cases option <;> simp only [Ipv4Option.isSourceRoute, Bool.false_eq_true] at sourceKind
    case looseSourceRoute pointer recorded =>
      rw [selected] at builder
      simp only at builder
      obtain ⟨dst, returned, relation, wireDestination, wireOptions⟩ :=
        return_route_bytes_sound c.source peerLength 131 recorded
      have short : (routeChunk 131 returned).length ≤ 40 := by
        rw [builder, wireOptions] at small
        simpa [routeChunk] using small
      have encodedRoute := routeChunk_meaning 131 returned (by decide) short
      have member : Ipv4Option.looseSourceRoute 4 returned ∈ out.header.options := by
        have among : Ipv4Option.looseSourceRoute 4 returned ∈
            out.header.options.filter Ipv4Option.isSourceRoute := by
          rw [options, builder, wireOptions]
          simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
          change Ipv4Option.looseSourceRoute 4 returned = optionBytesMeaning4 (routeChunk 131 returned)
          simpa only [UInt8.reduceToNat, Nat.reduceEqDiff, ite_true] using encodedRoute.symm
        exact (List.mem_filter.mp among).1
      simp only [ReturnRouteRule, selected]
      refine ⟨complete, dst, returned, ?_, ?_, member⟩
      · simpa only [peer] using relation
      · rw [destination, builder, wireDestination, addr4_natBytes]
    case strictSourceRoute pointer recorded =>
      rw [selected] at builder
      simp only at builder
      obtain ⟨dst, returned, relation, wireDestination, wireOptions⟩ :=
        return_route_bytes_sound c.source peerLength 137 recorded
      have short : (routeChunk 137 returned).length ≤ 40 := by
        rw [builder, wireOptions] at small
        simpa [routeChunk] using small
      have encodedRoute := routeChunk_meaning 137 returned (by decide) short
      have member : Ipv4Option.strictSourceRoute 4 returned ∈ out.header.options := by
        have among : Ipv4Option.strictSourceRoute 4 returned ∈
            out.header.options.filter Ipv4Option.isSourceRoute := by
          rw [options, builder, wireOptions]
          simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
          change Ipv4Option.strictSourceRoute 4 returned = optionBytesMeaning4 (routeChunk 137 returned)
          simpa only [UInt8.reduceToNat, Nat.reduceEqDiff, ite_false] using encodedRoute.symm
        exact (List.mem_filter.mp among).1
      simp only [ReturnRouteRule, selected]
      refine ⟨complete, dst, returned, ?_, ?_, member⟩
      · simpa only [peer] using relation
      · rw [destination, builder, wireDestination, addr4_natBytes]

#print axioms routeChunk_meaning
#print axioms echo_return_route

end IpSpec.Interface
