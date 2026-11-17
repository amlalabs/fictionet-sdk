import IpEchoOptions
import IpStampRoutes
import IpIcmpResponder

namespace IpSpec.Interface

open FictionetSpec.Ip

theorem specific4_length (cfg : Config) (valid : cfg.Valid) (destination source : List UInt8)
    (length : destination.length = 4) (chosen : SpecDest cfg false destination (some source)) :
    source.length = 4 := by
  simp only [SpecDest, Bool.false_eq_true, ite_false] at chosen
  split at chosen
  · exact (valid.local4 source (chosen.1 source rfl)).1
  · have same : source = destination := Option.some.inj chosen
    rw [same]
    exact length

/-- The actual received IPv4 control retains precisely the request's source
routes after this host updates Timestamp options. All framing and route facts
come from header reception, rather than an extra caller assertion. -/
theorem received4_whole_routes (cfg : Config) (valid : cfg.Valid) (now : Nat)
    (p : List UInt8) (broadcast : Bool) (specific : List UInt8)
    (wellFormed : WellFormed4 p) (addressed : Addressed4 cfg p broadcast) (clean : Clean4 p)
    (chosen : SpecDest cfg false (destination4 (header4 p)) (some specific))
    (accepted : ValidIcmp (control4 (stampHeader4 now (some specific) (header4 p))
      (payload4 p) false (some specific))) :
    let control := control4 (stampHeader4 now (some specific) (header4 p))
      (payload4 p) false (some specific)
    ∃ request, ipv4Meaning p = some request ∧ Received4 cfg control request specific ∧
      (frameIpv4Options 20 ((header4 control.header).drop 20)).error = none ∧
      request.header.options.filter Ipv4Option.isSourceRoute =
        framedSourceRoutes 20 ((header4 control.header).drop 20) ∧
      ¬ Ipv4IncompleteSourceRoute request := by
  obtain ⟨request, meaning, received⟩ := received4_whole cfg valid now p broadcast specific
    wellFormed addressed clean chosen accepted
  obtain ⟨long, version, ihl, total, fits, checksum⟩ := wellFormed
  have headerLength : (header4 p).length = v4Ihl p * 4 := by
    simp only [header4, List.length_take]
    omega
  have headerLong : 20 ≤ (header4 p).length := by omega
  have headerIhl : v4Ihl (header4 p) = v4Ihl p := by
    change byteAt (p.take (v4Ihl p * 4)) 0 % 16 = byteAt p 0 % 16
    rw [byteAt_take p (v4Ihl p * 4) 0 (by omega)]
  have exactHeader : (header4 p).length = v4Ihl (header4 p) * 4 := by
    rw [headerLength, headerIhl]
  have destinationLength : (destination4 (header4 p)).length = 4 := by
    simp only [destination4, slice, List.length_take, List.length_drop]
    omega
  have sourceLength := specific4_length cfg valid _ specific destinationLength chosen
  have stamp := stampHeader4_routes now specific (header4 p) sourceLength headerLong
    exactHeader clean.1
  obtain ⟨stampedLength, fixedHeader, headerExact, framed, routes⟩ := stamp
  obtain ⟨request', options, meaning', interpreted, optionMeanings, _, _⟩ :=
    meaning4 p ⟨long, version, ihl, total, fits, checksum⟩ clean.1
  have same : request' = request := Option.some.inj (meaning'.symm.trans meaning)
  subst request'
  have original : request.header.options.filter Ipv4Option.isSourceRoute =
      framedSourceRoutes 20 ((header4 p).drop 20) := by
    rw [optionMeanings, interpreted_options _ false _ interpreted]
    simp [framedSourceRoutes, List.map_map, Function.comp_def]
  refine ⟨request, meaning, received, ?_, ?_, ?_⟩
  · change (frameIpv4Options 20 ((header4 (stampHeader4 now (some specific) (header4 p))).drop 20)).error = none
    rw [headerExact]
    exact framed
  · change request.header.options.filter Ipv4Option.isSourceRoute =
      framedSourceRoutes 20 ((header4 (stampHeader4 now (some specific) (header4 p))).drop 20)
    rw [headerExact, routes]
    exact original
  · intro incomplete
    have opened := (routeOpen4_iff p ⟨long, version, ihl, total, fits, checksum⟩
      clean.1 request meaning).mpr incomplete
    rw [clean.2] at opened
    cases opened

/-- Turn the received-control provenance into the route builder's selected
request option. This equality preserves both loose and strict route kinds. -/
theorem returnRoute4_request (c : Control) (request : Ipv4Datagram)
    (framed : (frameIpv4Options 20 ((header4 c.header).drop 20)).error = none)
    (routes : request.header.options.filter Ipv4Option.isSourceRoute =
      framedSourceRoutes 20 ((header4 c.header).drop 20)) :
    returnRoute4 c =
      match request.header.options.find? Ipv4Option.isSourceRoute with
      | some (.looseSourceRoute _ route) => returnRouteBytes4 c.source 131 route
      | some (.strictSourceRoute _ route) => returnRouteBytes4 c.source 137 route
      | _ => (c.source, []) := by
  have selected := congrArg List.head? routes
  simp only [framedSourceRoutes, List.head?_filter] at selected
  rw [returnRoute4_interpreted c framed, ← selected]
  rfl

/-- A locally delivered request has a completed recorded route. -/
theorem complete_return_route (request : Ipv4Datagram)
    (closed : ¬ Ipv4IncompleteSourceRoute request) (option : Ipv4Option)
    (selected : request.header.options.find? Ipv4Option.isSourceRoute = some option) :
    match option with
    | .looseSourceRoute pointer route | .strictSourceRoute pointer route => routeLen route < pointer
    | _ => False := by
  have member := List.mem_of_find?_eq_some selected
  have kind := List.find?_some selected
  cases option <;> simp only [Ipv4Option.isSourceRoute, Bool.false_eq_true] at kind
  all_goals
    by_contra incomplete
    apply closed
    exact ⟨_, member, by simp [Ipv4Option.incompleteRoute]; omega⟩

#print axioms received4_whole_routes
#print axioms returnRoute4_request
#print axioms complete_return_route

end IpSpec.Interface
