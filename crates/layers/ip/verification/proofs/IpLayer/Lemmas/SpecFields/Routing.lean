import Ip.Spec.Routing

/-! # Named views of `rfc/ip` routing and source selection

Views of the found case of `LongestPrefixRoute4`/`LongestPrefixRoute6`,
`Rfc6724SourceSelect6` and `SourceSelect4`, and of `AnyIpAccepts4`/`AnyIpAccepts6`.
Each view is a structure with one named field per conjunct of the spec's
definition, in the spec's order and with the spec's text, the witness as a
parameter, and the theorems between them; proofs read the facts by name. -/

set_option autoImplicit false

namespace FictionetSpec.Ip

/-- The route `r` that `LongestPrefixRoute4 routes dst now (some gw)` names, by name. -/
structure LongestPrefixRoute4Best (routes : List StaticRoute4) (dst : BitVec 32) (now : Nat)
    (gw : BitVec 32) (r : StaticRoute4) : Prop where
  mem : r ∈ routes
  route_matches : routeMatches4 now dst r
  gateway_eq : r.gateway = gw
  longest : ∀ r' ∈ routes, routeMatches4 now dst r' → r'.prefixLen ≤ r.prefixLen

/-- `LongestPrefixRoute4` with a gateway, read by name. -/
theorem LongestPrefixRoute4.best {routes : List StaticRoute4} {dst : BitVec 32} {now : Nat}
    {gw : BitVec 32} (hview : LongestPrefixRoute4 routes dst now (some gw)) :
    ∃ r, LongestPrefixRoute4Best routes dst now gw r := by
  obtain ⟨r, x_mem, x_route_matches, x_gateway_eq, x_longest⟩ := hview
  exact ⟨r, x_mem, x_route_matches, x_gateway_eq, x_longest⟩

/-- `LongestPrefixRoute4` with a gateway, from its named facts. -/
theorem LongestPrefixRoute4Best.spec {routes : List StaticRoute4} {dst : BitVec 32} {now : Nat}
    {gw : BitVec 32} {r : StaticRoute4} (hview : LongestPrefixRoute4Best routes dst now gw r) :
    LongestPrefixRoute4 routes dst now (some gw) := by
  obtain ⟨x_mem, x_route_matches, x_gateway_eq, x_longest⟩ := hview
  exact ⟨r, x_mem, x_route_matches, x_gateway_eq, x_longest⟩

/-- The route `r` that `LongestPrefixRoute6 routes dst now (some gw)` names, by name. -/
structure LongestPrefixRoute6Best (routes : List StaticRoute6) (dst : BitVec 128) (now : Nat)
    (gw : BitVec 128) (r : StaticRoute6) : Prop where
  mem : r ∈ routes
  route_matches : routeMatches6 now dst r
  gateway_eq : r.gateway = gw
  longest : ∀ r' ∈ routes, routeMatches6 now dst r' → r'.prefixLen ≤ r.prefixLen

/-- `LongestPrefixRoute6` with a gateway, read by name. -/
theorem LongestPrefixRoute6.best {routes : List StaticRoute6} {dst : BitVec 128} {now : Nat}
    {gw : BitVec 128} (hview : LongestPrefixRoute6 routes dst now (some gw)) :
    ∃ r, LongestPrefixRoute6Best routes dst now gw r := by
  obtain ⟨r, x_mem, x_route_matches, x_gateway_eq, x_longest⟩ := hview
  exact ⟨r, x_mem, x_route_matches, x_gateway_eq, x_longest⟩

/-- `LongestPrefixRoute6` with a gateway, from its named facts. -/
theorem LongestPrefixRoute6Best.spec {routes : List StaticRoute6} {dst : BitVec 128} {now : Nat}
    {gw : BitVec 128} {r : StaticRoute6} (hview : LongestPrefixRoute6Best routes dst now gw r) :
    LongestPrefixRoute6 routes dst now (some gw) := by
  obtain ⟨x_mem, x_route_matches, x_gateway_eq, x_longest⟩ := hview
  exact ⟨r, x_mem, x_route_matches, x_gateway_eq, x_longest⟩

/-- The candidate `s` that `Rfc6724SourceSelect6 cands dst (some addr)` names, by name. -/
structure Rfc6724SourceSelect6Best (cands : List Ip6Candidate) (dst : BitVec 128)
    (addr : BitVec 128) (s : Ip6Candidate) : Prop where
  mem : s ∈ cands
  valid : rfc6724CandidateValid6 s
  address_eq : s.address = addr
  most_preferred : ∀ c ∈ cands, rfc6724CandidateValid6 c → ¬ Rfc6724Prefer6 c s dst

/-- `Rfc6724SourceSelect6` with an address, from its named facts. -/
theorem Rfc6724SourceSelect6Best.spec {cands : List Ip6Candidate} {dst : BitVec 128}
    {addr : BitVec 128} {s : Ip6Candidate} (hview : Rfc6724SourceSelect6Best cands dst addr s) :
    Rfc6724SourceSelect6 cands dst (some addr) := by
  obtain ⟨x_mem, x_valid, x_address_eq, x_most_preferred⟩ := hview
  exact ⟨s, x_mem, x_valid, x_address_eq, x_most_preferred⟩

/-- The candidate `s` of the third clause of `SourceSelect4 cands dst (some addr)`, by name. -/
structure SourceSelect4Best (cands : List Ip4Candidate) (dst : BitVec 32) (addr : BitVec 32)
    (s : Ip4Candidate) : Prop where
  mem : s ∈ cands
  prefix_matches : ip4PrefixMatches dst s
  address_eq : s.address = addr
  longest : ∀ c ∈ cands, ip4PrefixMatches dst c → c.prefixLen ≤ s.prefixLen

/-- The third clause's conclusion of `SourceSelect4`, from its named facts. -/
theorem SourceSelect4Best.spec {cands : List Ip4Candidate} {dst : BitVec 32} {addr : BitVec 32}
    {s : Ip4Candidate} (hview : SourceSelect4Best cands dst addr s) :
    ∃ s ∈ cands, ip4PrefixMatches dst s ∧ s.address = addr ∧
      ∀ c ∈ cands, ip4PrefixMatches dst c → c.prefixLen ≤ s.prefixLen := by
  obtain ⟨x_mem, x_prefix_matches, x_address_eq, x_longest⟩ := hview
  exact ⟨s, x_mem, x_prefix_matches, x_address_eq, x_longest⟩

/-- What an accepted `AnyIpAccepts4` destination meets (the first clause's conclusion), by name. -/
structure AnyIpAccepted4 (anyIp : Bool) (ownAddrs : List (BitVec 32))
    (routes : List StaticRoute4) (dst : BitVec 32) (now : Nat) (linkBroadcast : Bool) : Prop where
  any_ip : anyIp = true
  not_link_broadcast : linkBroadcast = false
  unicast : validUnicast4 dst
  routed_own : ∃ gw, LongestPrefixRoute4 routes dst now (some gw) ∧ gw ∈ ownAddrs

/-- When `AnyIpAccepts4` must accept (the second clause's premise), by name. -/
structure AnyIpQualifies4 (anyIp : Bool) (ownAddrs : List (BitVec 32))
    (routes : List StaticRoute4) (dst : BitVec 32) (now : Nat) (linkBroadcast : Bool) : Prop where
  any_ip : anyIp = true
  not_link_broadcast : linkBroadcast = false
  unicast : validUnicast4 dst
  routed : ∃ gw, LongestPrefixRoute4 routes dst now (some gw)
  routes_own : ∀ gw, LongestPrefixRoute4 routes dst now (some gw) → gw ∈ ownAddrs

/-- `AnyIpAccepts4`, by name. -/
structure AnyIpAccepts4Fields (anyIp : Bool) (ownAddrs : List (BitVec 32))
    (routes : List StaticRoute4) (dst : BitVec 32) (now : Nat)
    (linkBroadcast : Bool) (accepted : Bool) : Prop where
  accepted_facts : accepted = true → AnyIpAccepted4 anyIp ownAddrs routes dst now linkBroadcast
  accepted_of : AnyIpQualifies4 anyIp ownAddrs routes dst now linkBroadcast → accepted = true

/-- `AnyIpAccepts4`, from its named facts. -/
theorem AnyIpAccepts4Fields.spec {anyIp : Bool} {ownAddrs : List (BitVec 32)}
    {routes : List StaticRoute4} {dst : BitVec 32} {now : Nat} {linkBroadcast accepted : Bool}
    (hview : AnyIpAccepts4Fields anyIp ownAddrs routes dst now linkBroadcast accepted) :
    AnyIpAccepts4 anyIp ownAddrs routes dst now linkBroadcast accepted := by
  refine ⟨fun hacc => ?_, fun hq => ?_⟩
  · obtain ⟨x_any_ip, x_not_link_broadcast, x_unicast, x_routed_own⟩ := hview.accepted_facts hacc
    exact ⟨x_any_ip, x_not_link_broadcast, x_unicast, x_routed_own⟩
  · obtain ⟨x_any_ip, x_not_link_broadcast, x_unicast, x_routed, x_routes_own⟩ := hq
    exact hview.accepted_of ⟨x_any_ip, x_not_link_broadcast, x_unicast, x_routed, x_routes_own⟩

/-- What an accepted `AnyIpAccepts6` destination meets (the first clause's conclusion), by name. -/
structure AnyIpAccepted6 (anyIp : Bool) (ownAddrs duplicates : List (BitVec 128))
    (routes : List StaticRoute6) (dst : BitVec 128) (now : Nat) : Prop where
  any_ip : anyIp = true
  unicast : validUnicast6 dst
  not_duplicate : dst ∉ duplicates
  routed_own : ∃ gw, LongestPrefixRoute6 routes dst now (some gw) ∧ gw ∈ ownAddrs

/-- When `AnyIpAccepts6` must accept (the second clause's premise), by name. -/
structure AnyIpQualifies6 (anyIp : Bool) (ownAddrs duplicates : List (BitVec 128))
    (routes : List StaticRoute6) (dst : BitVec 128) (now : Nat) : Prop where
  any_ip : anyIp = true
  unicast : validUnicast6 dst
  not_duplicate : dst ∉ duplicates
  routed : ∃ gw, LongestPrefixRoute6 routes dst now (some gw)
  routes_own : ∀ gw, LongestPrefixRoute6 routes dst now (some gw) → gw ∈ ownAddrs

/-- `AnyIpAccepts6`, by name. -/
structure AnyIpAccepts6Fields (anyIp : Bool) (ownAddrs duplicates : List (BitVec 128))
    (routes : List StaticRoute6) (dst : BitVec 128) (now : Nat) (accepted : Bool) : Prop where
  accepted_facts : accepted = true → AnyIpAccepted6 anyIp ownAddrs duplicates routes dst now
  accepted_of : AnyIpQualifies6 anyIp ownAddrs duplicates routes dst now → accepted = true

/-- `AnyIpAccepts6`, from its named facts. -/
theorem AnyIpAccepts6Fields.spec {anyIp : Bool} {ownAddrs duplicates : List (BitVec 128)}
    {routes : List StaticRoute6} {dst : BitVec 128} {now : Nat} {accepted : Bool}
    (hview : AnyIpAccepts6Fields anyIp ownAddrs duplicates routes dst now accepted) :
    AnyIpAccepts6 anyIp ownAddrs duplicates routes dst now accepted := by
  refine ⟨fun hacc => ?_, fun hq => ?_⟩
  · obtain ⟨x_any_ip, x_unicast, x_not_duplicate, x_routed_own⟩ := hview.accepted_facts hacc
    exact ⟨x_any_ip, x_unicast, x_not_duplicate, x_routed_own⟩
  · obtain ⟨x_any_ip, x_unicast, x_not_duplicate, x_routed, x_routes_own⟩ := hq
    exact hview.accepted_of ⟨x_any_ip, x_unicast, x_not_duplicate, x_routed, x_routes_own⟩

end FictionetSpec.Ip
