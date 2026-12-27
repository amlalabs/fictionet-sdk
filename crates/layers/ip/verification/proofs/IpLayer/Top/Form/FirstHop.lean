import IpLayer.Top.Form.State
import IpLayer.Top.Form.Taken

/-! The first hop of a path with the static routes of a host: any route of the longest prefix,
or the earliest one of the route list among those. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

/-- The entry stands (`RouteEntry.Stands`) under a static router that its path may have: one of `router4` or, for an
IPv6 path, of `router6`. -/
def StandsUnder (cfg : HostConfig) (router4 : Option U32 → Prop) (router6 : Option U128 → Prop) (e : RouteEntry) : Prop :=
  ∃ sg4 sg6, (if e.key.ipv6 then router6 sg6 else router4 sg4) ∧ e.Stands (hostConfigWithStatic cfg sg4 sg6)

/-- The entry stands at `now` under any static route of the longest prefix. -/
def StandsAt (cfg : HostConfig) (r4 : List routes.Route4) (r6 : List routes.Route6) (now : Nat) (e : RouteEntry) : Prop :=
  StandsUnder cfg (fun sg => LongestPrefixRoute4 (r4.map toSpecRoute4) (addr4 e.key.destination) now (sg.map (·.bv)))
    (fun sg => LongestPrefixRoute6 (r6.map toSpecRoute6) (addr6 e.key.destination) now (sg.map (·.bv))) e

/-- First-hop selection honoring live IPv4 and IPv6 static routes at time `now`,
with on-link delivery first, cached Redirects that stand second, longest-prefix static route
third (where the Redirect does not stand under that same route, and blocking fallback to the default router if a matching static route's router
fails `LinkBroadcastLegal`), and default router last. -/
inductive FirstHopWithStatic (cfg : HostConfig) (r4 : List routes.Route4)
    (r6 : List routes.Route6) (st : HostPaths) (now : Nat) (k : PathKey) : List UInt8 → Prop where
  | onLink (here : direct cfg k.ipv6 k.source k.destination = true) :
      FirstHopWithStatic cfg r4 r6 st now k k.destination
  | cached (e : RouteEntry) (remote : direct cfg k.ipv6 k.source k.destination = false)
      (found : st.route k = some e) (stands : StandsAt cfg r4 r6 now e)
      (usable : ¬ Replaceable cfg st k.ipv6 e.gateway)
      (legal : LinkBroadcastLegal cfg k e.gateway) :
      FirstHopWithStatic cfg r4 r6 st now k e.gateway
  | static4 (gw : BitVec 32) (v4 : k.ipv6 = false)
      (remote : direct cfg false k.source k.destination = false)
      (noEntry : ∀ e, st.route k = some e → e.Stands (hostConfigWithStatic cfg (some ⟨gw⟩) none) →
        Replaceable cfg st false e.gateway)
      (matched : LongestPrefixRoute4 (r4.map toSpecRoute4) (addr4 k.destination) now (some gw))
      (legal : LinkBroadcastLegal cfg k (natBytes 4 gw.toNat)) :
      FirstHopWithStatic cfg r4 r6 st now k (natBytes 4 gw.toNat)
  | static6 (gw : BitVec 128) (v6 : k.ipv6 = true)
      (remote : direct cfg true k.source k.destination = false)
      (noEntry : ∀ e, st.route k = some e → StandsAt cfg r4 r6 now e → Replaceable cfg st true e.gateway)
      (matched : LongestPrefixRoute6 (r6.map toSpecRoute6) (addr6 k.destination) now (some gw))
      (legal : LinkBroadcastLegal cfg k (natBytes 16 gw.toNat)) :
      FirstHopWithStatic cfg r4 r6 st now k (natBytes 16 gw.toNat)
  | byDefault (g : List UInt8) (remote : direct cfg k.ipv6 k.source k.destination = false)
      (noEntry : ∀ e, st.route k = some e → StandsAt cfg r4 r6 now e → Replaceable cfg st k.ipv6 e.gateway)
      (noStatic : if k.ipv6 then
          LongestPrefixRoute6 (r6.map toSpecRoute6) (addr6 k.destination) now none
        else LongestPrefixRoute4 (r4.map toSpecRoute4) (addr4 k.destination) now none)
      (listed : g ∈ defaultGateways cfg k.ipv6) (usable : ¬ Replaceable cfg st k.ipv6 g)
      (legal : LinkBroadcastLegal cfg k g) :
      FirstHopWithStatic cfg r4 r6 st now k g

/-- Winning table entry for deterministic first-longest-prefix IPv4 route
selection at exact clock `now`: `idx` is the earliest index in `r4` among active
matching rows achieving the maximum prefix length, retaining the exact index,
row prefix, prefix length, expiry timestamp, and next-hop router. -/
structure OrderedRoute4Winner (r4 : List routes.Route4) (dst : BitVec 32)
    (now : Nat) (idx : Nat) (row : routes.Route4) : Prop where
  idx_lt : idx < r4.length
  row_eq : r4[idx]'idx_lt = row
  matches_at : routeMatches4 now dst (toSpecRoute4 row)
  longest : ∀ j (hj : j < r4.length),
    routeMatches4 now dst (toSpecRoute4 (r4[j]'hj)) →
    (r4[j]'hj).prefix_len.val ≤ row.prefix_len.val
  earliest : ∀ j (hj : j < idx),
    routeMatches4 now dst (toSpecRoute4 (r4[j]'(Nat.lt_trans hj idx_lt))) →
    (r4[j]'(Nat.lt_trans hj idx_lt)).prefix_len.val < row.prefix_len.val

/-- Deterministic ordered IPv4 static-route selection matching native
`routes.lookup4` at exact clock `now`. -/
def OrderedRoute4Match (r4 : List routes.Route4) (dst : BitVec 32) (now : Nat)
    (selected : Option U32) : Prop :=
  match selected with
  | none => ∀ r ∈ r4, ¬ routeMatches4 now dst (toSpecRoute4 r)
  | some nh => ∃ idx row, OrderedRoute4Winner r4 dst now idx row ∧ row.gateway = nh

/-- `StandsAt` under the earliest IPv4 route of the longest prefix. -/
def OrderedStandsAt (cfg : HostConfig) (r4 : List routes.Route4) (r6 : List routes.Route6) (now : Nat) (e : RouteEntry) : Prop :=
  StandsUnder cfg (OrderedRoute4Match r4 (addr4 e.key.destination) now)
    (fun sg => LongestPrefixRoute6 (r6.map toSpecRoute6) (addr6 e.key.destination) now (sg.map (·.bv))) e

/-- Selected-row first-hop rule at exact clock `now`: identical to
`FirstHopWithStatic`, except IPv4 static routing uses deterministic
`OrderedRoute4Match` (earliest qualifying longest-prefix row) instead of
unordered `LongestPrefixRoute4`. -/
inductive OrderedFirstHopWithStatic (cfg : HostConfig) (r4 : List routes.Route4)
    (r6 : List routes.Route6) (st : HostPaths) (now : Nat) (k : PathKey) : List UInt8 → Prop where
  | onLink (here : direct cfg k.ipv6 k.source k.destination = true) :
      OrderedFirstHopWithStatic cfg r4 r6 st now k k.destination
  | cached (e : RouteEntry) (remote : direct cfg k.ipv6 k.source k.destination = false)
      (found : st.route k = some e) (stands : OrderedStandsAt cfg r4 r6 now e)
      (usable : ¬ Replaceable cfg st k.ipv6 e.gateway)
      (legal : LinkBroadcastLegal cfg k e.gateway) :
      OrderedFirstHopWithStatic cfg r4 r6 st now k e.gateway
  | static4 (nh : U32) (v4 : k.ipv6 = false)
      (remote : direct cfg false k.source k.destination = false)
      (noEntry : ∀ e, st.route k = some e → OrderedStandsAt cfg r4 r6 now e → Replaceable cfg st false e.gateway)
      (matched : OrderedRoute4Match r4 (addr4 k.destination) now (some nh))
      (legal : LinkBroadcastLegal cfg k (natBytes 4 nh.val)) :
      OrderedFirstHopWithStatic cfg r4 r6 st now k (natBytes 4 nh.val)
  | static6 (nh : BitVec 128) (v6 : k.ipv6 = true)
      (remote : direct cfg true k.source k.destination = false)
      (noEntry : ∀ e, st.route k = some e → OrderedStandsAt cfg r4 r6 now e → Replaceable cfg st true e.gateway)
      (matched : LongestPrefixRoute6 (r6.map toSpecRoute6) (addr6 k.destination) now (some nh))
      (legal : LinkBroadcastLegal cfg k (natBytes 16 nh.toNat)) :
      OrderedFirstHopWithStatic cfg r4 r6 st now k (natBytes 16 nh.toNat)
  | byDefault (g : List UInt8) (remote : direct cfg k.ipv6 k.source k.destination = false)
      (noEntry : ∀ e, st.route k = some e → OrderedStandsAt cfg r4 r6 now e → Replaceable cfg st k.ipv6 e.gateway)
      (noStatic : if k.ipv6 then
          LongestPrefixRoute6 (r6.map toSpecRoute6) (addr6 k.destination) now none
        else OrderedRoute4Match r4 (addr4 k.destination) now none)
      (listed : g ∈ defaultGateways cfg k.ipv6) (usable : ¬ Replaceable cfg st k.ipv6 g)
      (legal : LinkBroadcastLegal cfg k g) :
      OrderedFirstHopWithStatic cfg r4 r6 st now k g

end IpLayerTop
