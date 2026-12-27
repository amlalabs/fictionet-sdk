import IpLayer.Lemmas.Host.IsDirect4Loop

/-! The static route a host selects for a destination: the longest live prefix, the earliest
route among equals, as a function of the ordered route list, the destination and the clock. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

/-- Native match predicate for an IPv6 static route entry at time `now`
(`expires_at > now`, `prefix_len ≤ 128`, nonzero gateway, masked prefix match). -/
def route6MatchesAt (now : U64) (dst : U128) (r : routes.Route6) : Bool :=
  decide (now.val < r.expires_at.val) && decide (r.prefix_len.val ≤ 128) &&
  decide (r.gateway ≠ 0#u128) &&
  decide ((r.«prefix».bv &&& mask6Of r.prefix_len.val) = (dst.bv &&& mask6Of r.prefix_len.val))

/-- Single left-to-right scan step of `routes.lookup6_loop`: replaces the best
match only on a strictly longer prefix, so earlier routes win ties. -/
def selectRoute6Step (now : U64) (dst : U128)
    (acc : Option (U8 × U128)) (r : routes.Route6) : Option (U8 × U128) :=
  if route6MatchesAt now dst r then
    match acc with
    | none => some (r.prefix_len, r.gateway)
    | some (bestLen, bestGw) =>
      if bestLen.val < r.prefix_len.val then some (r.prefix_len, r.gateway)
      else some (bestLen, bestGw)
  else acc

/-- Deterministic IPv6 static-route gateway selected by native `routes.lookup6`
over the ordered route list `rs` at time `now`. -/
def selectRoute6 (rs : List routes.Route6) (dst : U128) (now : U64) : Option U128 :=
  (rs.foldl (selectRoute6Step now dst) none).map Prod.snd

/-- Native match predicate for an IPv4 static route entry at time `now`
(`expires_at > now`, `prefix_len ≤ 32`, nonzero gateway, masked prefix match). -/
def route4MatchesAt (now : U64) (dst : U32) (r : routes.Route4) : Bool :=
  decide (now.val < r.expires_at.val) && decide (r.prefix_len.val ≤ 32) &&
  decide (r.gateway ≠ 0#u32) &&
  decide ((r.«prefix».bv &&& maskOf r.prefix_len.val) = (dst.bv &&& maskOf r.prefix_len.val))

/-- Single left-to-right scan step of `routes.lookup4_loop`: replaces the best
match only on a strictly longer prefix, so earlier routes win ties. -/
def selectRoute4Step (now : U64) (dst : U32)
    (acc : Option (U8 × U32)) (r : routes.Route4) : Option (U8 × U32) :=
  if route4MatchesAt now dst r then
    match acc with
    | none => some (r.prefix_len, r.gateway)
    | some (bestLen, bestGw) =>
      if bestLen.val < r.prefix_len.val then some (r.prefix_len, r.gateway)
      else some (bestLen, bestGw)
  else acc

/-- Deterministic IPv4 static-route gateway selected by native `routes.lookup4`
over the ordered route list `rs` at time `now`. -/
def selectRoute4 (rs : List routes.Route4) (dst : U32) (now : U64) : Option U32 :=
  (rs.foldl (selectRoute4Step now dst) none).map Prod.snd

end IpLayerTop
