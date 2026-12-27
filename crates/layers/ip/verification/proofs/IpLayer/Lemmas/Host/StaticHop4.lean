import IpLayer.Lemmas.Host.IsDirect4

/-! # The IPv4 next hop with a chosen static route, as a function

What `Host::next_hop4_for_at` answers (`StaticRouteSelection`): the destination on the link, else the gateway of a
Redirect for the path while the routes give the router in whose place it stands, else the router they give. -/

open Aeneas Aeneas.Std
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerHost

/-- The router the routes give an address off the link: that of the static route chosen, else the default one, where
it is no broadcast address. -/
def staticOrDefault4 (c : Config) (addresses : List Cidr4)
    (staticGateway : Option U32) : Option U32 :=
  match staticGateway with
  | none => if c.gateway4 = 0#u32 then none else gatewayHop4 addresses c.gateway4
  | some gateway => gatewayHop4 addresses gateway

/-- IPv4 prefers direct delivery, then a matching Redirect, then static
longest-prefix routing, then the configured default. A chosen gateway
must pass the same broadcast check regardless of where it came from. -/
def hop4WithStatic (c : Config) (addresses : List Cidr4)
    (redirect : Option (U32 × U32 × U8 × U32)) (staticGateway : Option U32)
    (src dst : U32) (tos : U8) : Option U32 :=
  if direct4 (hostOf c addresses ⟨[], []⟩ [] []) (natBytes 4 src.val) (natBytes 4 dst.val) then
    some dst
  else
    let fallback := staticOrDefault4 c addresses staticGateway
    match redirect with
    | some (rs, rd, rt, rg) =>
      if rs = src ∧ rd = dst ∧ rt = tos then gatewayHop4 addresses rg else fallback
    | none => fallback

end IpLayerHost
