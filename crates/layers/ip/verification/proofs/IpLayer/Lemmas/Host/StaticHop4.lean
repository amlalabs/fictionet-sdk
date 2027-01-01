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
  if direct4 (hostOf c addresses ⟨[], [], []⟩ [] []) (natBytes 4 src.val) (natBytes 4 dst.val) then
    some dst
  else
    let fallback := staticOrDefault4 c addresses staticGateway
    match redirect with
    | some (rs, rd, rt, rg) =>
      if rs = src ∧ rd = dst ∧ rt = tos then gatewayHop4 addresses rg else fallback
    | none => fallback

/-- The next hop when the Redirect counts only while the routes give `router`, in whose place it stands. -/
def hop4Routed (c : Config) (addresses : List Cidr4) (router : U32) (redirect : Option (U32 × U32 × U8 × U32))
    (staticGateway : Option U32) (src dst : U32) (tos : U8) : Option U32 :=
  if hop4WithStatic c addresses none staticGateway src dst tos = some router then
    hop4WithStatic c addresses redirect staticGateway src dst tos
  else hop4WithStatic c addresses none staticGateway src dst tos

theorem hop4WithStatic_remote {c : Config} {addresses : List Cidr4} {staticGateway : Option U32} {src dst : U32}
    {tos : U8} (remote : direct4 (hostOf c addresses ⟨[], [], []⟩ [] []) (natBytes 4 src.val) (natBytes 4 dst.val) = false) :
    hop4WithStatic c addresses none staticGateway src dst tos = staticOrDefault4 c addresses staticGateway := by
  simp [hop4WithStatic, remote]

theorem hop4WithStatic_direct {c : Config} {addresses : List Cidr4} {redirect : Option (U32 × U32 × U8 × U32)}
    {staticGateway : Option U32} {src dst : U32} {tos : U8}
    (direct : direct4 (hostOf c addresses ⟨[], [], []⟩ [] []) (natBytes 4 src.val) (natBytes 4 dst.val) = true) :
    hop4WithStatic c addresses redirect staticGateway src dst tos = some dst := by
  simp [hop4WithStatic, direct]

/-- While the routes give the router, the Redirect counts. -/
theorem hop4Routed_of_routed {c : Config} {addresses : List Cidr4} {router : U32}
    {redirect : Option (U32 × U32 × U8 × U32)} {staticGateway : Option U32} {src dst : U32} {tos : U8}
    (routed : redirect = none ∨ staticOrDefault4 c addresses staticGateway = some router) :
    hop4Routed c addresses router redirect staticGateway src dst tos =
      hop4WithStatic c addresses redirect staticGateway src dst tos := by
  unfold hop4Routed
  rcases routed with rfl | routed
  · exact ite_self _
  · cases link : direct4 (hostOf c addresses ⟨[], [], []⟩ [] []) (natBytes 4 src.val) (natBytes 4 dst.val) with
    | true => simp only [hop4WithStatic_direct link, ite_self]
    | false => rw [hop4WithStatic_remote link, routed]; exact ite_eq_left rfl

theorem hop4Routed_direct {c : Config} {addresses : List Cidr4} {router : U32} {redirect : Option (U32 × U32 × U8 × U32)}
    {staticGateway : Option U32} {src dst : U32} {tos : U8}
    (direct : direct4 (hostOf c addresses ⟨[], [], []⟩ [] []) (natBytes 4 src.val) (natBytes 4 dst.val) = true) :
    hop4Routed c addresses router redirect staticGateway src dst tos = some dst := by
  simp only [hop4Routed, hop4WithStatic_direct direct, ite_self]

/-- Off the link, a Redirect for the path that counts gives its gateway. -/
theorem hop4Routed_redirect {c : Config} {addresses : List Cidr4} {router gateway : U32} {staticGateway : Option U32}
    {src dst : U32} {tos : U8}
    (remote : direct4 (hostOf c addresses ⟨[], [], []⟩ [] []) (natBytes 4 src.val) (natBytes 4 dst.val) = false)
    (routed : staticOrDefault4 c addresses staticGateway = some router) :
    hop4Routed c addresses router (some (src, dst, tos, gateway)) staticGateway src dst tos = gatewayHop4 addresses gateway := by
  rw [hop4Routed_of_routed (.inr routed)]
  simp [hop4WithStatic, remote]

/-- Off the link, with no Redirect for the path that counts, the routes give the next hop. -/
theorem hop4Routed_routes {c : Config} {addresses : List Cidr4} {router : U32} {redirect : Option (U32 × U32 × U8 × U32)}
    {staticGateway : Option U32} {src dst : U32} {tos : U8}
    (remote : direct4 (hostOf c addresses ⟨[], [], []⟩ [] []) (natBytes 4 src.val) (natBytes 4 dst.val) = false)
    (other : ∀ gateway, redirect = some (src, dst, tos, gateway) → staticOrDefault4 c addresses staticGateway ≠ some router) :
    hop4Routed c addresses router redirect staticGateway src dst tos = staticOrDefault4 c addresses staticGateway := by
  by_cases routed : staticOrDefault4 c addresses staticGateway = some router
  · rw [hop4Routed_of_routed (.inr routed)]
    simp only [hop4WithStatic, remote]
    grind
  · rw [hop4Routed, hop4WithStatic_remote remote, ite_eq_right routed]

/-- The routes give no broadcast address as a router. -/
theorem staticOrDefault4_narrow {c : Config} {addresses : List Cidr4} {staticGateway : Option U32} {router : U32}
    (routed : staticOrDefault4 c addresses staticGateway = some router) : bcastHop4 addresses router = false := by
  unfold staticOrDefault4 gatewayHop4 at routed
  grind

/-- The default router is the one the routes give when it is set and no broadcast address. -/
theorem staticOrDefault4_none_eq_some {c : Config} {addresses : List Cidr4} {router : U32} :
    staticOrDefault4 c addresses none = some router ↔
      c.gateway4 ≠ 0#u32 ∧ bcastHop4 addresses c.gateway4 = false ∧ router = c.gateway4 := by
  unfold staticOrDefault4 gatewayHop4
  grind

end IpLayerHost
