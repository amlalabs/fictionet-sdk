import IpLayer.Lemmas.SpecFields.HostState
import IpLayer.Top.Form.Taken
import IpLayer.Top.Routed.FirstHop6
import IpLayer.Top.Routed.Paths6

/-! # The IPv6 paths of a host do not depend on an address it only takes in

Which destinations are on its links, and its routers, are the host's own. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

theorem firstHop6_taking {cfg : HostConfig} {taken : TakenAddress} {st : HostPaths} {k : PathKey}
    {hop : List UInt8} (v6 : k.ipv6 = true) :
    FirstHop (hostConfigTaking cfg taken) st k hop ↔ FirstHop cfg st k hop := by
  obtain ⟨ipv6, source, destination, tos⟩ := k
  cases v6
  constructor <;> intro first <;> cases first with
  | onLink here => exact .onLink here
  | cached e remote found usable legal => exact .cached e remote found usable legal
  | byDefault _ remote noEntry listed usable legal =>
    exact .byDefault _ remote noEntry listed usable legal

theorem ordered_first_hop6_taking {cfg : HostConfig} {taken : TakenAddress} {r4 : List routes.Route4}
    {r6 : List routes.Route6} {st : HostPaths} {now : Nat} {k : PathKey} {hop : List UInt8} (v6 : k.ipv6 = true) :
    OrderedFirstHopWithStatic (hostConfigTaking cfg taken) r4 r6 st now k hop ↔
      OrderedFirstHopWithStatic cfg r4 r6 st now k hop := by
  obtain ⟨ipv6, source, destination, tos⟩ := k
  cases v6
  constructor <;> intro first <;> cases first with
  | onLink here => exact .onLink here
  | cached e remote found usable legal => exact .cached e remote found usable legal
  | static4 _ v4 => cases v4
  | static6 nh _ remote noEntry matched legal => exact .static6 nh rfl remote noEntry matched legal
  | byDefault _ remote noEntry noStatic listed usable legal =>
    exact .byDefault _ remote noEntry noStatic listed usable legal

/-- Without a next hop by `router6` the path has no first hop at the host that goes by that router. -/
theorem RoutedPaths.no_first_hop6 {c : Config} {redirect : Option (U32 × U32 × U8 × U32)} {paths : HostPaths}
    (kept : RoutedPaths c redirect paths) {e6 : List Cidr6} {r6 : List routes.Route6} {dst : U128} {now : U64}
    (none_ : hop6Of (router6 c r6 dst now) e6 dst = none) (e4 : List Cidr4) (g4 : List U32) (g6 : List U128)
    (src : List UInt8) (tos : Nat) :
    ¬ ∃ hop, FirstHop (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none (selectRoute6 r6 dst now)) paths
      ⟨true, src, natBytes 16 dst.val, tos⟩ hop := by
  cases chosen : selectRoute6 r6 dst now with
  | none =>
    have first := kept.firstHop6 e4 e6 g4 g6 src dst tos
    rw [router6, chosen, Option.getD_none] at none_
    rw [none_] at first
    exact first
  | some gw =>
    rw [router6, chosen, Option.getD_some, hop6Of] at none_
    split_ifs at none_ with _ zero
    exact absurd zero (selectRoute6_nonzero r6 dst now chosen)

end IpLayerTop
