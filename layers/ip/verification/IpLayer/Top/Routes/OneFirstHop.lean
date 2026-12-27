import IpLayer.Top.Form.FirstHop
import IpLayer.Top.Routes.Ordered4

/-! # An IPv4 path has one first hop

A host has at most one IPv4 default router, and takes the earliest of the longest routes. -/

open Aeneas.Std fictionet_layer_ip FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

theorem OrderedFirstHopWithStatic.unique {cfg : HostConfig} {r4 : List routes.Route4} {r6 : List routes.Route6}
    {st : HostPaths} {now : Nat} {k : PathKey} {a b : List UInt8} (ipv4 : k.ipv6 = false)
    (gateways : ∀ {x y}, x ∈ defaultGateways cfg false → y ∈ defaultGateways cfg false → x = y)
    (first : OrderedFirstHopWithStatic cfg r4 r6 st now k a) (other : OrderedFirstHopWithStatic cfg r4 r6 st now k b) :
    a = b := by
  have static4 {x y} (one : OrderedRoute4Match r4 (addr4 k.destination) now x)
      (two : OrderedRoute4Match r4 (addr4 k.destination) now y) : x = y := one.unique two
  cases first <;> cases other <;> grind

end IpLayerTop
