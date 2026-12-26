import IpLayer.Effect.HeaderTo
import IpLayer.Effect.Host.HeaderFor
import IpLayer.Effect.Host.Hop6For
import IpLayer.Effect.Host.Route6For
import IpLayer.Top.PathFloor
import IpLayer.Top.Routed.Inv

/-! # The size IP names when it refuses an IPv6 packet -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
  {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
  {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {q : Whole.State}

private theorem payload_floor (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 ip q)
    (aged : q.aged = ip.host.now.val) {destination : U128} {most : U32}
    (read : Host.payload_max6 mem ip.host destination = ok most) :
    min c.mtu.val 1280 ≤ most.val + 40 := by
  have least : 68 ≤ c.mtu.val := by have := inv.cfgOk.mtu_ge; split at this <;> omega
  obtain ⟨r, ran, value⟩ := IpLayerSend.payload_max6_read mem c e4 e6 g4 g6 ip q
    inv.pmtu inv.pmax least ip.host.now (fun _ => aged) destination [] 0
  have same : ({ ip.host with now := ip.host.now } : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) = ip.host := by
    cases ip.host
    rfl
  rw [same] at ran
  cases Library.ok_inj (ran.symm.trans read)
  let path : PathKey := ⟨true, [], natBytes 16 destination.val, 0⟩
  let cfg := q.cfg6 (hostOf c e4 e6 g4 g6)
  have pathFloor := path6_floor inv.pmtu inv.pmax (path := path) rfl
  change min c.mtu.val 1280 ≤ q.paths.estimate cfg path at pathFloor
  have linkFloor := inv.pmax.mtu6_floor
  change min c.mtu.val 1280 ≤ cfg.mtu6 at linkFloor
  change most.val + 40 = min 65575 (min cfg.mtu6 (q.paths.sendLimit cfg path)) at value
  unfold HostPaths.sendLimit at value
  simp only [path] at pathFloor
  split at value <;> simp only [path, ↓reduceIte] at value <;> omega

/-- An IPv6 size refusal names a limit below the payload and at least the path floor minus the fixed header. -/
theorem RoutedInv.header_most6 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 ip q)
    (aged : q.aged = ip.host.now.val) {request : fictionet_interface_datagrams.IpSend U32 Unit}
    {most : U32} {d : Std.Array U8 16#usize} (six : request.destination = .V6 d)
    (run : Host.header_for mem ip.host request = ok (.Never (.TooLarge most))) :
    most.val < request.payload.val ∧ min c.mtu.val 1280 ≤ most.val + 40 := by
  cases (IpEffect.header_for_effect mem _ _ _).mp run with
  | v6 _ _ built =>
    cases (IpEffect.header_to_effect _ _ _ _ _).mp built with
    | tooLarge over =>
      have floor := inv.pmax.mtu6_floor
      have base := inv.pmax.payload6
      exact ⟨over, by omega⟩
  | v6Refused _ found =>
    cases IpEffect.hop6_for_to_run mem found with
    | tooLarge _ read over => exact ⟨over, payload_floor inv aged read⟩
    | refused route =>
      cases (IpEffect.route6_for_effect mem _ _ _ _).mp route with
      | checked _ _ _ _ _ _ _ pick =>
        cases pick with
        | lookup _ _ lookup =>
          cases lookup with
          | later _ _ turned => split at turned <;> cases turned
  | unspecified four | held four | anyIp four => cases six.symm.trans four

/-- An IPv6 header refused for a local network error got the error below IP. -/
theorem header_not_local6 {request : fictionet_interface_datagrams.IpSend U32 Unit}
    {d : Std.Array U8 16#usize} (six : request.destination = .V6 d) :
    Host.header_for mem ip.host request ≠ ok (.Never .LocalNetwork) := by
  intro run
  cases (IpEffect.header_for_effect mem _ _ _).mp run with
  | v6 _ _ built => cases (IpEffect.header_to_effect _ _ _ _ _).mp built
  | v6Refused _ found =>
    cases IpEffect.hop6_for_to_run mem found with
    | refused route =>
      cases (IpEffect.route6_for_effect mem _ _ _ _).mp route with
      | checked _ _ _ _ _ _ _ pick =>
        cases pick with
        | lookup _ _ lookup =>
          cases lookup with
          | later _ _ turned => split at turned <;> cases turned
  | unspecified four | held four | anyIp four => cases six.symm.trans four

#print axioms RoutedInv.header_most6
#print axioms header_not_local6

end IpLayerTop
