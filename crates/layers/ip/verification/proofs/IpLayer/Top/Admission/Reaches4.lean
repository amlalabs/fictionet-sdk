import FictionetLayerIp.Groups.Host_reaches4
import IpLayer.Top.RecordHop4

/-! # Whether an IPv4 remote has a next hop

`Host::reaches4` asks what `next_hop4_for_at` asks, without the Redirect: that one stands in the place of a router the
routes give, so it makes no way of its own. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- The path is on the link, or the routes give a router. `view` is a reading at the clock. -/
def IpAdmissionView.reaches4 (view : IpAdmissionView) (source destination : U32) : Bool :=
  (view.takes4 source && takenDirect4 view.addresses4 source destination ||
    direct4 (hostOf view.config view.addresses4 ⟨[], [], []⟩ [] []) (natBytes 4 source.val) (natBytes 4 destination.val)) ||
  (staticOrDefault4 view.config view.addresses4 (selectRoute4 view.tried4 destination view.stored)).isSome

theorem IpAdmissionReads.reaches4_run {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {view : IpAdmissionView}
    (reads : IpAdmissionReads mem host view) (source destination : U32) (clock : U64) :
    Host.reaches4 mem host source destination clock =
      ok ({ view with stored := clock }.reaches4 source destination) := by
  unfold Host.reaches4 IpAdmissionView.reaches4
  rw [reads.direct4_at_run, reads.route4_run, bind_ok]
  split <;> simp_all

section

variable {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
  {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {q : Whole.State} {view : IpHostView}
  {source destination : U32}

/-- Where the answer is no, IP's record names no first hop, whatever the type of service. -/
theorem RoutedInv.record_no_hop4 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 ip q)
    (fresh : r4 = [] ∨ NoStaleRoute4 (redirOf ip.host) q.paths) (reads : IpReads mem ip view)
    (no : { view.toIpAdmissionView with stored := now }.reaches4 source destination = false) (tos : U8) (hop : List UInt8) :
    ¬ OrderedFirstHopWithStatic (hostOf c e4 e6 g4 g6) r4 r6 q.paths now.val
      ⟨false, natBytes 4 source.val, natBytes 4 destination.val, tos.val⟩ hop := by
  obtain ⟨rfl, rfl, rfl⟩ := inv.reads4 reads
  obtain ⟨apart, none_⟩ := Bool.or_eq_false_iff.mp no
  have remote := (Bool.or_eq_false_iff.mp apart).2
  rw [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at none_
  intro first
  obtain ⟨_, is, -⟩ := (routed_orderedFirstHopWithStatic_iff_orderedHop4 inv.paths (redirUnicast_of_host inv.redirGateway)
    fresh (selectRoute4_ordered _ _ _)).mp first
  rw [hop4Routed_routes remote fun _ _ => by rw [none_]; nofun, none_] at is
  cases is

/-- The answer is whether the reading of IP gives a next hop, for every type of service: no Redirect that IP holds leads to a
broadcast address. -/
theorem RoutedInv.reaches4_iff_hop (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 ip q) (reads : IpReads mem ip view) (tos : U8) :
    let at_ := { view.toIpAdmissionView with stored := now }
    (at_.nextHop4 now source destination tos).isSome = at_.reaches4 source destination := by
  intro at_
  have usable := redirUnicast_of_host inv.redirGateway
  rw [← reads.redirect4, ← reads.router4, ← (inv.reads4 reads).2.1] at usable
  unfold IpAdmissionView.nextHop4 IpAdmissionView.reaches4
  cases taken : at_.takes4 source && takenDirect4 at_.addresses4 source destination with
  | true => rfl
  | false =>
  change (hop4Routed ..).isSome = _
  cases link : direct4 (hostOf at_.config at_.addresses4 ⟨[], [], []⟩ [] []) (natBytes 4 source.val) (natBytes 4 destination.val) with
  | true => rw [hop4Routed_direct link]; rfl
  | false =>
    simp only [Bool.false_or]
    by_cases redirected : ∃ gateway, at_.redirect4 = some (source, destination, tos, gateway) ∧
        staticOrDefault4 at_.config at_.addresses4 (selectRoute4 at_.tried4 destination now) = some at_.router4
    · obtain ⟨gateway, is, routed⟩ := redirected
      rw [is, hop4Routed_redirect link routed, gatewayHop4, (usable _ _ _ _ is).1, routed]
      rfl
    · rw [hop4Routed_routes link fun gateway is again => redirected ⟨gateway, is, again⟩]

end

#print axioms IpAdmissionReads.reaches4_run
#print axioms RoutedInv.reaches4_iff_hop
#print axioms RoutedInv.record_no_hop4

end IpLayerTop
