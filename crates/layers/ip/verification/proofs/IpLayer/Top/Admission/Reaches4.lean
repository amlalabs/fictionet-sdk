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

/-- The path is on the link, or the routes give a router. -/
def IpAdmissionView.reaches4 (view : IpAdmissionView) (clock : U64) (source destination : U32) : Bool :=
  (view.takes4 source && takenDirect4 view.addresses4 source destination ||
    direct4 (hostOf view.config view.addresses4 ⟨[], []⟩ [] []) (natBytes 4 source.val) (natBytes 4 destination.val)) ||
  (staticOrDefault4 view.config view.addresses4 (selectRoute4 view.tried4 destination clock)).isSome

theorem IpAdmissionReads.reaches4_run {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {view : IpAdmissionView}
    (reads : IpAdmissionReads mem host view) (source destination : U32) (clock : U64) :
    Host.reaches4 mem host source destination clock = ok (view.reaches4 clock source destination) := by
  unfold Host.reaches4 IpAdmissionView.reaches4
  rw [reads.direct4_run, reads.route4_run, bind_ok]
  split <;> simp_all

/-- Where the answer is no, IP's record names no first hop, whatever the type of service. -/
theorem RoutedInv.record_no_hop4 {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {c : Config} {e4 : List Cidr4}
    {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {q : Whole.State} {view : IpHostView} (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 ip q)
    (fresh : r4 = [] ∨ NoStaleRoute4 (redirOf ip.host) q.paths) (reads : IpReads mem ip view) {source destination : U32}
    (no : view.reaches4 now source destination = false) (tos : U8) (hop : List UInt8) :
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

#print axioms IpAdmissionReads.reaches4_run
#print axioms RoutedInv.record_no_hop4

end IpLayerTop
