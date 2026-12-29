import FictionetLayerIp.Groups.Host_went4
import FictionetLayerIp.Groups.Host_went6
import IpLayer.Top.Admission.Reaches4
import IpLayer.Top.RecordHop4
import IpLayer.Top.RecordHop6

/-! # The next hop IP kept of its last datagram

It is the one its reading gives to the same destination: for IPv4 from every address the host holds, for IPv6 until it
expires. So where `went4` or `went6` answers yes, the destination has a next hop. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {q : Whole.State} {view : IpHostView}

theorem RoutedInv.last_hop4 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 ip q) (reads : IpReads mem ip view)
    {source destination hop : U32} (last : ip.host.last4 = (destination, some hop)) (held : view.holds4 source = true)
    (clock : U64) (tos : U8) : view.nextHop4 clock source destination tos = some hop := by
  have unrouted : r4 = [] := by
    by_contra some_
    cases (congrArg Prod.snd last).symm.trans (inv.routeCache.last4_empty some_)
  obtain ⟨rfl, rfl, plain⟩ := inv.reads4 reads
  obtain ⟨free, hop4⟩ := inv.last4 _ _ last
  obtain ⟨_, inside, is⟩ := List.any_eq_true.mp held
  have goes := hop4 source tos ((of_decide_eq_true is) ▸ (inv.cfgOk.addrs4_ok _ inside).net_ne_zero) held
  rw [IpAdmissionView.nextHop4, view.not_taken held, Bool.and_false, ite_eq_right Bool.false_ne_true, reads.redirect4,
    plain, unrouted, redirOf, free]
  exact (ite_self _).trans goes

theorem RoutedInv.last_hop6 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 ip q) (reads : IpReads mem ip view)
    {source destination hop : U128} (last : ip.host.last6 = (source, destination, some hop)) {clock : U64}
    (later : ip.host.now.val ≤ clock.val) (fresh : clock.val < ip.host.last6_until.val) :
    view.nextHop6 clock destination = some hop := by
  obtain ⟨-, _, early, goes, lasts⟩ := inv.routeCache.last6_valid _ _ _ last
  obtain ⟨rfl, rfl, rfl⟩ := inv.reads6 reads
  rw [IpAdmissionView.nextHop6]
  by_cases none_ : view.tried6 = []
  · rw [none_] at goes ⊢
    exact goes
  · rwa [selectRoute6_before_deadline _ destination (early.trans later) fresh (lasts none_).2]

/-- With `any_ip` on `went4` never answers yes. -/
theorem went4_off {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {destination : U32}
    (went : Host.went4 mem host destination = ok true) : host.config.any_ip = false := by
  rcases last : host.last4 with ⟨_, _⟩
  simp [Host.went4, last] at went
  exact went.2.2

/-- So `reaches4` would answer the same. -/
theorem RoutedInv.went4_reaches (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 ip q) (reads : IpReads mem ip view)
    {source destination : U32} (went : Host.went4 mem ip.host destination = ok true) (held : view.holds4 source = true)
    (clock : U64) : { view.toIpAdmissionView with stored := clock }.reaches4 source destination = true := by
  rcases last : ip.host.last4 with ⟨_, _ | hop⟩ <;> simp [Host.went4, last] at went
  obtain ⟨rfl, -⟩ := went
  have moved : view.Routed { view with stored := clock } := rfl
  rw [← inv.reaches4_iff_hop reads 0#u8, Option.isSome_iff_exists]
  exact ⟨_, (moved.next_hop4 held clock _ 0#u8).trans (inv.last_hop4 reads last held clock 0#u8)⟩

theorem RoutedInv.went6_hop (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 ip q) (reads : IpReads mem ip view)
    {destination : U128} {clock : U64} (went : Host.went6 mem ip.host destination clock = ok true)
    (later : ip.host.now.val ≤ clock.val) : (view.nextHop6 clock destination).isSome = true := by
  rcases last : ip.host.last6 with ⟨_, _, _ | hop⟩ <;> simp [Host.went6, last] at went
  obtain ⟨rfl, fresh⟩ := went
  exact Option.isSome_iff_exists.mpr ⟨_, inv.last_hop6 reads last later fresh⟩

#print axioms RoutedInv.went4_reaches
#print axioms RoutedInv.went6_hop

end IpLayerTop
