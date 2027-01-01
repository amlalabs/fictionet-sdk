import IpLayer.Top.Admission.Reads
import IpLayer.Top.Admission.NextHop4
import IpLayer.Top.Error4.EndReply
import IpLayer.Top.HostView
import IpLayer.Top.SendKeepsRouting

/-! # IP sends an IPv4 path where its record sends it

`RoutedInv.record_hop4`: where every IPv4 route the record holds is the Redirect IP holds, or IP has no static IPv4
routes, the next hop that the reading of IP gives a path from an address the host holds is the first hop of the record,
at every clock. `keeps_routed`: a call that leaves the routing changes nothing that a next hop depends on. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip next : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
  {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {q : Whole.State} {view : IpHostView}

/-- What the reading of IP has of the IPv4 routes is what the invariant names. -/
theorem RoutedInv.reads4 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 ip q) (reads : IpReads mem ip view) :
    view.config = c ∧ view.addresses4 = e4 ∧ view.tried4 = r4 := by
  obtain ⟨_, read4, _, rfl⟩ := inv.addr4
  obtain ⟨_, readR4, _, rfl⟩ := inv.routes4Take
  obtain ⟨_, table4, is4⟩ := reads.addresses4
  obtain ⟨_, tableR4, isR4⟩ := reads.routes4
  cases Library.ok_inj (read4.symm.trans table4)
  cases Library.ok_inj (readR4.symm.trans tableR4)
  exact ⟨reads.config.trans inv.cfgEq, is4, by rw [IpAdmissionView.tried4, isR4, reads.default4]⟩

/-- The host of the record holds the IPv4 addresses that the reading of IP holds. -/
theorem RoutedInv.record_holds4 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 ip q) (reads : IpReads mem ip view)
    (source : U32) :
    (hostOf c e4 e6 g4 g6).local4 (natBytes 4 source.val) = view.holds4 source := by
  rw [Bool.eq_iff_iff, IpLayerV4.local4_hostOf_iff, IpAdmissionView.holds4, (inv.reads4 reads).2.1]
  simp [IpLayerV4.IsLocal4, UScalar.eq_equiv]

/-- The invariant and the reading of IP give what a choice of a route reads. -/
theorem RoutedInv.admission_reads (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 ip q) (reads : IpReads mem ip view) :
    IpAdmissionReads mem ip.host view.toIpAdmissionView := by
  obtain ⟨_, read4, fits4, _⟩ := inv.addr4
  obtain ⟨_, read6, fits6, _⟩ := inv.addr6
  obtain ⟨_, table4, is4⟩ := reads.addresses4
  obtain ⟨_, table6, is6⟩ := reads.addresses6
  obtain ⟨_, rows4, isRows4⟩ := reads.routes4
  obtain ⟨_, rows6, isRows6⟩ := reads.routes6
  cases Library.ok_inj (read4.symm.trans table4)
  cases Library.ok_inj (read6.symm.trans table6)
  exact ⟨reads.config, reads.stored, reads.redirect4, reads.router4, ⟨_, table4, fits4, is4⟩,
    ⟨_, table6, fits6, is6⟩,
    ⟨_, rows4, by rw [IpAdmissionView.tried4, isRows4, reads.default4]⟩,
    ⟨_, rows6, by rw [IpAdmissionView.tried6, isRows6, reads.default6]⟩⟩

/-- No address the host holds is one it only takes in. -/
theorem IpHostView.not_taken (view : IpHostView) {source : U32} (held : view.holds4 source = true) {destination : U32} :
    takenDirect4 view.addresses4 source destination = false := by
  unfold IpAdmissionView.holds4 at held
  simp [takenDirect4, held]

/-- The next hop of a path from an address the host holds is the first hop its record gives. -/
theorem RoutedInv.record_hop4 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 ip q) (fresh : r4 = [] ∨ NoStaleRoute4 (redirOf ip.host) q.paths)
    (reads : IpReads mem ip view) {source destination : U32} {tos : U8} {hop : List UInt8}
    (held : view.holds4 source = true) :
    OrderedFirstHopWithStatic (hostOf c e4 e6 g4 g6) r4 r6 q.paths now.val
        ⟨false, natBytes 4 source.val, natBytes 4 destination.val, tos.val⟩ hop ↔
      ∃ y, view.nextHop4 now source destination tos = some y ∧ hop = natBytes 4 y.val := by
  obtain ⟨rfl, rfl, rfl⟩ := inv.reads4 reads
  rw [IpAdmissionView.nextHop4, view.not_taken held, Bool.and_false, ite_eq_right Bool.false_ne_true, reads.redirect4, reads.router4]
  exact routed_orderedFirstHopWithStatic_iff_orderedHop4 inv.paths (redirUnicast_of_host inv.redirGateway) fresh
    (selectRoute4_ordered _ _ _)

open IpEvolvedState in
/-- The host's own reading of its source addresses is the state's. -/
theorem IpEvolvedState.takenFrom4_view {st : IpEvolvedState} {view : IpAdmissionView}
    (anyIp : view.config.any_ip = st.anyIp) (addresses : view.addresses4 = st.addrs4)
    (routes : view.tried4 = st.tried4) (source destination : U32) :
    st.takenFrom4 view.stored source destination = view.takenFrom4 source destination := by
  unfold takenFrom4 IpAdmissionView.takenFrom4
  rw [takes4_view anyIp addresses routes, ← addresses]
  rfl

/-- The IPv4 next hop also agrees with the record when it counts the source taken by any-IP. -/
theorem RoutedInv.record_taken_hop4 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 ip q)
    (fresh : r4 = [] ∨ NoStaleRoute4 (redirOf ip.host) q.paths) (reads : IpReads mem ip view)
    {source destination : U32} {tos : U8} {hop : List UInt8} :
    let at_ := { view.toIpAdmissionView with stored := now }
    OrderedFirstHopWithStatic (hostConfigTaking (hostOf c e4 e6 g4 g6) (at_.takenFrom4 source destination))
        r4 r6 q.paths now.val ⟨false, natBytes 4 source.val, natBytes 4 destination.val, tos.val⟩ hop ↔
      ∃ y, at_.nextHop4 now source destination tos = some y ∧ hop = natBytes 4 y.val := by
  obtain ⟨rfl, rfl, rfl⟩ := inv.reads4 reads
  let at_ := { view.toIpAdmissionView with stored := now }
  have order := selectRoute4_ordered view.tried4 destination now
  have first := orderedFirstHop4_iff (cfg := hostOf view.config view.addresses4 e6 g4 g6)
    (r6 := r6) (tos := tos.val) (source := natBytes 4 source.val) (destination := natBytes 4 destination.val) (hop := hop)
    inv.paths.failed (by rw [addr4_natBytes]; exact order)
  have held := first.symm.trans
    (routed_orderedFirstHopWithStatic_iff_orderedHop4 (g4 := g4) (g6 := g6) (r6 := r6)
      (src := source) (tos := tos) (hop := hop) inv.paths (redirUnicast_of_host inv.redirGateway) fresh order)
  rw [← reads.redirect4, ← reads.router4] at held
  exact (orderedFirstHop4_iff (cfg := hostConfigTaking _ (at_.takenFrom4 source destination)) (r6 := r6)
    inv.paths.failed (by rw [addr4_natBytes]; exact order)).trans (nextHop4_firstHop (view := at_) held)

/-- `after` has what `view` has of all that a next hop depends on: every field of `IpAdmissionView` but the clock and the
time a packet has to be whole. -/
def IpHostView.Routed (view after : IpHostView) : Prop :=
  after.toIpAdmissionView = { view.toIpAdmissionView with
    stored := after.stored
    config := { view.config with reassembly_timeout_ms := after.config.reassembly_timeout_ms } }

theorem IpHostView.Routed.trans (a b c : IpHostView) (first : a.Routed b) (second : b.Routed c) : a.Routed c := by
  rw [Routed, second, first]

/-- The next hop of a path from an address the host holds stays. -/
theorem IpHostView.Routed.next_hop4 {view after : IpHostView} (routed : view.Routed after) {source : U32}
    (held : view.holds4 source = true) (clock : U64) (destination : U32) (tos : U8) :
    after.nextHop4 clock source destination tos = view.nextHop4 clock source destination tos := by
  rw [routed]
  simp only [IpAdmissionView.nextHop4, view.not_taken held, Bool.and_false]
  rfl

/-- A call that leaves the host's routing as it was keeps every next hop. -/
theorem keeps_routed (laws : MemLaws mem) (same : routing next.host = routing ip.host) :
    Keeps IpHostView.Routed mem ip next := by
  intro view reads
  obtain ⟨after, read⟩ := IpReads.exists laws next
  refine ⟨after, read, ?_⟩
  simp only [routing, Prod.mk.injEq] at same
  obtain ⟨config, ⟨v4, v4_len⟩, ⟨v6, v6_len⟩, ⟨routes4, routes4_len, default4⟩, ⟨routes6, routes6_len, default6⟩, six,
    redirect, router⟩ := same
  obtain ⟨_, table4, is4⟩ := reads.addresses4
  obtain ⟨_, table6, is6⟩ := reads.addresses6
  obtain ⟨_, tableR4, isR4⟩ := reads.routes4
  obtain ⟨_, tableR6, isR6⟩ := reads.routes6
  obtain ⟨_, table4', is4'⟩ := read.addresses4
  obtain ⟨_, table6', is6'⟩ := read.addresses6
  obtain ⟨_, tableR4', isR4'⟩ := read.routes4
  obtain ⟨_, tableR6', isR6'⟩ := read.routes6
  rw [v4] at table4'; rw [v6] at table6'; rw [routes4] at tableR4'; rw [routes6] at tableR6'
  cases Library.ok_inj (table4.symm.trans table4')
  cases Library.ok_inj (table6.symm.trans table6')
  cases Library.ok_inj (tableR4.symm.trans tableR4')
  cases Library.ok_inj (tableR6.symm.trans tableR6')
  refine (IpAdmissionView.mk.injEq ..).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · rw [read.config, reads.config, config]
  · rw [is4', is4, v4_len]
  · rw [is6', is6, v6_len, six]
  · rw [isR4', isR4, routes4_len]
  · rw [isR6', isR6, routes6_len]
  · rw [read.default4, reads.default4, default4]
  · rw [read.default6, reads.default6, default6]
  · rw [read.redirect4, reads.redirect4, redirect]
  · rw [read.router4, reads.router4, router]

/-- How long a packet has to be whole is no part of a next hop. -/
theorem reassembly_timeout_routed {ms : U64} : Keeps IpHostView.Routed mem ip
    { ip with host := { ip.host with config := { ip.host.config with reassembly_timeout_ms := ms } } } := fun view reads =>
  ⟨{ view with config := { view.config with reassembly_timeout_ms := ms } },
    { reads with
      config := by rw [reads.config]
      redirect4 := reads.redirect4
      router4 := reads.router4 }, rfl⟩

/-- Nor are the groups the host is in, and what it owes for them. -/
theorem groups_routed (laws : MemLaws mem) {groups4 groups4_len groups6 groups6_len reports} : Keeps IpHostView.Routed mem ip
    { ip with host := { ip.host with groups4, groups4_len, groups6, groups6_len, reports } } := keeps_routed laws rfl

/-- Writing the headers of a transport's packet keeps every next hop. -/
theorem wrap_routed (laws : MemLaws mem) {send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {out out' : Slice U8}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.wrap mem ip now send out =
      ok (next, out')) : Keeps IpHostView.Routed mem ip next :=
  keeps_routed laws (wrap_keeps_routing run).routing

#print axioms RoutedInv.record_hop4
#print axioms IpHostView.Routed.next_hop4
#print axioms reassembly_timeout_routed
#print axioms groups_routed
#print axioms wrap_routed

end IpLayerTop
