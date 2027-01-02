import StackProofs.Top.Glue.PollConfiguredPublicApplicationsCore
import StackProofs.Top.Glue.PollEntryIpConfigClockLeaves
import StackProofs.Top.Glue.PollInitialIface
import StackProofs.Top.Glue.PollNativeConfigureRefused
import StackProofs.Top.Glue.IpSameReading
import StackProofs.Top.Glue.PollEntryIpArriveClockLeaves
import StackProofs.Top.Glue.PollNativeRetainedConfigureReadback
import StackProofs.Top.Glue.PollEntryIpNativeCommitReplay

/-! # Native empty-route state predicates and their base cases

Establishes:
1. Equivalence between `IpNativeEmptyRoutes` and `(routes4_len = 0#usize ∧ routes6_len = 0#usize)`.
2. Base cases from `InterfaceOf.new` for both context routing (`EmptyContextRoutes`)
   and IP state (`IpNativeEmptyRoutes`).
3. Empty static routes after a completed `Stack.configure` with empty static routes.

`PollNativeConfigureRefused` has the refused calls and `PollNativeRouteLensOps` the
host and IP operations that keep both route counts. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open IpLayerQueue
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}

namespace StackGlue.Poll

section EmptyRoutePredicates

/-- Both static route tables carried in a `Routing` table are empty. -/
def EmptyRouting (routing : fictionet_layer_ip.given.Routing) : Prop :=
  routing.routes4_len = 0#usize ∧ routing.routes6_len = 0#usize

/-- An interface context carries only empty static IPv4 and IPv6 route tables. -/
def EmptyContextRoutes (cx : iface.context.Context) : Prop :=
  EmptyRouting cx.asked.routing

/-- An empty `liveRoutes6` slice implies `routes6_len = 0#usize` because the
backed IPv6 route table has fixed capacity 8. -/
theorem routes6_len_eq_zero_of_liveRoutes6_nil {im : IpMemory}
    {s : StackDriven.IpState im} (hEmpty : liveRoutes6 s = []) :
    s.host.routes6_len = 0#usize := by
  have hLen : s.host.routes6.val.length = 8 := s.host.routes6.property
  have hTake : (s.host.routes6.val.take s.host.routes6_len.val).length = 0 := by
    rw [← liveRoutes6, hEmpty]
    rfl
  rw [List.length_take, hLen] at hTake
  have hZero : s.host.routes6_len.val = 0 := by omega
  exact UScalar.eq_of_val_eq hZero

/-- Exact equivalence between `IpNativeEmptyRoutes` and zero route counts. -/
theorem ipNativeEmptyRoutes_iff_lens_zero {im : IpMemory}
    {s : StackDriven.IpState im} :
    IpNativeEmptyRoutes s ↔ s.host.routes4_len = 0#usize ∧ s.host.routes6_len = 0#usize := by
  constructor
  · intro h
    exact ⟨routes4_len_eq_zero_of_liveRoutes4_nil h.1, routes6_len_eq_zero_of_liveRoutes6_nil h.2⟩
  · rintro ⟨h4, h6⟩
    exact ⟨by simp [liveRoutes4, h4], by simp [liveRoutes6, h6]⟩

/-- Any native IP operation preserving `routes4_len` and `routes6_len` preserves
`IpNativeEmptyRoutes`. -/
theorem IpNativeEmptyRoutes.of_sameRouteLens {im : IpMemory}
    {s s' : StackDriven.IpState im}
    (hEmpty : IpNativeEmptyRoutes s) (hSame : SameSettled s s') :
    IpNativeEmptyRoutes s' := by
  obtain ⟨h4, h6⟩ := ipNativeEmptyRoutes_iff_lens_zero.1 hEmpty
  exact ipNativeEmptyRoutes_iff_lens_zero.2 ⟨hSame.routeLens.1.trans h4, hSame.routeLens.2.trans h6⟩

/-- An arrival keeps `IpNativeEmptyRoutes`. -/
theorem ip_arrive_keeps_empty_routes {im : IpMemory}
    {ip ip' : StackEffect.StackIp im} {now : U64}
    {below : fictionet_interface_packets.ToIp (Slice U8)} {a}
    (ha : (StackDriven.Prepare.ipTakes im).arrive ip now below = ok (a, ip'))
    (hEmpty : IpNativeEmptyRoutes ip) :
    IpNativeEmptyRoutes ip' :=
  hEmpty.of_sameRouteLens (SameFitted.of (IpLayerTop.arrive_reads StackDriven.ipMem_laws ha)).settled

/-- `InterfaceOf.new` starts with empty context routing (`noAddressing`). -/
theorem emptyContextRoutes_of_iface_new {im : IpMemory} {ipArenas : im.Arenas} {packetBytes : Usize} {D : Type} {driver : device.Device D}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : fictionet_core.Time}
    {s : ifaceOn! lm im}
    (ifaceNew : iface.InterfaceOf.new lm.mem im.mem driver arenas ipArenas address linkSources ports ipv4Ids packetBytes dev now = ok (some s, dev')) :
    EmptyContextRoutes s.cx := by
  have hAddr := (iface_new_initial_facts driver address linkSources ports ipv4Ids dev dev' now s ifaceNew).addressingNone
  unfold EmptyContextRoutes EmptyRouting
  rw [hAddr]
  simp [StackEffect.noAddressing, fictionet_layer_ip.given.Routing.NONE]

/-- `InterfaceOf.new` starts with empty IPv4 and IPv6 static route tables on `s.stack.ip`. -/
theorem ipNativeEmptyRoutes_of_iface_new {im : IpMemory} {ipArenas : im.Arenas} {packetBytes : Usize} {D : Type} {driver : device.Device D}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : fictionet_core.Time}
    {s : ifaceOn! lm im}
    (ifaceNew : iface.InterfaceOf.new lm.mem im.mem driver arenas ipArenas address linkSources ports ipv4Ids packetBytes dev now = ok (some s, dev')) :
    IpNativeEmptyRoutes s.stack.ip := by
  obtain ⟨_, _, _, _, _, _, _, _, ipStart⟩ :=
    ipNativeEvolvedRel_start_of_iface_new driver address linkSources ports ipv4Ids dev dev' now s ifaceNew
  obtain ⟨_, _, _, _, _, _, atStart⟩ := ipStart
  have hInit := ipNativeEvolvedRuns_nil_inv atStart.runsInit
  have hR4 : liveRoutes4 s.stack.ip = [] := triedRoutes4_eq_nil.mp <| by
    rw [atStart.inv.routes4_tried, ← atStart.routes4Eq, IpLayerTop.triedOrder_eq_nil, hInit.2.2.1]
  have hR6 : liveRoutes6 s.stack.ip = [] := triedRoutes6_eq_nil.mp <| by
    rw [atStart.inv.routes6_tried, ← atStart.routes6Eq, IpLayerTop.triedOrder_eq_nil, hInit.2.2.2.2.1]
  exact ⟨hR4, hR6⟩

/-- A completed `Stack.configure = ok (true, out)` with empty static routes produces
an IP state with empty static routes. -/
theorem stack_configure_true_empty_routes {im : IpMemory}
    {before out : stackOn! lm im} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {frames : List StackBoundary.Frame}
    (bounds : IpNativeLiveBounds before.ip)
    (owed : Owes (ipMem im) before.ip.host.icmp frames)
    (hEmpty : EmptyRouting routing)
    (returned : Stack.configure lm.mem im.mem before addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out)) :
    IpNativeEmptyRoutes out.ip := by
  obtain ⟨post, _⟩ := stack_configure_native_readback bounds owed returned
  have h4 : out.ip.host.routes4_len.val = 0 := by
    rw [post.routes4LenEq, hEmpty.1]
    simp
  have h6 : out.ip.host.routes6_len.val = 0 := by
    rw [post.routes6LenEq, hEmpty.2]
    simp
  exact ipNativeEmptyRoutes_iff_lens_zero.2 ⟨UScalar.eq_of_val_eq h4, UScalar.eq_of_val_eq h6⟩

end EmptyRoutePredicates

#print axioms routes6_len_eq_zero_of_liveRoutes6_nil
#print axioms ipNativeEmptyRoutes_iff_lens_zero
#print axioms emptyContextRoutes_of_iface_new
#print axioms ipNativeEmptyRoutes_of_iface_new
#print axioms stack_configure_true_empty_routes

end StackGlue.Poll
