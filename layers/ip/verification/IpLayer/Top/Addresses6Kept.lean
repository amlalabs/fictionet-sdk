import IpLayer.Top.HostView
import IpLayer.Top.Routed.Inv
import IpLayer.Top.Rfc.NoticeAddress
import IpLayer.Top.Join.ReleaseToldParts
import IpLayer.Lemmas.Reconfig.Inv

/-! # Packets, unreachable notices, refusals and releases keep IP's IPv6 addresses

Only the link's address and parameter reports change IP's IPv6 addresses. Each other arrival, a
refusal from above, and releasing a held datagram keep `addresses6` in IP's reading (`IpReads`).
Under `RoutedInv`, holding no IPv6 addresses in that reading coincides with having no assigned
configured IPv6 address whenever the held list is a non-empty prefix of the assigned ones. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerMoves

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

local notation "HostState" => Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
local notation "IpState" => Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
local notation "Mem" => memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
local notation "Takes" =>
  Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused

private theorem keeps_addresses6 {mem : Mem} (laws : MemLaws mem) {ip next : IpState}
    (same : next.host.v6 = ip.host.v6 ∧ next.host.v6_len = ip.host.v6_len) :
    Keeps (fun view after => after.addresses6 = view.addresses6) mem ip next := by
  intro view reads
  obtain ⟨after, read⟩ := IpReads.exists laws next
  obtain ⟨s1, r1, e1⟩ := reads.addresses6
  obtain ⟨s2, r2, e2⟩ := read.addresses6
  rw [same.1] at r2
  cases Library.ok_inj (r1.symm.trans r2)
  exact ⟨after, read, by dsimp only; rw [e2, e1, same.2]⟩

private theorem tick_v6 {mem : Mem} {h h' : HostState} {now t : U64}
    (ran : Host.tick mem h now = ok (t, h')) :
    h'.v6 = h.v6 ∧ h'.v6_len = h.v6_len := by
  have same := (host_tick_moves ran).1.settings
  simp only [hostSettings, Prod.mk.injEq] at same
  exact same.2.2.2.2.2.2.2.2.2

private theorem owed_v6 {h h' : HostState} {x : Result HostState}
    (frame : x = Std.bind x fun r => ok (withOwed h (hostOwed r))) (ran : x = ok h') :
    h'.v6 = h.v6 ∧ h'.v6_len = h.v6_len := by
  rw [ran, bind_ok] at frame
  rw [Library.ok_inj frame]
  exact ⟨rfl, rfl⟩

/-- A packet or an unreachable-next-hop notice leaves the IPv6 addresses held by IP as they were. -/
theorem arrive_keeps_addresses6 {mem : Mem} (laws : MemLaws mem) {ip next : IpState} {now : U64}
    {below : fictionet_interface_packets.ToIp (Slice U8)} {taken}
    (other : match below with | .Address _ | .Parameters _ => False | _ => True)
    (run : (Takes mem).arrive ip now below = ok (taken, next)) :
    Keeps (fun view after => after.addresses6 = view.addresses6) mem ip next := by
  cases below with
  | Address _ | Parameters _ => exact other.elim
  | Packet _ =>
    dsimp only [Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused] at run
    exact keeps_addresses6 laws (ip_arrive_moves laws run).2.kept_v6
  | Unreachable _ =>
    dsimp only [Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused] at run
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive at run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, dropped, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, lower, run⟩ := Library.bind_ok_inv run
    cases (Library.ok_pair_inj run).2
    exact keeps_addresses6 laws
      ((ip_unreachable_moves (now := now) dropped).progressed
        (learns := (IpLayerHost.redirOf · = none)) lower).kept_v6

/-- Refusing a datagram from above leaves the IPv6 addresses held by IP as they were. -/
theorem refused_keeps_addresses6 {mem : Mem} (laws : MemLaws mem) {ip next : IpState} {now : U64} {why}
    (run : (Takes mem).refused ip now why = ok next) :
    Keeps (fun view after => after.addresses6 = view.addresses6) mem ip next := by
  refine keeps_addresses6 laws ?_
  dsimp only [Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused] at run
  walk run next
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
  answer_steps
  · exact ⟨rfl, rfl⟩
  · have h1 := tick_v6 ‹_›; have h2 := owed_v6 (v6_refused_owed ..) ‹_›
    exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
  · have h1 := tick_v6 ‹_›; have h2 := owed_v6 (v4_refused_owed ..) ‹_›
    exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

/-- Releasing a held datagram leaves the IPv6 addresses held by IP as they were. -/
theorem release_keeps_addresses6 {mem : Mem} (laws : MemLaws mem) {ip next : IpState} {now : U64}
    {refused : Option (Option Refused)}
    (run : (Ip.Insts.Fictionet_coreLayerHoldsOptionRefused mem).release ip now refused = ok next) :
    Keeps (fun view after => after.addresses6 = view.addresses6) mem ip next := by
  refine keeps_addresses6 laws ?_
  dsimp only [Ip.Insts.Fictionet_coreLayerHoldsOptionRefused] at run
  by_cases hh : ip.reasm.holding < ip.reasm.count
  · rcases refused with _ | _ | w
    · have frame := release_host mem ip ip.host now none (fun _ _ h => by cases h)
      rw [show { ip with host := ip.host } = ip from rfl, run, bind_ok] at frame
      have heq := congrArg Ip.host (Library.ok_inj frame)
      dsimp only at heq
      rw [heq]; exact ⟨rfl, rfl⟩
    · have frame := release_host mem ip ip.host now (some none) (fun _ _ h => by cases h)
      rw [show { ip with host := ip.host } = ip from rfl, run, bind_ok] at frame
      have heq := congrArg Ip.host (Library.ok_inj frame)
      dsimp only at heq
      rw [heq]; exact ⟨rfl, rfl⟩
    · obtain ⟨_, _, tick⟩ := IpLayerHost.host_tick_val mem ip.host now
      have frame := release_owed_only mem hh tick.run run
      rw [frame, tick.host_eq]
      exact ⟨rfl, rfl⟩
  · have frame := release_host mem ip ip.host now refused (fun _ h => absurd h hh)
    rw [show { ip with host := ip.host } = ip from rfl, run, bind_ok] at frame
    have heq := congrArg Ip.host (Library.ok_inj frame)
    dsimp only at heq
    rw [heq]; exact ⟨rfl, rfl⟩

/-- Under `RoutedInv`, if IP's held IPv6 addresses are a non-empty prefix of those assigned,
IP holds no IPv6 addresses in its reading iff none of its configured IPv6 addresses is assigned. -/
theorem RoutedInv.addresses6_empty_iff {mem : Mem} {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : IpState} {q : FictionetSpec.Ip.Host.Whole.State} {view : IpHostView} {room : Nat}
    (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q)
    (reads : IpReads mem s view)
    (held : q.six.held = q.six.assigned.take room)
    (pos : 0 < room) :
    view.addresses6 = [] ↔ IpLayerSix.assignedFrom s.host.six 0 = [] := by
  obtain ⟨s1, r1, _, take1⟩ := inv.addr6
  obtain ⟨s2, r2, take2⟩ := reads.addresses6
  cases Library.ok_inj (r1.symm.trans r2)
  have hview : view.addresses6 = e6 := take2.trans take1
  have hheld : e6.map IpLayerSend.cidr6Of =
      ((IpLayerSix.assignedFrom s.host.six 0).map IpLayerSend.cidr6Of).take room := by
    rw [← inv.six.held, held, IpLayerReconfig.assigned_configuredOf s.host.six q.six inv.six.configured]
  rw [hview]
  constructor
  · intro he6
    rw [he6] at hheld
    cases h : IpLayerSix.assignedFrom s.host.six 0 with
    | nil => rfl
    | cons x xs =>
      cases room with
      | zero => omega
      | succ k => simp [h] at hheld
  · intro ha
    rw [ha] at hheld
    cases e6 with
    | nil => rfl
    | cons x xs => simp at hheld

end IpLayerTop
