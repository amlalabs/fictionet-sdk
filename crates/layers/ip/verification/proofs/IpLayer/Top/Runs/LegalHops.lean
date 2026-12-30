import IpLayer.Top.Admission.Words4
import IpLayer.Top.Runs.Follows
import IpLayer.Top.Runs.OwnHops

/-! # Along a run no message goes to a router at a broadcast address

`LegalHops` says it of the messages owed: a hop to the broadcast address of the link is the destination itself (RFC 1122 3.3.6). It
holds after each event whose own messages have such a hop. -/

open Aeneas.Std
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerMulticast

set_option autoImplicit false

namespace IpLayerTop

variable {cfg cfg' : HostConfig} {r4 : List routes.Route4} {r6 : List routes.Route6} {paths : HostPaths} {now : Nat} {k : PathKey}
  {hop : List UInt8} {c₀ : Config} {st st' : IpEvolvedState} {e : IpNativeRoutedEv} {f : StackBoundary.Frame}

/-- Only the broadcast addresses of the host's networks count. -/
theorem legal_of_broadcast4 (same : cfg.broadcast4 = cfg'.broadcast4) (legal : LinkBroadcastLegal cfg k hop) :
    LinkBroadcastLegal cfg' k hop := by
  simpa only [LinkBroadcastLegal, linkBroadcastLegal, linkBroadcastHop, same] using legal

private theorem legal_direct : LinkBroadcastLegal cfg k k.destination := by simp [LinkBroadcastLegal, linkBroadcastLegal]

theorem FirstHopWithStatic.legal (first : FirstHopWithStatic cfg r4 r6 paths now k hop) : LinkBroadcastLegal cfg k hop := by
  cases first <;> first | exact legal_direct | assumption

theorem OrderedFirstHopWithStatic.legal (first : OrderedFirstHopWithStatic cfg r4 r6 paths now k hop) :
    LinkBroadcastLegal cfg k hop := by
  cases first <;> first | exact legal_direct | assumption

/-- RFC 1122 3.3.6 allows the hop of each message owed. -/
def LegalHops (c₀ : Config) (st : IpEvolvedState) : Prop :=
  ∀ f ∈ st.q.owed, LinkBroadcastLegal (st.hostConfig c₀) (frameKey f) f.nextHop

private theorem gatewayHop4_legal {e4 : List Cidr4} {g hop : U32} (goes : gatewayHop4 e4 g = some hop) : bcastHop4 e4 hop =
    false := by
  unfold gatewayHop4 at goes; grind

/-- The host's own table of routes gives such a hop. -/
private theorem hop4_legal {view : IpAdmissionView} {clock : U64} (long : 20 ≤ f.bytes.length) {hop : U32}
    (goes : view.hop4 clock f.bytes = some hop) :
    LinkBroadcastLegal (hostOf view.config view.addresses4 view.addresses6 [] []) (Whole.key4 f.bytes) (natBytes 4 hop.val) := by
  have cases_ : hop = wireDestination4 f.bytes ∨ bcastHop4 view.addresses4 hop = false := by
    simp only [IpAdmissionView.hop4, IpAdmissionView.nextHop4, hop4WithStatic, staticOrDefault4] at goes
    grind [gatewayHop4_legal]
  rcases cases_ with rfl | router
  · rw [key4_words long]; exact legal_direct (k := ⟨_, _, _, _⟩)
  · exact legal_of_not_bcastHop4 _ _ _ _ _ _ rfl _ router

private theorem recheck6_legal {view : IpAdmissionView} {clock : U64} {begun : Bool} {f' : StackBoundary.Frame}
    (kept : view.recheck6 clock begun f = some f') : LinkBroadcastLegal cfg (frameKey f') f'.nextHop := by
  unfold IpAdmissionView.recheck6 at kept
  split at kept
  · rename_i packet
    have six : (frameKey f).ipv6 = true := by rw [frameKey6 packet.1 packet.2.1]; rfl
    split at kept
    · cases kept; exact legal6 six _
    · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp kept; exact legal6 six _
  · cases kept

/-- A check against the settings leaves only messages with such a hop. -/
private theorem recheckBoth_legal {view : IpAdmissionView} {clock : U64} {owed : List StackBoundary.Frame}
    (same : (hostOf view.config view.addresses4 view.addresses6 [] []).broadcast4 = cfg.broadcast4) :
    ∀ f ∈ recheckAll (view.recheckBoth clock) owed, LinkBroadcastLegal cfg (frameKey f) f.nextHop := by
  intro f' inside
  obtain ⟨begun, f, -, -, kept⟩ := recheckAll_mem inside
  unfold IpAdmissionView.recheckBoth at kept
  split at kept
  · unfold IpAdmissionView.recheck4 at kept
    split at kept
    · rename_i packet
      refine legal_of_broadcast4 same ?_
      cases begun with
      | true =>
        rw [ite_eq_left rfl] at kept
        split at kept <;> cases kept
        rwa [frameKey4 packet.1.2.1]
      | false =>
        obtain ⟨_, goes, rfl⟩ := Option.map_eq_some_iff.mp kept
        show LinkBroadcastLegal _ (frameKey f) _
        rw [frameKey4 packet.1.2.1]
        exact hop4_legal packet.1.1 goes
    · cases kept
  · exact recheck6_legal kept

private theorem recheck_legal {view : IpAdmissionView} {clock : U64} {owed : List StackBoundary.Frame}
    (legal : ∀ f ∈ owed, LinkBroadcastLegal cfg (frameKey f) f.nextHop) :
    ∀ f ∈ recheckAll (view.recheck .V6 clock) owed, LinkBroadcastLegal cfg (frameKey f) f.nextHop := by
  intro f' inside
  obtain ⟨_, f, member, -, kept⟩ := recheckAll_mem inside
  simp only [IpAdmissionView.recheck] at kept
  split at kept
  · exact Option.some.inj kept ▸ legal f member
  · exact recheck6_legal kept

private theorem revalidated6_legal {begun : Bool} {owed owed' : List StackBoundary.Frame}
    (kept : Whole.Revalidated6 cfg paths begun owed owed')
    (legal : ∀ f ∈ owed, LinkBroadcastLegal cfg' (frameKey f) f.nextHop) : ∀ f ∈ owed', LinkBroadcastLegal cfg' (frameKey f)
        f.nextHop := by
  induction kept with
  | nil => exact legal
  | keep4 _ _ ih => exact List.forall_mem_cons.mpr ⟨legal _ (.head _), ih fun f inside => legal f (.tail _ inside)⟩
  | keep6 _ packet _ _ _ ih =>
    exact List.forall_mem_cons.mpr ⟨legal6 (congrArg PathKey.ipv6 (frameKey6 packet.1 packet.2)) _,
      ih fun f inside => legal f (.tail _ inside)⟩
  | drop6 _ _ _ ih => exact ih fun f inside => legal f (.tail _ inside)

private theorem redirected_legal {paths : HostPaths} {owed owed' : List StackBoundary.Frame}
    (moved : RedirectRerouted4 c₀ st now paths owed owed') (legal : ∀ f ∈ owed, LinkBroadcastLegal (st.hostConfig c₀) (frameKey f)
        f.nextHop) :
    ∀ f ∈ owed', LinkBroadcastLegal (st.hostConfig c₀) (frameKey f) f.nextHop :=
  forall₂_each (moved_all moved fun _ => ⟨rfl, rfl, .inl rfl⟩) (fun ⟨bytes, _, hop⟩ before => by
    have key := frameKey_bytes bytes
    rw [key]
    rcases hop with same | first | ⟨_, _, _, -, first⟩
    · exact same ▸ before
    · exact first.legal
    · exact legal_of_broadcast4 (by rfl) first.legal) legal

/-- The message of a group call goes to its group. -/
private theorem frameFrom_legal (call : MulticastCall) (addrs4 : List Cidr4) (addrs6 : List Cidr6) :
    LinkBroadcastLegal cfg (frameKey (call.frameFrom addrs4 addrs6)) (call.frameFrom addrs4 addrs6).nextHop := by
  have four {kind src dst group b d} (read : IgmpPacketRead kind src dst group b d) (tos : U8) :
      LinkBroadcastLegal cfg (frameKey ⟨addrOf (.V4 (core.num.U32.to_be_bytes dst)), b, tos.val⟩)
          (addrOf (.V4 (core.num.U32.to_be_bytes dst))) := by
    have destination := (meaning4_reads read.encodes.2.2.2.2).2.2.1
    rw [read.destination] at destination
    rw [frameKey4 (encodes4_packet read.encodes).2, (addrOf_v4 dst).2]
    exact (destination : _ = natBytes 4 dst.val) ▸ legal_direct (k := Whole.key4 b)
  cases call with
  | join4 group => exact four (igmpPacket_read .V2Report nofun _ group group).choose_spec 0#u8
  | leave4 group => exact four (igmpPacket_read .Leave nofun _ igmp.ALL_ROUTERS group).choose_spec 0#u8
  | join6 | leave6 =>
    exact legal6 (congrArg PathKey.ipv6 (frameKey6
        (by simp [MulticastCall.frameFrom, MulticastCall.octetsFrom, IpLayerMulticast.mldPacket_length])
      (by simp [MulticastCall.frameFrom, MulticastCall.octetsFrom, mldPacket, byteAt]))) _

/-- **After an event each message owed has such a hop**, once those that a host event makes over IPv4 do. -/
theorem LegalHops.step (legal : LegalHops c₀ st) (step : IpNativeRoutedStep c₀ st e st')
    (made : ∀ ev address, e.rule = some (ev, address) → touchesHops4 ev ≠ false → ∀ f ∈ owedMadeBy ev,
      byteAt f.bytes 0 / 16 = 4 → LinkBroadcastLegal (st.hostConfig c₀) (frameKey f) f.nextHop) : LegalHops c₀ st' := by
  have taken {q q' : Whole.State} {wide cfg : HostConfig} {ev : Whole.Ev} (step : TakenStep wide cfg ipChoices q ev q')
      (same : wide.broadcast4 = (st.hostConfig c₀).broadcast4)
      (before : ∀ f ∈ q.owed, LinkBroadcastLegal (st.hostConfig c₀) (frameKey f) f.nextHop)
      (made : touchesHops4 ev ≠ false → ∀ f ∈ owedMadeBy ev, byteAt f.bytes 0 / 16 = 4 →
        LinkBroadcastLegal (st.hostConfig c₀) (frameKey f) f.nextHop) :
      ∀ f ∈ q'.owed, LinkBroadcastLegal (st.hostConfig c₀) (frameKey f) f.nextHop :=
    takenStep_each step (fun _ moved => forall₂_each (moved_all moved fun _ => ⟨rfl, rfl, .inl rfl⟩)
        (fun ⟨bytes, _, hop⟩ before => by
        rw [frameKey_bytes bytes]
        exact hop.elim (fun same => same ▸ before) fun first => legal_of_broadcast4 same first.legal) before) before fun f member => by
      by_cases six : touchesHops4 ev = false
      · have packet := takenStep_makes6 six step member
        exact legal6 (by rw [frameKey6 packet.long packet.version]; rfl) _
      · exact made six f member (takenStep_makes4 six step member).2
  cases e with
  | orderedExpire4 =>
    obtain ⟨_, _, _, _, _, made, rfl⟩ := step
    refine List.forall_mem_append.mpr ⟨legal, fun f member => ?_⟩
    rcases made with ⟨rfl, -⟩ | ⟨_, -, -, -, -, -, -, _, _, _, -, -, carries, each⟩
    · cases member
    · rw [frameKey4 (carries4Reply_packet carries f member).2]
      exact (each f member).2.2.legal
  | routedRedirect4 _ k =>
    cases k with
    | none => obtain ⟨_, _, _, _, _, _, _, _, moved, -, rfl⟩ := step; exact redirected_legal moved legal
    | some _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, moved, -, rfl⟩ := step
      exact redirected_legal moved legal
  | inHost _ ev _ =>
    obtain ⟨start, _, move, rfl⟩ := step.inside
    obtain ⟨first, behind⟩ := List.forall_mem_append.mp (move.each (fun _ _ => legal_direct) legal)
    exact List.forall_mem_append.mpr ⟨taken move.step (by cases ev <;> rfl) first (made _ _ rfl), behind⟩
  | evolved ev =>
    have ends := step.2.1
    replace step := step.1
    cases ev with
    | normal ev =>
      obtain ⟨⟨quiet, _, ⟨_, host, rfl⟩, rfl⟩, -⟩ := step
      by_cases settings : ev.Reconfig
      · cases ev with
        | linkMtu | linkAddress =>
          rcases host with ⟨_, rfl⟩ | ⟨_, _, kept, rfl⟩
          · exact legal
          · exact eachOwed_all kept (revalidated6_legal ·) legal
        | setGateway4 => exact absurd trivial quiet
        | _ => exact settings.elim
      · have after := taken (takenStep_self.2 ((hostStep_iff settings).1 host)) rfl legal (made _ _ rfl)
        exact after
    | routed =>
      obtain ⟨_, _, _, _, _, _, ⟨_, whole, rfl⟩, rfl⟩ := step
      have after := taken (takenStep_self.2 whole) rfl legal (made _ _ rfl)
      exact after
    | taken =>
      obtain ⟨_, _, _, _, _, _, _, ⟨_, whole, rfl⟩, rfl⟩ := step
      have after := taken whole rfl legal (made _ _ rfl)
      exact after
    | routedWrap4 =>
      obtain ⟨_, _, _, _, _, _, _, rfl, _, _, _, _, ⟨_, ⟨_, whole, rfl⟩, rfl⟩, rfl⟩ := step
      obtain ⟨-, _, -, -, -, -, rfl⟩ := whole
      exact legal
    | routedWrap6 =>
      obtain ⟨_, _, _, _, rfl, _, _, _, ⟨_, whole, rfl⟩, rfl⟩ := step
      obtain ⟨-, -, -, -, -, _, _, -, rfl⟩ := whole
      exact legal
    | commit => obtain ⟨_, rfl⟩ := step; exact recheckBoth_legal rfl
    | setting ev =>
      cases ev with
      | anyIp => obtain ⟨_, rfl⟩ := step; exact recheckBoth_legal rfl
      | group change =>
        obtain ⟨_, _, _, rfl⟩ := step
        refine List.forall_mem_append.mpr ⟨legal, ?_⟩
        split
        · exact List.forall_mem_singleton.mpr (frameFrom_legal ..)
        · nofun
      | timeout _ ok => obtain ⟨_, rfl⟩ := IpSettingStep.timeout_iff.1 step; cases ok <;> exact legal
    | configuredOut => obtain ⟨_, queue, _, _, _, _, rfl⟩ := step; exact fun f inside => legal f (queue ▸ .tail _ inside)
    | configuredOutUnsent =>
      obtain ⟨_, queue, _, _, rfl⟩ := step
      exact fun f inside => legal f (queue ▸ .tail _ ((List.dropWhile_sublist _).subset inside))
    | configuredExpire4 => cases ends
    | configuredReconfig6 =>
      obtain ⟨-, -, -, _, cases_⟩ := step
      rcases cases_ with ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ <;> exact recheck_legal legal

end IpLayerTop
