import IpLayer.Top.Multicast.IgmpPacketRead
import IpLayer.Top.Multicast.WriteMldPacket
import IpLayer.Top.Routed.Reasons6
import IpLayer.Top.Runs.EvolvedStep
import IpLayer.Top.Runs.OwedFamily

/-! # Along a run an owed message goes to a station of its own family

`OwnHops` says it, with what it rests on: the default routers and the cached routes. It holds at the start and after
each event whose own messages have such a next hop. So a message for an IPv4 station is an IPv4 datagram
(`OwnHops.owed4`). -/

open Aeneas.Std
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend IpLayerMulticast

set_option autoImplicit false

namespace IpLayerTop

/-- The messages owed go to stations of their own family, and so do the default routers and the cached routes. -/
structure OwnHops (st : IpEvolvedState) : Prop where
  router4 : ∀ g, st.q.gateway4 = some g → g.length = 4
  router6 : ∀ g, st.q.six.defaultRouter = some g → g.length = 16
  routes : OwnRoutes st.q.paths
  owed : ∀ f ∈ st.q.owed, OwnHop f

variable {wide cfg : HostConfig} {q' : Whole.State} {ev : Whole.Ev} {f : StackBoundary.Frame}
  {c₀ : Config} {st st' : IpEvolvedState} {e : IpNativeRoutedEv}

theorem OwnHops.gateways (hops : OwnHops st) : OwnGateways (st.hostConfig c₀) :=
  fun
  | false => fun g named => hops.router4 g (Option.mem_toList.mp named)
  | true => fun g named => hops.router6 g (Option.mem_toList.mp named)

/-- A message for an IPv4 station is an IPv4 datagram. -/
theorem OwnHops.owed4 (hops : OwnHops st) (inside : f ∈ st.q.owed) (hop : f.nextHop.length = 4) : Owed4 f :=
  (hops.owed f inside).resolve_right fun six => by omega

private theorem ipGateway4_length {a : U32} {g : List UInt8} (is_ : RfcFormIpReading.ipGateway4 a = some g) :
    g.length = 4 := by
  unfold RfcFormIpReading.ipGateway4 at is_
  split at is_ <;> cases is_
  simp

private theorem routerOf_length {a : U128} {g : List UInt8} (is_ : routerOf a = some g) : g.length = 16 := by
  unfold routerOf at is_
  split at is_ <;> cases is_
  simp

theorem OwnHops.start {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    {ctor : Whole.State → Prop} (start : ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor st)
    (router : ∀ g, six₀.table.defaultRouter = some g → g.length = 16) : OwnHops st := by
  obtain ⟨-, -, -, -, -, -, ⟨paths, owed, -⟩, ⟨six, gateway, -⟩, -⟩ := start
  exact ⟨fun g named => ipGateway4_length (gateway.symm.trans named), six ▸ router,
    fun _ => by rw [Routes, paths.1]; nofun, by rw [owed]; nofun⟩

private theorem OwnHops.taken (hops : OwnHops st) (step : TakenStep wide cfg ipChoices st.q ev q')
    (gateways : OwnGateways wide)
    (routed4 : touchesHops4 ev ≠ false → ∀ f ∈ owedMadeBy ev, 20 ≤ f.bytes.length → byteAt f.bytes 0 / 16 = 4 →
      f.nextHop.length = 4)
    (routed6 : q'.owed = st.q.owed ++ owedMadeBy ev → ∀ f ∈ owedMadeBy ev, 40 ≤ f.bytes.length →
      byteAt f.bytes 0 / 16 = 6 → f.nextHop.length = 16) : OwnHops { st with q := q' } where
  router4 := by dsimp only; rw [ipEvolved_takenStep_gateway4 step]; exact hops.router4
  router6 := by dsimp only; rw [takenStep_six step]; exact hops.router6
  routes six := takenStep_toward step (gateways six) redirect_own (hops.routes six)
  owed := takenStep_ownHop step gateways hops.routes hops.owed fun f member => by
    by_cases six : touchesHops4 ev = false
    · have packet := takenStep_makes6 six step member
      exact .inr ⟨⟨packet.long, packet.version⟩,
        routed6 (takenStep_adds6 six step member) f member packet.long packet.version⟩
    · have ⟨long, version⟩ := takenStep_makes4 six step member
      exact .inl ⟨routed4 six f member long version, long, version⟩

private theorem recheck6_own {view : IpAdmissionView} {now : U64} {f f' : StackBoundary.Frame}
    (kept : view.recheck6 now f = some f') : OwnHop f' := by
  unfold IpAdmissionView.recheck6 at kept
  split at kept
  · rename_i packet
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp kept
    exact .inr ⟨⟨packet.1, packet.2.1⟩, by simp⟩
  · cases kept

private theorem recheckBoth_own {view : IpAdmissionView} {now : U64} (owed : List StackBoundary.Frame) :
    ∀ f ∈ owed.filterMap (view.recheckBoth now), OwnHop f := by
  intro f' inside
  obtain ⟨f, _, kept⟩ := List.mem_filterMap.mp inside
  unfold IpAdmissionView.recheckBoth at kept
  split at kept
  · unfold IpAdmissionView.recheck4 at kept
    split at kept
    · rename_i packet
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp kept
      exact .inl ⟨by simp, packet.1.1, packet.1.2.1⟩
    · cases kept
  · exact recheck6_own kept

private theorem recheck_own {view : IpAdmissionView} {now : U64} {owed : List StackBoundary.Frame}
    (own : ∀ f ∈ owed, OwnHop f) : ∀ f ∈ owed.filterMap (view.recheck .V6 now), OwnHop f := by
  intro f' inside
  obtain ⟨f, member, kept⟩ := List.mem_filterMap.mp inside
  simp only [IpAdmissionView.recheck] at kept
  split at kept
  · exact Option.some.inj kept ▸ own f member
  · exact recheck6_own kept

/-- The message of a group call goes to its group. -/
theorem frameFrom_own (call : MulticastCall) (addrs4 : List Cidr4) (addrs6 : List Cidr6) :
    OwnHop (call.frameFrom addrs4 addrs6) := by
  have to_four (group : U32) : (addrOf (.V4 (core.num.U32.to_be_bytes group))).length = 4 := by
    simpa using congrArg List.length (addrOf_v4 group).2
  cases call with
  | join4 group =>
    obtain ⟨_, read⟩ := igmpPacket_read .V2Report nofun ((addrs4.head?.map (·.address)).getD 0#u32) group group
    exact .inl ⟨to_four _, (encodes4_packet read.encodes).1, (encodes4_packet read.encodes).2⟩
  | leave4 group =>
    obtain ⟨_, read⟩ := igmpPacket_read .Leave nofun ((addrs4.head?.map (·.address)).getD 0#u32) igmp.ALL_ROUTERS group
    exact .inl ⟨to_four _, (encodes4_packet read.encodes).1, (encodes4_packet read.encodes).2⟩
  | join6 | leave6 =>
    exact .inr ⟨⟨by simp [MulticastCall.frameFrom, MulticastCall.octetsFrom, IpLayerMulticast.mldPacket_length],
      by simp [MulticastCall.frameFrom, MulticastCall.octetsFrom, mldPacket, byteAt]⟩,
      by simpa [MulticastCall.frameFrom, MulticastCall.hop] using congrArg List.length (addrOf_v6 _).2⟩

private theorem revalidated6_own {paths : HostPaths} {owed owed' : List StackBoundary.Frame}
    (kept : Whole.Revalidated6 cfg paths owed owed') (gateways : OwnGateways cfg) (routes : OwnRoutes paths)
    (own : ∀ f ∈ owed, OwnHop f) : ∀ f ∈ owed', OwnHop f := by
  induction kept with
  | nil => exact own
  | keep4 _ _ ih => exact List.forall_mem_cons.mpr ⟨own _ (.head _), ih fun f inside => own f (.tail _ inside)⟩
  | keep6 _ packet _ first _ ih =>
    exact List.forall_mem_cons.mpr ⟨.inr ⟨packet, firstHop_own first gateways routes (key6_own packet.1)⟩,
      ih fun f inside => own f (.tail _ inside)⟩
  | drop6 _ _ _ ih => exact ih fun f inside => own f (.tail _ inside)

private theorem OwnHops.reported (hops : OwnHops st) (step : Whole.HostStep (st.hosts c₀) ipChoices st.q ev q')
    (same : q'.six = st.q.six) (settings : ev.Reconfig) (quiet : ¬ ev.SetsHost) : OwnHops { st with q := q' } := by
  have moved {q : Whole.State} {v : Whole.Six} (gateway : q.gateway4 = st.q.gateway4) (paths : q.paths = st.q.paths)
      (owed : q.owed = st.q.owed) (is_ : Whole.Reconfigured (st.hosts c₀) q v q') : OwnHops { st with q := q' } := by
    obtain ⟨_, kept, rfl⟩ := is_
    have routes : OwnRoutes { q.paths with routes := q.paths.routes.filter fun e => !e.key.ipv6 } :=
      fun six e inside => hops.routes six e (paths ▸ (List.mem_filter.mp inside).1)
    have now : OwnHops { st with q := { q with six := { v with held := v.assigned } } } := ⟨gateway ▸ hops.router4,
      (show { v with held := v.assigned } = st.q.six from same) ▸ hops.router6, paths ▸ hops.routes, owed ▸ hops.owed⟩
    exact ⟨now.router4, now.router6, routes, revalidated6_own kept now.gateways routes now.owed⟩
  cases ev with
  | linkMtu link =>
    rcases step with ⟨_, rfl⟩ | ⟨_, is_⟩
    · exact { hops with }
    · refine moved ?_ ?_ ?_ is_ <;> rfl
  | linkAddress =>
    rcases step with ⟨_, rfl⟩ | ⟨_, is_⟩
    · exact hops
    · exact moved rfl rfl rfl is_
  | setGateway4 => exact absurd trivial quiet
  | _ => exact settings.elim

private theorem redirected_own {now : Nat} {paths : HostPaths} {owed owed' : List StackBoundary.Frame}
    (moved : RedirectRerouted4 c₀ st now paths owed owed') (hops : OwnHops st) (routes : OwnRoutes paths)
    (own : ∀ f ∈ owed, OwnHop f) : ∀ f ∈ owed', OwnHop f :=
  forall₂_each moved (fun ⟨bytes, _, hop⟩ before => before.of_first bytes fun destination => by
    rcases hop with same | first | ⟨_, _, _, -, first⟩
    · exact same ▸ before.length
    · exact firstHopWithStatic_own first hops.gateways routes destination
    · exact firstHop_own (cfg := hostConfigTaking _ _) first ((hops.gateways (c₀ := c₀)).static _ none) routes
        destination) own

/-- **After an event each message owed goes to a station of its family**, once those that a host event makes do. -/
theorem OwnHops.step (hops : OwnHops st) (step : IpNativeRoutedStep c₀ st e st')
    (routed4 : ∀ ev address, e.rule = some (ev, address) → touchesHops4 ev ≠ false → ∀ f ∈ owedMadeBy ev,
      20 ≤ f.bytes.length → byteAt f.bytes 0 / 16 = 4 → f.nextHop.length = 4)
    (routed6 : ∀ ev address, e.rule = some (ev, address) → st'.q.owed = st.q.owed ++ owedMadeBy ev →
      ∀ f ∈ owedMadeBy ev, 40 ≤ f.bytes.length → byteAt f.bytes 0 / 16 = 6 → f.nextHop.length = 16) : OwnHops st' := by
  cases e with
  | orderedExpire4 =>
    obtain ⟨_, _, _, _, _, made, rfl⟩ := step
    refine { hops with owed := List.forall_mem_append.mpr ⟨hops.owed, fun f member => .inl ?_⟩ }
    rcases made with ⟨rfl, -⟩ | ⟨_, -, -, -, -, -, -, _, _, _, -, -, carries, each⟩
    · cases member
    · have packet := carries4Reply_packet carries f member
      exact ⟨orderedFirstHop_own (each f member).2.2 hops.gateways hops.routes (key4_own packet.1), packet.1, packet.2⟩
  | routedRedirect4 _ k =>
    cases k with
    | none =>
      obtain ⟨_, _, _, _, _, _, _, answer, moved, -, rfl⟩ := step
      have routes six := answer4_toward answer.2 redirect_own (hops.routes six)
      exact ⟨hops.router4, hops.router6, routes, redirected_own moved hops routes hops.owed⟩
    | some _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, answer, moved, -, rfl⟩ := step
      have routes six := answer4_toward answer.2 redirect_own (hops.routes six)
      exact ⟨hops.router4, hops.router6, routes, redirected_own moved hops routes hops.owed⟩
  | evolved ev =>
    have ends := step.2.1
    replace step := step.1
    have emptied : OwnHops { st with q := { st.q with sent4 := [] } } := { hops with }
    cases ev with
    | normal ev =>
      obtain ⟨⟨quiet, _, ⟨⟨_, host, rfl⟩, -⟩, rfl⟩, same⟩ := step
      by_cases settings : ev.Reconfig
      · exact { emptied.reported host same settings quiet with }
      · exact { emptied.taken (takenStep_self.2 ((hostStep_iff settings).1 host)) hops.gateways
                (routed4 _ _ rfl) (routed6 _ _ rfl) with }
    | routed =>
      obtain ⟨_, _, _, _, _, _, ⟨⟨_, whole, rfl⟩, -⟩, rfl⟩ := step
      exact { emptied.taken (takenStep_self.2 whole) (hops.gateways.static _ _) (routed4 _ _ rfl)
                (routed6 _ _ rfl) with }
    | taken _ _ _ sg4 sg6 =>
      obtain ⟨_, _, _, _, _, _, _, ⟨⟨_, taken, rfl⟩, -⟩, rfl⟩ := step
      exact { emptied.taken taken (hops.gateways.static sg4 sg6) (routed4 _ _ rfl) (routed6 _ _ rfl) with }
    | routedWrap4 =>
      obtain ⟨_, _, _, _, _, _, _, rfl, _, _, _, _, ⟨_, ⟨⟨_, whole, rfl⟩, -⟩, rfl⟩, rfl⟩ := step
      obtain ⟨-, _, -, -, -, -, rfl⟩ := whole
      exact { hops with }
    | routedWrap6 =>
      obtain ⟨_, _, _, _, rfl, _, _, _, ⟨_, whole, rfl⟩, rfl⟩ := step
      obtain ⟨-, -, -, -, -, _, _, -, rfl⟩ := whole
      exact { hops with }
    | commit =>
      obtain ⟨fits, rfl⟩ := step
      refine ⟨fun g named => ipGateway4_length named, fun g named => routerOf_length (fits.default ▸ named), ?_,
        recheckBoth_own _⟩
      intro six e inside family
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp inside)
      exact .inr (redirect_own family.symm _)
    | setting ev =>
      cases ev with
      | anyIp => obtain ⟨_, rfl⟩ := step; exact { hops with owed := recheckBoth_own _ }
      | group =>
        obtain ⟨_, _, _, rfl⟩ := step
        refine { hops with owed := List.forall_mem_append.mpr ⟨hops.owed, ?_⟩ }
        split
        · exact List.forall_mem_singleton.mpr (frameFrom_own ..)
        · nofun
      | timeout _ ok => obtain ⟨_, rfl⟩ := IpSettingStep.timeout_iff.1 step; cases ok <;> exact { hops with }
    | configuredOut =>
      obtain ⟨_, queue, _, _, _, rfl⟩ := step
      exact { hops with owed := fun f inside => hops.owed f (queue ▸ .tail _ inside) }
    | configuredOutUnsent =>
      obtain ⟨_, queue, _, _, rfl⟩ := step
      exact { hops with owed := fun f inside => hops.owed f (queue ▸ .tail _ inside) }
    | configuredExpire4 => cases ends
    | configuredReconfig6 =>
      obtain ⟨-, -, -, router, cases_⟩ := step
      rcases cases_ with ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ <;>
        exact ⟨hops.router4, fun g named => routerOf_length (router ▸ named),
          fun six e inside => hops.routes six e (List.mem_filter.mp inside).1, recheck_own hops.owed⟩

end IpLayerTop
