import IpLayer.Top.Multicast.IgmpPacketRead
import IpLayer.Top.Multicast.WriteMldPacket
import IpLayer.Top.Routed.Reasons6
import IpLayer.Top.Runs.OwedFamily

/-! # Along a run an owed IPv6 message goes to an IPv6 station

`Hops6` says it, with what it rests on: the default router and the cached routes. It holds at the start and after each
event whose own messages have such a next hop. So a message for an IPv4 station is an IPv4 datagram (`Hops6.owed4`). -/

open Aeneas.Std
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend IpLayerMulticast

set_option autoImplicit false

namespace IpLayerTop

/-- The IPv6 messages owed go to IPv6 stations, and the default router and the cached routes are IPv6 addresses. -/
structure Hops6 (st : IpEvolvedState) : Prop where
  router : ∀ g, st.q.six.defaultRouter = some g → g.length = 16
  routes : SixRoutes st.q.paths
  owed : ∀ f ∈ st.q.owed, SixHop f

variable {wide cfg : HostConfig} {q' : Whole.State} {ev : Whole.Ev} {f : StackBoundary.Frame}
  {c₀ : Config} {st st' : IpEvolvedState} {e : IpNativeRoutedEv}

theorem Hops6.gateways (hops : Hops6 st) : SixGateways (st.hostConfig c₀) :=
  fun g named => hops.router g (Option.mem_toList.mp named)

/-- A message for an IPv4 station is an IPv4 datagram. -/
theorem Hops6.owed4 (hops : Hops6 st) (inside : f ∈ st.q.owed) (hop : f.nextHop.length = 4) : Owed4 f :=
  (hops.owed f inside).elim (fun four => ⟨hop, four.1, four.2⟩) fun six => by omega

theorem Hops6.start {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    {ctor : Whole.State → Prop} (start : ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor st)
    (router : ∀ g, six₀.table.defaultRouter = some g → g.length = 16) : Hops6 st := by
  obtain ⟨-, -, -, -, ⟨paths, owed, -⟩, ⟨six, -⟩, -⟩ := start
  exact ⟨six ▸ router, by rw [SixRoutes, paths.1]; nofun, by rw [owed]; nofun⟩

private theorem routerOf_length {a : U128} {g : List UInt8} (is_ : routerOf a = some g) : g.length = 16 := by
  unfold routerOf at is_
  split at is_ <;> cases is_
  simp

private theorem Hops6.taken (hops : Hops6 st) (step : TakenStep wide cfg ipChoices st.q ev q') (gateways : SixGateways wide)
    (routed : q'.owed = st.q.owed ++ owedMadeBy ev → ∀ f ∈ owedMadeBy ev, 40 ≤ f.bytes.length →
      byteAt f.bytes 0 / 16 = 6 → f.nextHop.length = 16) : Hops6 { st with q := q' } where
  router := by dsimp only; rw [takenStep_six step]; exact hops.router
  routes := takenStep_routes6 step gateways hops.routes hops.owed
  owed := takenStep_owed6 step gateways hops.routes hops.owed fun f member => by
    by_cases six : touchesHops4 ev = false
    · have packet := takenStep_makes6 six step member
      exact .inr ⟨⟨packet.long, packet.version⟩,
        routed (takenStep_adds6 six step member) f member packet.long packet.version⟩
    · exact .inl (takenStep_makes4 six step member)

private theorem recheck6_six {view : IpAdmissionView} {now : U64} {f f' : StackBoundary.Frame}
    (kept : view.recheck6 now f = some f') : SixHop f' := by
  unfold IpAdmissionView.recheck6 at kept
  split at kept
  · rename_i packet
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp kept
    exact .inr ⟨⟨packet.1, packet.2.1⟩, by simp⟩
  · cases kept

private theorem recheckBoth_six {view : IpAdmissionView} {now : U64} (owed : List StackBoundary.Frame) :
    ∀ f ∈ owed.filterMap (view.recheckBoth now), SixHop f := by
  intro f' inside
  obtain ⟨f, _, kept⟩ := List.mem_filterMap.mp inside
  unfold IpAdmissionView.recheckBoth at kept
  split at kept
  · unfold IpAdmissionView.recheck4 at kept
    split at kept
    · rename_i packet
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp kept
      exact .inl ⟨packet.1.1, packet.1.2.1⟩
    · cases kept
  · exact recheck6_six kept

private theorem recheck_six {view : IpAdmissionView} {now : U64} {owed : List StackBoundary.Frame}
    (six : ∀ f ∈ owed, SixHop f) : ∀ f ∈ owed.filterMap (view.recheck .V6 now), SixHop f := by
  intro f' inside
  obtain ⟨f, member, kept⟩ := List.mem_filterMap.mp inside
  simp only [IpAdmissionView.recheck] at kept
  split at kept
  · exact Option.some.inj kept ▸ six f member
  · exact recheck6_six kept

/-- The message of a group call goes to its group. -/
private theorem frameFrom_six (call : MulticastCall) (addrs4 : List Cidr4) (addrs6 : List Cidr6) :
    SixHop (call.frameFrom addrs4 addrs6) := by
  cases call with
  | join4 group =>
    obtain ⟨_, read⟩ := igmpPacket_read .V2Report nofun ((addrs4.head?.map (·.address)).getD 0#u32) group group
    exact .inl (encodes4_packet read.encodes)
  | leave4 group =>
    obtain ⟨_, read⟩ := igmpPacket_read .Leave nofun ((addrs4.head?.map (·.address)).getD 0#u32) igmp.ALL_ROUTERS group
    exact .inl (encodes4_packet read.encodes)
  | join6 | leave6 =>
    exact .inr ⟨⟨by simp [MulticastCall.frameFrom, MulticastCall.octetsFrom, IpLayerMulticast.mldPacket_length],
      by simp [MulticastCall.frameFrom, MulticastCall.octetsFrom, mldPacket, byteAt]⟩,
      by simpa [MulticastCall.frameFrom, MulticastCall.hop] using congrArg List.length (addrOf_v6 _).2⟩

private theorem revalidated6_six {paths : HostPaths} {owed owed' : List StackBoundary.Frame}
    (kept : Whole.Revalidated6 cfg paths owed owed') (gateways : SixGateways cfg) (routes : SixRoutes paths)
    (six : ∀ f ∈ owed, SixHop f) : ∀ f ∈ owed', SixHop f := by
  induction kept with
  | nil => exact six
  | keep4 _ _ ih => exact List.forall_mem_cons.mpr ⟨six _ (.head _), ih fun f inside => six f (.tail _ inside)⟩
  | keep6 _ packet _ first _ ih =>
    exact List.forall_mem_cons.mpr ⟨.inr ⟨packet, firstHop_six first gateways routes rfl (destination6_length packet.1)⟩,
      ih fun f inside => six f (.tail _ inside)⟩
  | drop6 _ _ _ ih => exact ih fun f inside => six f (.tail _ inside)

private theorem Hops6.reported (hops : Hops6 st) (step : Whole.HostStep (st.hosts c₀) ipChoices st.q ev q')
    (same : q'.six = st.q.six) (settings : ev.Reconfig) (quiet : ¬ ev.SetsHost) : Hops6 { st with q := q' } := by
  have moved {q : Whole.State} {v : Whole.Six} (paths : q.paths = st.q.paths) (owed : q.owed = st.q.owed)
      (is_ : Whole.Reconfigured (st.hosts c₀) q v q') : Hops6 { st with q := q' } := by
    obtain ⟨_, kept, rfl⟩ := is_
    have routes : SixRoutes { q.paths with routes := q.paths.routes.filter fun e => !e.key.ipv6 } :=
      fun e inside => hops.routes e (paths ▸ (List.mem_filter.mp inside).1)
    have router := hops.router
    rw [← same] at router
    exact ⟨router, routes, revalidated6_six kept (fun g named => router g (Option.mem_toList.mp named)) routes
      (owed ▸ hops.owed)⟩
  cases ev with
  | linkMtu link =>
    rcases step with ⟨_, rfl⟩ | ⟨_, is_⟩
    · exact { hops with }
    · refine moved ?_ ?_ is_ <;> rfl
  | linkAddress =>
    rcases step with ⟨_, rfl⟩ | ⟨_, is_⟩
    · exact hops
    · exact moved rfl rfl is_
  | setGateway4 => exact absurd trivial quiet
  | _ => exact settings.elim

private theorem redirected_six {now : Nat} {paths : HostPaths} {owed owed' : List StackBoundary.Frame}
    (moved : RedirectRerouted4 c₀ st now paths owed owed') (hops : Hops6 st) (routes : SixRoutes paths)
    (six : ∀ f ∈ owed, SixHop f) : ∀ f ∈ owed', SixHop f :=
  forall₂_six moved (fun ⟨bytes, _, hop⟩ before => by
    rcases hop with same | first | ⟨clock, _, destination, -, first⟩
    · rw [SixHop, bytes, same]; exact before
    · exact before.of_first bytes fun is v6 long => firstHopWithStatic_six (is ▸ first) hops.gateways routes v6 long
    · exact before.of_first bytes fun is v6 long =>
        firstHop_six (cfg := hostConfigTaking (hostConfigWithStatic (st.hostConfig c₀)
          (selectRoute4 st.routes4 destination clock) none) _) (is ▸ first)
          ((hops.gateways (c₀ := c₀)).static (selectRoute4 st.routes4 destination clock) none) routes v6 long) six

/-- **After an event the IPv6 messages owed go to IPv6 stations**, once those that a host event makes do. -/
theorem Hops6.step (hops : Hops6 st) (step : IpNativeRoutedStep c₀ st e st')
    (routed : ∀ ev address, e.rule = some (ev, address) → st'.q.owed = st.q.owed ++ owedMadeBy ev →
      ∀ f ∈ owedMadeBy ev, 40 ≤ f.bytes.length → byteAt f.bytes 0 / 16 = 6 → f.nextHop.length = 16) : Hops6 st' := by
  have cached {paths paths' : HostPaths} (six : SixRoutes paths)
      (kept : ∀ e ∈ paths'.routes, e.key.ipv6 = true → e ∈ paths.routes) : SixRoutes paths' :=
    fun e inside v6 => six e (kept e inside v6) v6
  cases e with
  | orderedExpire4 =>
    obtain ⟨_, _, _, _, _, made, rfl⟩ := step
    refine ⟨hops.router, hops.routes, List.forall_mem_append.mpr ⟨hops.owed, fun f member => .inl ?_⟩⟩
    rcases made with ⟨rfl, -⟩ | ⟨_, -, -, -, -, -, -, _, _, _, -, -, carries, -⟩
    · cases member
    · exact carries4Reply_packet carries f member
  | routedRedirect4 _ k =>
    cases k with
    | none =>
      obtain ⟨_, _, _, _, _, _, _, _, moved, kept, rfl⟩ := step
      have routes := cached hops.routes kept
      exact ⟨hops.router, routes, redirected_six moved hops routes hops.owed⟩
    | some _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, moved, kept, rfl⟩ := step
      have routes := cached hops.routes kept
      exact ⟨hops.router, routes, redirected_six moved hops routes hops.owed⟩
  | evolved ev =>
    replace step := step.1
    have emptied : Hops6 { st with q := { st.q with sent4 := [] } } := { hops with }
    cases ev with
    | normal ev =>
      obtain ⟨⟨quiet, _, ⟨⟨_, host, rfl⟩, -⟩, rfl⟩, same⟩ := step
      by_cases settings : ev.Reconfig
      · exact { emptied.reported host same settings quiet with }
      · exact { emptied.taken (takenStep_self.2 ((hostStep_iff settings).1 host)) hops.gateways (routed _ _ rfl) with }
    | routed =>
      obtain ⟨_, _, _, _, _, _, ⟨⟨_, whole, rfl⟩, -⟩, rfl⟩ := step
      exact { emptied.taken (takenStep_self.2 whole) (hops.gateways.static _ _) (routed _ _ rfl) with }
    | taken _ _ _ sg4 sg6 =>
      obtain ⟨_, _, _, _, _, _, _, ⟨⟨_, taken, rfl⟩, -⟩, rfl⟩ := step
      exact { emptied.taken taken (hops.gateways.static sg4 sg6) (routed _ _ rfl) with }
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
      refine ⟨fun g named => routerOf_length (fits.default ▸ named), ?_, recheckBoth_six _⟩
      intro e inside v6
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp inside)
      cases v6
    | setting ev =>
      cases ev with
      | anyIp => obtain ⟨_, rfl⟩ := step; exact ⟨hops.router, hops.routes, recheckBoth_six _⟩
      | group =>
        obtain ⟨_, _, _, rfl⟩ := step
        refine ⟨hops.router, hops.routes, List.forall_mem_append.mpr ⟨hops.owed, ?_⟩⟩
        split
        · exact List.forall_mem_singleton.mpr (frameFrom_six ..)
        · nofun
      | timeout _ ok => obtain ⟨_, rfl⟩ := IpSettingStep.timeout_iff.1 step; cases ok <;> exact { hops with }
    | configuredOut =>
      obtain ⟨_, queue, _, _, _, rfl⟩ := step
      exact { hops with owed := fun f inside => hops.owed f (queue ▸ .tail _ inside) }
    | configuredOutUnsent =>
      obtain ⟨_, queue, _, _, rfl⟩ := step
      exact { hops with owed := fun f inside => hops.owed f (queue ▸ .tail _ inside) }
    | configuredExpire4 =>
      obtain ⟨_, _, _, _, _, made, rfl⟩ := step
      refine ⟨hops.router, hops.routes, List.forall_mem_append.mpr ⟨hops.owed, fun f member => .inl ?_⟩⟩
      rcases made with ⟨rfl, -⟩ | ⟨_, -, -, -, -, -, -, _, _, _, -, -, carries, -⟩
      · cases member
      · exact carries4Reply_packet carries f member
    | configuredReconfig6 =>
      obtain ⟨-, -, -, router, cases_⟩ := step
      rcases cases_ with ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ <;>
        exact ⟨fun g named => routerOf_length (router ▸ named),
          cached hops.routes fun _ inside _ => (List.mem_filter.mp inside).1, recheck_six hops.owed⟩

end IpLayerTop
