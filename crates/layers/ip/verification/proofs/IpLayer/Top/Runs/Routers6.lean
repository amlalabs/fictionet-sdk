import IpLayer.Top.Form.InsideMove
import IpLayer.Top.Form.TableMoves
import IpLayer.Top.Runs.LinkRefused
import IpLayer.Top.Runs.RoutesToward
import IpLayer.Top.Runs.Setting
import IpLayer.Top.Runs.TakenState

/-! # The IPv6 routers a run knows, and the hops it asks for

A host learns an IPv6 router from a configuration, or from the link's parameters: `NamesRouters c R e` says that the event `e`
names only ones with `R`. Along such events each router the host knows has `R` (`Routers6.step`), and the hop of an IPv6
request that goes down to the link is one with `R`, or the destination, which is never `::` or `::1` (`Routers6.asked`). -/

open Aeneas.Std Machines
open FictionetSpec.Ip FictionetSpec.Ip.Host
open fictionet_layer_ip IpLayerWire IpLayerHost

set_option autoImplicit false

namespace IpLayerTop

/-- An IPv6 address, neither the unspecified address nor the loopback address. -/
def Station6 (a : List UInt8) : Prop := a.length = 16 ∧ a ≠ List.replicate 16 0 ∧ a ≠ List.replicate 15 0 ++ [1]

theorem station6_iff {a : U128} : Station6 (natBytes 16 a.val) ↔ 1 < a.val := by
  have other (n : Nat) (small : n < 2 ^ 128) : natBytes 16 a.val ≠ natBytes 16 n ↔ a.val ≠ n :=
    not_congr ⟨natBytes16_inj _ _ (by scalar_tac) small, congrArg _⟩
  exact (and_iff_right (FictionetSpec.Ip.Host.Witness.natBytes_length ..)).trans
    ((and_congr (other 0 (by decide)) (other 1 (by decide))).trans (by omega))

/-- Each IPv6 router that the event names is one with `R`: the gateway and the routes of a configuration, and the router in
the link's parameters. -/
structure NamesRouters (c : Config) (R : List UInt8 → Prop) (e : IpNativeRoutedEv) : Prop where
  gateway : ∀ change, e = .evolved (.commit change) → ∀ g, change.six.gateway = some g → R g
  static : ∀ change, e = .evolved (.commit change) → ∀ r ∈ change.routes6, R (natBytes 16 r.gateway.val)
  link : ∀ l, .linkParameters l ∈ ipNativeRoutedBelow c e → ∀ g, l.router = some g → R g

/-- Each IPv6 router that the host knows is one with `R`. -/
structure Routers6 (R : List UInt8 → Prop) (st : IpEvolvedState) : Prop where
  gateway : ∀ g, st.q.six.gateway = some g → R g
  link : ∀ g, st.q.six.router = some g → R g
  static : ∀ r ∈ st.routes6, R (natBytes 16 r.gateway.val)
  routes : Routes true R st.q.paths

variable {R : List UInt8 → Prop} {c : Config} {st st' : IpEvolvedState} {e : IpNativeRoutedEv}

theorem Routers6.start {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {ctor : Whole.State → Prop}
    (start : ipEvolvedStart c e4₀ g4 g6 six₀ ctor st) (gateway : six₀.table.gateway = none)
    (router : six₀.table.router = none) : Routers6 R st := by
  obtain ⟨-, -, -, -, static, -, ⟨paths, -⟩, ⟨six, -⟩, -⟩ := start
  replace six : st.q.six = six₀.table := six
  exact ⟨by rw [six, gateway]; nofun, by rw [six, router]; nofun, by rw [static]; nofun, by rw [Routes, paths.1]; nofun⟩

private theorem Routers6.gateways (known : Routers6 R st) : Gateways true R (st.hostConfig c) := by
  intro g named
  replace named : st.q.six.defaultRouter = some g := Option.mem_toList.mp named
  unfold Whole.Six.defaultRouter at named
  cases is : st.q.six.gateway with
  | none => rw [is] at named; exact known.link g named
  | some => rw [is] at named; exact known.gateway g (is.trans named)

/-- So it is of the host for a packet that stays inside. -/
private theorem Gateways.inside (gateways : Gateways true R (st.hostConfig c)) {ev : Whole.Ev} {taken : TakenAddress} :
    Gateways true R (sizesInside ev st.q (insideHost (hostConfigTaking (st.hostConfig c) taken))) := by
  unfold sizesInside
  split <;> exact gateways

private theorem Routers6.withStatic (known : Routers6 R st) {now : Nat} {sg4 : Option U32} {sg6 : Option U128}
    (chosen : ∀ gw, sg6 = some gw → ∃ to_, LongestPrefixRoute6 (st.routes6.map toSpecRoute6) to_ now (some gw.bv)) :
    Gateways true R (hostConfigWithStatic (st.hostConfig c) sg4 sg6) := by
  refine known.gateways.withStatic nofun fun _ gw is => ?_
  obtain ⟨_, _, row, -, same, -⟩ := chosen gw is
  obtain ⟨r, inside, rfl⟩ := List.mem_map.mp row
  exact UScalar.eq_of_val_eq (congrArg BitVec.toNat same) ▸ known.static r inside

private theorem Routers6.kept (known : Routers6 R st) (six : st'.q.six = st.q.six) (static : st'.routes6 = st.routes6)
    (routes : Routes true R st'.q.paths) : Routers6 R st' :=
  ⟨six ▸ known.gateway, six ▸ known.link, static ▸ known.static, routes⟩

private theorem Routes.filter {paths : HostPaths} (routes : Routes true R paths) (keep : RouteEntry → Bool) :
    Routes true R { paths with routes := paths.routes.filter keep } :=
  fun e inside => routes e (List.mem_of_mem_filter inside)

/-- A plain step of the host keeps the routes it caches as `R` asks. -/
private theorem hostStep_routes6 {q q' : Whole.State} {ev : Whole.Ev} (quiet : ¬ ev.SetsHost)
    (gateways : Gateways true R ((st.hosts c).now q)) (routes : Routes true R q.paths)
    (step : Whole.HostStep (st.hosts c) ipChoices q ev q') : Routes true R q'.paths := by
  by_cases settings : ev.Reconfig
  · cases ev with
    | linkMtu | linkAddress =>
      rcases step with ⟨-, rfl⟩ | ⟨-, _, -, rfl⟩
      · exact routes
      · exact routes.filter _
    | setGateway4 => exact absurd trivial quiet
    | _ => exact settings.elim
  · exact takenStep_toward (takenStep_self.2 ((Whole.hostStep_iff settings).1 step)) gateways nofun routes

/-- **After an event that names only routers with `R` the host knows no other.** -/
theorem Routers6.step (known : Routers6 R st) (names : NamesRouters c R e) (step : IpNativeRoutedStep c st e st') :
    Routers6 R st' := by
  have kept6 {paths : HostPaths} (kept : ∀ e ∈ paths.routes, e.key.ipv6 = true → e ∈ st.q.paths.routes) :
      Routes true R paths :=
    fun e inside six => known.routes e (kept e inside six) six
  cases e with
  | orderedExpire4 => obtain ⟨_, -, -, -, -, -, rfl⟩ := step; exact { known with }
  | inHost =>
    obtain ⟨_, _, move, rfl⟩ := step.inside
    exact known.kept (takenStep_six move.step :) rfl (takenStep_toward move.step (known.gateways (c := c)).inside nofun
        known.routes :)
  | routedRedirect4 _ k =>
    cases k with
    | none => obtain ⟨-, -, -, -, -, _, _, -, -, kept, rfl⟩ := step; exact { known with routes := kept6 kept }
    | some =>
      obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, kept, rfl⟩ := step
      exact { known with routes := kept6 kept }
  | evolved ev =>
    replace step := step.1
    cases ev with
    | normal =>
      obtain ⟨⟨quiet, _, ⟨_, host, rfl⟩, rfl⟩, same⟩ := step
      exact known.kept same rfl (hostStep_routes6 (q := { st.q with sent4 := [] }) quiet known.gateways known.routes host :)
    | commit change =>
      obtain ⟨fits, rfl⟩ := step
      refine ⟨names.gateway change rfl, fun g is => known.link g (fits.router ▸ is), names.static change rfl, ?_⟩
      intro e inside six
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp inside)
      cases six
    | configuredReconfig6 =>
      obtain ⟨⟨-, made⟩, -, -, -, moved⟩ := step
      rcases moved with ⟨l, rfl, rfl⟩ | ⟨report, rfl, rfl⟩ <;> subst made
      · exact ⟨known.gateway, names.link l (List.mem_singleton_self _), known.static, known.routes.filter _⟩
      · cases report <;> exact ⟨known.gateway, known.link, known.static, known.routes.filter _⟩
    | routed =>
      have table := (IpEvolvedStep.move step).keeps_table (by simp) (by simp) (by simp)
      obtain ⟨-, -, -, -, chosen, _, ⟨_, whole, rfl⟩, rfl⟩ := step
      exact known.kept table.1 rfl (takenStep_toward (q := { st.q with sent4 := [] })
        (takenStep_self.2 whole) (known.withStatic chosen) nofun known.routes :)
    | taken _ _ address sg4 sg6 =>
      have table := (IpEvolvedStep.move step).keeps_table (by simp) (by simp) (by simp)
      obtain ⟨-, -, -, -, -, chosen, _, ⟨_, taken, rfl⟩, rfl⟩ := step
      exact known.kept table.1 rfl (takenStep_toward (q := { st.q with sent4 := [] })
        (wide := hostConfigTaking (hostConfigWithStatic (st.hostConfig c) sg4 sg6) address) taken
        (known.withStatic (sg4 := sg4) chosen) nofun known.routes :)
    | routedWrap4 =>
      have table := (IpEvolvedStep.move step).keeps_table (by simp) (by simp) (by simp)
      obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, ⟨_, -, rfl⟩, rfl⟩ := step
      exact known.kept table.1 rfl known.routes
    | routedWrap6 =>
      have table := (IpEvolvedStep.move step).keeps_table (by simp) (by simp) (by simp)
      obtain ⟨_, _, _, _, -, -, -, -, ⟨_, -, rfl⟩, rfl⟩ := step
      exact known.kept table.1 rfl known.routes
    | setting ev =>
      cases ev with
      | anyIp => obtain ⟨-, rfl⟩ := step; exact { known with }
      | group => obtain ⟨-, -, -, rfl⟩ := step; exact { known with }
      | timeout _ ok => obtain ⟨-, rfl⟩ := IpSettingStep.timeout_iff.1 step; cases ok <;> exact { known with }
    | configuredOut => obtain ⟨_, -, -, -, -, -, rfl⟩ := step; exact { known with }
    | configuredOutUnsent => obtain ⟨_, -, -, -, rfl⟩ := step; exact { known with }
    | groupOut => obtain ⟨_, -, -, rfl⟩ := step; exact { known with }
    | groupOutUnsent => obtain ⟨_, -, rfl⟩ := step; exact { known with }
    | configuredExpire4 => obtain ⟨_, -, -, -, -, -, rfl⟩ := step; exact { known with }

theorem Routers6.runs {log : List IpNativeRoutedEv} (known : Routers6 R st) (names : ∀ e ∈ log, NamesRouters c R e)
    (runs : Rfc.Runs (· = st) (IpNativeRoutedStep c) log st') : Routers6 R st' := by
  induction runs with
  | nil same => exact same ▸ known
  | snoc _ step ih =>
    rw [List.forall_mem_append] at names
    exact (ih names.1).step (List.forall_mem_singleton.mp names.2) step

/-- An IPv6 packet that a host sends to the network goes neither to `::` nor to `::1` (RFC 4291 sections 2.5.2, 2.5.3). -/
private theorem built_to_station {cfg : HostConfig} {req : Send} {f : StackBoundary.Frame} (built : Ipv6Built cfg req f) :
    Station6 req.destination := by
  obtain ⟨-, -, long, -, _, _, -, ⟨-, -, specified, -, remote⟩, -, -, -, -, to_, -⟩ := built
  exact ⟨long, fun is => specified (by rw [to_, is]; decide), fun is => (remote rfl).2.1 (by rw [to_, is]; decide)⟩

private theorem unsent_toward {wide cfg : HostConfig} {q q' : Whole.State} {ev : Whole.Ev} {H : Whole.Hosts}
    {ch : Whole.Choices} {req : Whole.SendRequest} {hop : List UInt8} {bytes tos : Nat} (step : TakenStep wide cfg ch q ev q')
    (gateways : Gateways true R wide) (routes : Routes true R q.paths)
    (asked : .request req ∈ (Whole.whole H ch).above ev)
    (gave : .request hop bytes tos ∈ (Whole.whole H ch).down ev) (six : req.ipv6 = true) :
    (hop = req.destination ∧ Station6 hop) ∨ R hop := by
  rcases unsent_event asked gave with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
  · obtain ⟨-, -, -, _, ⟨four, -⟩, -⟩ := step.1 (List.replicate _ 0) List.length_replicate
    exact absurd (six.symm.trans four) nofun
  · obtain ⟨-, -, -, first, _, built, -⟩ := step.1 (List.replicate _ 0) List.length_replicate
    exact (firstHop_toward first gateways routes six).imp_left fun same => ⟨same, same ▸ built_to_station built⟩

/-- **The hop of an IPv6 request that goes down to the link** is its destination, neither `::` nor `::1`, or a router with
`R`. -/
theorem Routers6.asked (known : Routers6 R st) (step : IpNativeRoutedStep c st e st') {req : Whole.SendRequest}
    {hop : List UInt8} {bytes tos : Nat} (asked : .request req ∈ ipNativeRoutedAbove c e)
    (gave : .request hop bytes tos ∈ ipNativeRoutedDown c e) (six : req.ipv6 = true) :
    (hop = req.destination ∧ Station6 hop) ∨ R hop := by
  cases e with
  | evolved e =>
    replace step := step.1
    cases e with
    | normal e =>
      obtain ⟨⟨-, _, ⟨_, step, -⟩, -⟩, -⟩ := step
      have plain : ¬ e.Reconfig := by
        rcases unsent_event asked gave with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact id
      exact unsent_toward (takenStep_self.2 ((Whole.hostStep_iff plain).1 step)) known.gateways known.routes asked gave six
    | routed =>
      obtain ⟨-, -, -, -, chosen, _, ⟨_, step, -⟩, -⟩ := step
      exact unsent_toward (takenStep_self.2 step) (known.withStatic chosen) known.routes asked gave six
    | taken _ _ _ sg4 =>
      obtain ⟨-, -, -, -, -, chosen, _, ⟨_, step, -⟩, -⟩ := step
      exact unsent_toward step (known.withStatic (sg4 := sg4) chosen) known.routes asked gave six
    | routedWrap4 => obtain ⟨_, _, _, _, _, _, _, rfl, -⟩ := step; exact absurd (List.mem_singleton.mp asked) nofun
    | routedWrap6 => obtain ⟨_, _, _, _, rfl, -⟩ := step; exact absurd (List.mem_singleton.mp asked) nofun
    | setting => cases gave
    | _ => cases asked
  | inHost => cases gave
  | _ => cases asked

end IpLayerTop
