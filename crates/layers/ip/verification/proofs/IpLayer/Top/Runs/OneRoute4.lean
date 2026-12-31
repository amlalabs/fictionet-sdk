import IpLayer.Top.Form.InHost
import IpLayer.Top.Form.InsideMove
import IpLayer.Top.Runs.CachedRoutes
import IpLayer.Top.Runs.Places

/-! # Every run of a record has the same next hops

IP keeps one IPv4 Redirect at a time, and no route of a packet it sent. So a record in which no packet sent leaves a
route and the link reports no failed transmission says which route the host keeps (`Keeps4`): two runs of it keep
the same one, and give every path the same first hops (`same_hops`). -/

open Aeneas.Std
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open fictionet_layer_ip IpLayerHost

set_option autoImplicit false

namespace IpLayerTop

/-- `route` is the one route the host keeps, if it keeps one, it is of an IPv4 path, and no router counts as failed. -/
structure Keeps4 (route : Option RouteEntry) (st : HostPaths) : Prop where
  entry : ∀ e, e ∈ st.routes ↔ route = some e
  four : ∀ e, route = some e → e.key.ipv6 = false
  alive : st.failed = []

variable {cfg : HostConfig} {a a' b b' st st' : HostPaths} {route : Option RouteEntry} {k : PathKey} {hop : List UInt8}

theorem Keeps4.find (keeps : Keeps4 route st) :
    st.route k = route.filter (decide <| ·.key = k) := by
  cases found : st.route k with
  | some e =>
    have key : e.key = k := by simpa using List.find?_some found
    simp [(keeps.entry e).mp (List.mem_of_find?_eq_some found), Option.filter, key]
  | none =>
    refine (Option.filter_eq_none_iff.mpr fun e is => ?_).symm
    intro key
    have key : e.key = k := of_decide_eq_true key
    exact List.find?_eq_none.mp found e ((keeps.entry e).mpr is) (decide_eq_true key)

theorem Keeps4.of_same (keeps : Keeps4 route st) (same : SameRouting st st') : Keeps4 route st' :=
  ⟨fun e => by rw [same.routes, keeps.entry e], keeps.four, same.failed.trans keeps.alive⟩

private theorem Keeps4.replaceable (one : Keeps4 route a) (two : Keeps4 route b) (six : Bool) (g : List UInt8) :
    Replaceable cfg a six g ↔ Replaceable cfg b six g := by
  unfold Replaceable; rw [one.alive, two.alive]

/-- Two hosts that keep the same route give a path the same first hops. -/
theorem Keeps4.next_hop (one : Keeps4 route a) (two : Keeps4 route b) {r4 : List routes.Route4}
    {r6 : List routes.Route6} {now : Nat} (first : OrderedFirstHopWithStatic cfg r4 r6 a now k hop) :
    OrderedFirstHopWithStatic cfg r4 r6 b now k hop := by
  have found : a.route k = b.route k := one.find.trans two.find.symm
  have failed := one.replaceable (cfg := cfg) two
  cases first with
  | onLink here => exact .onLink here
  | cached e remote is stands usable legal =>
    exact .cached e remote (found ▸ is) stands (mt (failed _ _).mpr usable) legal
  | static4 nh v4 remote none_ matched legal =>
    exact .static4 nh v4 remote (fun e is stands => (failed _ _).mp (none_ e (found ▸ is) stands)) matched legal
  | static6 gw v6 remote none_ matched legal =>
    exact .static6 gw v6 remote (fun e is stands => (failed _ _).mp (none_ e (found ▸ is) stands)) matched legal
  | byDefault _ remote none_ noStatic listed usable legal =>
    exact .byDefault _ remote (fun e is stands => (failed _ _).mp (none_ e (found ▸ is) stands)) noStatic listed
      (mt (failed _ _).mpr usable) legal

private theorem Keeps4.first (one : Keeps4 route a) (two : Keeps4 route b) (first : FirstHop cfg a k hop) : FirstHop cfg b k hop := by
  have found : a.route k = b.route k := one.find.trans two.find.symm
  have failed := one.replaceable (cfg := cfg) two
  cases first with
  | onLink here => exact .onLink here
  | cached e remote is stands usable legal =>
    exact .cached e remote (found ▸ is) stands (mt (failed _ _).mpr usable) legal
  | byDefault _ remote none_ listed usable legal =>
    exact .byDefault _ remote (fun e is stands => (failed _ _).mp (none_ e (found ▸ is) stands)) listed
      (mt (failed _ _).mpr usable) legal

/-- Both keep one route, and the same. -/
def SameRoute4 (a b : HostPaths) : Prop := ∃ route, Keeps4 route a ∧ Keeps4 route b

theorem SameRoute4.of_same (same : SameRoute4 a b) (one : SameRouting a a') (two : SameRouting b b') :
    SameRoute4 a' b' :=
  same.imp fun _ keeps => ⟨keeps.1.of_same one, keeps.2.of_same two⟩

private theorem redirect_followed4 {sender g : List UInt8} (keeps : Keeps4 route st)
    (good : RedirectAcceptable4 cfg st sender k g) (kept : RedirectKept4 cfg ipChoices st sender k g st') :
    ∃ own, MarkedFor cfg st sender k own ∧ Keeps4 (some ⟨k, g, some own⟩) st' := by
  obtain ⟨⟨own, marked, found, _⟩, failed, _⟩ := kept.1.1 good
  have four (e : RouteEntry) (inside : e ∈ st'.routes) : e.key.ipv6 = false := by
    obtain ⟨_, _, _, others⟩ := (kept.1.1 good).1
    rcases others e inside with old | rfl
    · exact keeps.four e ((keeps.entry e).mp old)
    · exact good.1
  exact ⟨own, marked, {
    entry := fun e => ⟨fun inside => found.symm.trans (kept.2 rfl good e inside (four e inside)),
      fun is => by cases is; exact List.mem_of_find?_eq_some found⟩
    four := fun e is => by cases is; exact good.1
    alive := failed.trans keeps.alive }⟩

/-- Two such hosts treat a Redirect alike. -/
private theorem SameRoute4.redirect (same : SameRoute4 a b) {sender g : List UInt8}
    (one : RedirectKept4 cfg ipChoices a sender k g a') (two : RedirectKept4 cfg ipChoices b sender k g b') :
    SameRoute4 a' b' := by
  obtain ⟨route, keepsA, keepsB⟩ := same
  have moves {x y : HostPaths} (hx : Keeps4 route x) (hy : Keeps4 route y) (good : RedirectAcceptable4 cfg x sender k g) :
      RedirectAcceptable4 cfg y sender k g :=
    ⟨good.1, good.2.1, good.2.2.1, hx.first hy good.2.2.2.1, good.2.2.2.2⟩
  by_cases good : RedirectAcceptable4 cfg a sender k g
  · obtain ⟨own, marked, keepsA'⟩ := redirect_followed4 keepsA good one
    obtain ⟨own', marked', keepsB'⟩ := redirect_followed4 keepsB (moves keepsA keepsB good) two
    unfold MarkedFor at marked'
    rw [← keepsA.find.trans keepsB.find.symm] at marked'
    cases MarkedFor.unique marked marked'
    exact ⟨_, keepsA', keepsB'⟩
  · rw [one.1.2 good, two.1.2 (mt (moves keepsB keepsA) good)]
    exact ⟨route, keepsA, keepsB⟩

private theorem SameRoute4.answer (same : SameRoute4 a b) {now now' : Nat} {p : List UInt8}
    {link : StackBoundary.LinkCast} {act : Icmp4Action} {owe owe' : List StackBoundary.Frame} {cache cache' : Pmtu4Cache} {longest longest' : Nat}
    (one : Answer4 cfg ipChoices now a cache longest p link act owe a')
    (two : Answer4 cfg ipChoices now' b cache' longest' p link act owe' b') : SameRoute4 a' b' := by
  by_cases follows : ∃ dst g n, act = .updateRoute dst g n
  · obtain ⟨_, _, _, rfl⟩ := follows
    obtain ⟨_, _, _, _, datagram, meaning, one⟩ := answer4_redirect one
    obtain ⟨_, _, _, _, datagram', meaning', two⟩ := answer4_redirect two
    cases datagram.symm.trans datagram'
    cases meaning.symm.trans meaning'
    exact same.redirect one two
  · exact same.of_same (answer4_routing one fun dst g n is => follows ⟨dst, g, n, is⟩)
      (answer4_routing two fun dst g n is => follows ⟨dst, g, n, is⟩)

private theorem Keeps4.unreachable (keeps : Keeps4 route st) (g : List UInt8)
    (step : NextHopUnresolved st g st' ∧ (ipChoices.oneRedirect4 = true → st'.failed = st.failed)) :
    Keeps4 (route.filter (decide <| ·.gateway ≠ g)) st' := by
  obtain ⟨rfl | ⟨-, -, -, marked, -⟩, failed⟩ := step
  · refine ⟨fun e => ?_, fun e is => keeps.four e (Option.filter_eq_some_iff.mp is).1, keeps.alive⟩
    simp only [List.mem_filter, keeps.entry e, Option.filter_eq_some_iff]
    exact and_congr_right fun is => by simp [keeps.four e is]
  · exact absurd (marked.symm.trans (failed rfl)) (List.cons_ne_self _ _)

variable {wide : HostConfig} {p q p' q' : Whole.State} {ev : Whole.Ev}

/-- The host event sends a packet, or takes advice of a router from the layer above. -/
def leavesRoute : Whole.Ev → Bool
  | .send4 .. | .send6 .. | .out .. | .advice .. => true
  | _ => false

private theorem SameRoute4.whole (same : SameRoute4 p.paths q.paths) (quiet : leavesRoute ev = false)
    (told : ∀ f, ev ≠ .linkFailure f)
    (one : Whole.Step cfg ipChoices p ev p') (two : Whole.Step cfg ipChoices q ev q') :
    SameRoute4 p'.paths q'.paths := by
  cases ev with
  | icmp4 =>
    obtain ⟨-, -, -, _, _, one, -, rfl⟩ := one
    obtain ⟨-, -, -, _, _, two, -, rfl⟩ := two
    exact same.answer one two
  | completeReasmIcmp4 =>
    obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, _, _, one, -, rfl⟩ := one
    obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, _, _, two, -, rfl⟩ := two
    exact same.answer one two
  | linkUnreachable =>
    obtain ⟨-, _, one, rfl⟩ := one
    obtain ⟨-, _, two, rfl⟩ := two
    exact same.elim fun _ keeps => ⟨_, keeps.1.unreachable _ one, keeps.2.unreachable _ two⟩
  | send4 | send6 | out | advice => cases quiet
  | linkFailure f => exact absurd rfl (told f)
  | _ => exact same.of_same (wholeStep_routing rfl one) (wholeStep_routing rfl two)

private theorem SameRoute4.taken {cfg' : HostConfig} (same : SameRoute4 p.paths q.paths) (quiet : leavesRoute ev = false)
    (told : ∀ f, ev ≠ .linkFailure f) (one : TakenStep wide cfg ipChoices p ev p')
    (two : TakenStep wide cfg' ipChoices q ev q') :
    SameRoute4 p'.paths q'.paths := by
  cases error : sendsError6 ev with
  | false => exact same.whole quiet told (takenStep_plain error one) (takenStep_plain error two)
  | true => exact same.of_same (takenStep_error_routing error one) (takenStep_error_routing error two)

/-- The IPv6 routes go, and no other. -/
private theorem Keeps4.without_six (keeps : Keeps4 route st) :
    Keeps4 route { st with routes := st.routes.filter fun e => !e.key.ipv6 } where
  entry e := by
    simp only [List.mem_filter, keeps.entry e]
    exact ⟨And.left, fun is => ⟨is, by simp [keeps.four e is]⟩⟩
  four := keeps.four
  alive := keeps.alive

/-- A report of the link about IPv6 leaves the IPv4 route. -/
private theorem Keeps4.host {H : Whole.Hosts} (keeps : Keeps4 route q.paths) (settings : ev.Reconfig) (quiet : ¬ ev.SetsHost)
    (step : Whole.HostStep H ipChoices q ev q') : Keeps4 route q'.paths := by
  cases ev with
  | linkMtu | linkAddress =>
    rcases step with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
    · exact keeps
    · exact keeps.without_six
  | setGateway4 => exact absurd trivial quiet
  | _ => exact settings.elim

variable {c₀ : Config} {s t s' t' : IpEvolvedState}

/-- What the choice of an IPv4 route reads of the host is the same in both. -/
structure SameChoice4 (c₀ : Config) (s t : IpEvolvedState) : Prop where
  settings : s.settings c₀ = t.settings c₀
  host : s.hostConfig c₀ = t.hostConfig c₀
  gateway4 : s.gateway4 = t.gateway4
  addrs4 : s.addrs4 = t.addrs4
  tried4 : s.tried4 = t.tried4

/-- The event sends a packet by the rule that leaves a route for it, or takes advice of a router. -/
def IpNativeRoutedEv.leavesRoute : IpNativeRoutedEv → Bool
  | .evolved (.normal ev) | .evolved (.routed ev ..) | .evolved (.taken ev ..) => IpLayerTop.leavesRoute ev
  | _ => false

private theorem routedWrap4_routing {ev : Whole.Ev} {now : Nat} {address : TakenAddress} {sg : Option U32}
    {redir : Option (U32 × U32 × U8 × U32)} (step : IpEvolvedStep c₀ s (.routedWrap4 ev now address sg redir) s') :
    SameRouting s.q.paths s'.q.paths := by
  obtain ⟨_, _, _, _, _, _, _, rfl, -, -, -, -, ⟨_, ⟨_, sent, rfl⟩, rfl⟩, rfl⟩ := step
  obtain ⟨-, _, ⟨_, -, _, ⟨-, -, cached, -⟩, -⟩, -, -, -, rfl⟩ := sent
  exact ⟨rfl, cached.1⟩

private theorem routedWrap6_routing {ev : Whole.Ev} {now : Nat} {address : TakenAddress} {sg : Option U128}
    (step : IpEvolvedStep c₀ s (.routedWrap6 ev now address sg) s') : SameRouting s.q.paths s'.q.paths := by
  obtain ⟨_, _, frame, _, rfl, -, -, -, ⟨_, sent, rfl⟩, rfl⟩ := step
  obtain ⟨-, -, -, -, -, _, _, sent, rfl⟩ := sent
  rcases sent with ⟨none_, -⟩ | ⟨_, -, -, hands, -⟩ | ⟨-, -, _, _, _, _, parts, -, -, -, count, each, -⟩
  · cases none_
  · exact ⟨rfl, hands.2.1.1⟩
  · obtain ⟨part, rfl⟩ := List.length_eq_one_iff.mp count.symm
    exact ⟨rfl, (each (part, frame) (.head _)).2.2.2.1.1⟩

private theorem setting_routing {ev : IpSettingEv} (step : IpEvolvedStep c₀ s (.setting ev) s') :
    SameRouting s.q.paths s'.q.paths := by
  cases ev with
  | anyIp => obtain ⟨_, rfl⟩ := step; exact .refl _
  | group => obtain ⟨_, _, _, rfl⟩ := step; exact .refl _
  | timeout _ ok => obtain ⟨_, rfl⟩ := IpSettingStep.timeout_iff.1 step; cases ok <;> exact .refl _

private theorem Keeps4.of_redirect (router : U32) (redirect : Option (U32 × U32 × U8 × U32)) (alive : st.failed = []) :
    Keeps4 (redirectRoutes router redirect).head? { st with routes := redirectRoutes router redirect } where
  entry e := by cases redirect <;> simp [redirectRoutes, eq_comm]
  four e is := by cases redirect <;> cases is; rfl
  alive := alive

private theorem Keeps4.of_initial (made : st.Initial) : Keeps4 none st := ⟨fun e => by simp [made.1], nofun, made.2.1⟩

private theorem not_failure {e : Whole.Ev → IpEvolvedEv} {ev : Whole.Ev}
    (told : ∀ f, .input (.failure f) ∉ ipNativeRoutedBelow c₀ (.evolved (e ev)))
    (shows : ∀ f, ipEvolvedBelow c₀ (e (.linkFailure f)) = [.input (.failure f)] := by intro _; rfl)
    (f : StackBoundary.LinkFailure) : ev ≠ .linkFailure f := by
  rintro rfl
  exact told f (by
    rw [show ipNativeRoutedBelow c₀ (.evolved (e (.linkFailure f))) = _ from shows f]
    exact List.mem_singleton_self _)

private theorem SameRoute4.evolved {ev : IpEvolvedEv} (same : SameRoute4 s.q.paths t.q.paths) (host : SameChoice4 c₀ s t)
    (quiet : (IpNativeRoutedEv.evolved ev).leavesRoute = false)
    (told : ∀ f, .input (.failure f) ∉ ipNativeRoutedBelow c₀ (.evolved ev))
    (one : IpEvolvedStep c₀ s ev s') (two : IpEvolvedStep c₀ t ev t') : SameRoute4 s'.q.paths t'.q.paths := by
  cases ev with
  | normal ev =>
    obtain ⟨⟨silent, _, ⟨_, one, rfl⟩, rfl⟩, -⟩ := one
    obtain ⟨⟨-, _, ⟨_, two, rfl⟩, rfl⟩, -⟩ := two
    by_cases settings : ev.Reconfig
    · obtain ⟨route, keeps, keeps'⟩ := same
      exact ⟨route, (keeps.host (q := { s.q with sent4 := [] }) settings silent one :),
        (keeps'.host (q := { t.q with sent4 := [] }) settings silent two :)⟩
    · have two : Whole.Step (t.hostConfig c₀) _ { t.q with sent4 := [] } _ _ := (hostStep_iff settings).1 two
      rw [← host.host] at two
      exact (SameRoute4.whole (p := { s.q with sent4 := [] }) (q := { t.q with sent4 := [] }) same quiet
        (not_failure (e := .normal) told) ((hostStep_iff settings).1 one) two :)
  | routed =>
    obtain ⟨_, _, _, _, _, _, ⟨_, one, rfl⟩, rfl⟩ := one
    obtain ⟨_, _, _, _, _, _, ⟨_, two, rfl⟩, rfl⟩ := two
    rw [← host.host] at two
    exact (SameRoute4.whole (p := { s.q with sent4 := [] }) (q := { t.q with sent4 := [] }) same quiet
      (not_failure (e := (.routed · _ _ _)) told) one two :)
  | taken =>
    obtain ⟨_, _, _, _, _, _, _, ⟨_, one, rfl⟩, rfl⟩ := one
    obtain ⟨_, _, _, _, _, _, _, ⟨_, two, rfl⟩, rfl⟩ := two
    rw [← host.host] at two
    exact (SameRoute4.taken (p := { s.q with sent4 := [] }) (q := { t.q with sent4 := [] }) same quiet
      (not_failure (e := (.taken · _ _ _ _)) told) one two :)
  | routedWrap4 => exact same.of_same (routedWrap4_routing one) (routedWrap4_routing two)
  | routedWrap6 => exact same.of_same (routedWrap6_routing one) (routedWrap6_routing two)
  | commit change =>
    obtain ⟨-, rfl⟩ := one
    obtain ⟨-, rfl⟩ := two
    obtain ⟨_, one, two⟩ := same
    simp only [IpCommit.state, host.settings, host.gateway4, host.addrs4, host.tried4]
    exact ⟨_, .of_redirect _ _ one.alive, .of_redirect _ _ two.alive⟩
  | setting ev => exact same.of_same (setting_routing one) (setting_routing two)
  | configuredOut => obtain ⟨_, _, _, _, _, _, rfl⟩ := one; obtain ⟨_, _, _, _, _, _, rfl⟩ := two; exact same
  | configuredOutUnsent => obtain ⟨_, _, _, _, rfl⟩ := one; obtain ⟨_, _, _, _, rfl⟩ := two; exact same
  | groupOut => obtain ⟨_, _, _, rfl⟩ := one; obtain ⟨_, _, _, rfl⟩ := two; exact same
  | groupOutUnsent => obtain ⟨_, _, rfl⟩ := one; obtain ⟨_, _, rfl⟩ := two; exact same
  | configuredExpire4 => obtain ⟨_, _, _, _, _, _, rfl⟩ := one; obtain ⟨_, _, _, _, _, _, rfl⟩ := two; exact same
  | configuredReconfig6 =>
    obtain ⟨_, _, _, _, one⟩ := one
    obtain ⟨_, _, _, _, two⟩ := two
    refine same.imp fun _ keeps => ⟨?_, ?_⟩
    · rcases one with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact keeps.1.without_six
    · rcases two with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact keeps.2.without_six

private theorem SameRoute4.step {ev : IpNativeRoutedEv} (same : SameRoute4 s.q.paths t.q.paths) (host : SameChoice4 c₀ s t)
    (quiet : ev.leavesRoute = false) (told : ∀ f, .input (.failure f) ∉ ipNativeRoutedBelow c₀ ev)
    (one : IpNativeRoutedStep c₀ s ev s') (two : IpNativeRoutedStep c₀ t ev t') :
    SameRoute4 s'.q.paths t'.q.paths := by
  cases ev with
  | evolved => exact same.evolved host quiet told one.1 two.1
  | inHost _ ev =>
    obtain ⟨_, _, first, rfl⟩ := one.inside
    obtain ⟨_, _, second, rfl⟩ := two.inside
    by_cases sends : sentTo ev = none
    · have came := first.about.resolve_left (absurd sends)
      have one := first.step
      have two := second.step
      rw [sizesInside_came sends, sizesInside_came sends] at one two
      rw [(first.arrives sends).1] at one
      rw [(second.arrives sends).1, ← host.host] at two
      exact (same.taken (p := { s.q with sent4 := [] }) (q := { t.q with sent4 := [] })
        (by cases ev <;> first | rfl | exact absurd rfl came)
        (by rintro _ rfl; exact came rfl) one two).of_same ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    · exact same.of_same ⟨congrArg (·.routes) (first.paths sends), congrArg (·.failed) (first.paths sends)⟩
        ⟨congrArg (·.routes) (second.paths sends), congrArg (·.failed) (second.paths sends)⟩
  | orderedExpire4 => obtain ⟨_, _, _, _, _, _, rfl⟩ := one; obtain ⟨_, _, _, _, _, _, rfl⟩ := two; exact same
  | routedRedirect4 _ k =>
    cases k with
    | none =>
      obtain ⟨-, -, -, -, -, _, _, one, -, -, rfl⟩ := one
      obtain ⟨-, -, -, -, -, _, _, two, -, -, rfl⟩ := two
      exact same.answer one.2 (host.host ▸ two.2)
    | some =>
      obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, one, -, -, rfl⟩ := one
      obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, two, -, -, rfl⟩ := two
      exact same.answer one.2 (host.host ▸ two.2)

variable {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {log : List IpNativeRoutedEv}

private theorem sameHost4_of_runs (one : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log s)
    (two : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log t) : SameChoice4 c₀ s t := by
  obtain ⟨gateway4, addrs4, -, -, -, -, six, loopback, timeout4, qGateway4⟩ := ipNativeRoutedRuns_det_all one two
  obtain ⟨anyIp, groups4, groups6, timeout⟩ := ipNativeRoutedRuns_settings one
  obtain ⟨anyIp', groups4', groups6', timeout'⟩ := ipNativeRoutedRuns_settings two
  have slots := (ipNativeRoutedRuns_slots one).trans (ipNativeRoutedRuns_slots two).symm
  have settings : s.settings c₀ = t.settings c₀ := by
    simp only [IpEvolvedState.settings, anyIp, anyIp', timeout, timeout']
  exact ⟨settings, by
    simp only [IpEvolvedState.hostConfig, IpEvolvedState.hosts, hostsOfConfig, Whole.Hosts.now, gateway4, addrs4,
      groups4, groups4', groups6, groups6', six, loopback, timeout4, qGateway4, slots], gateway4, addrs4,
    (ipNativeRoutedRuns_tried_det one two).1⟩

/-- Two runs of a record have the same addresses for the host's own, and the same loopback setting. -/
theorem same_inside (one : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log s) (two : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log t) :
    s.q.loopback = t.q.loopback ∧ ∀ now address, s.ToSelf c₀ now address ↔ t.ToSelf c₀ now address := by
  obtain ⟨-, addrs4, -, -, -, -, six, loopback, -⟩ := ipNativeRoutedRuns_det_all one two
  have anyIp := (ipNativeRoutedRuns_settings one).1.trans (ipNativeRoutedRuns_settings two).1.symm
  obtain ⟨tried4, tried6⟩ := ipNativeRoutedRuns_tried_det one two
  refine ⟨loopback, fun now address => ?_⟩
  unfold IpEvolvedState.ToSelf IpEvolvedState.takes4 IpEvolvedState.takes6
  rw [(sameHost4_of_runs one two).host, addrs4, six, anyIp, tried4, tried6]

/-- Two runs of a record in which no packet sent leaves a route keep the same route. -/
theorem ipNativeRoutedRuns_route4_det (one : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log s)
    (two : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log t) (quiet : ∀ e ∈ log, e.leavesRoute = false)
    (told : ∀ e ∈ log, ∀ f, .input (.failure f) ∉ ipNativeRoutedBelow c₀ e) :
    SameRoute4 s.q.paths t.q.paths := by
  induction one generalizing t with
  | nil made =>
    have made' := ipNativeRoutedRuns_nil_inv two
    exact ⟨none, .of_initial made.2.2.2.2.2.2.1.1, .of_initial made'.2.2.2.2.2.2.1.1⟩
  | snoc one last ih =>
    obtain ⟨_, two, last'⟩ := ipNativeRoutedRuns_snoc_inv two
    have here {xs : List IpNativeRoutedEv} {x} : x ∈ xs ++ [x] := List.mem_append_right _ (List.mem_singleton_self _)
    exact (ih two (fun e inside => quiet e (List.mem_append_left _ inside))
      fun e inside => told e (List.mem_append_left _ inside)).step (sameHost4_of_runs one two)
      (quiet _ here) (told _ here) last last'

/-- **Every run of such a record gives a path the same first hops**, also when the host counts `address` as its own. -/
theorem same_hops (one : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log s) (two : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log t)
    (quiet : ∀ e ∈ log, e.leavesRoute = false)
    (told : ∀ e ∈ log, ∀ f, .input (.failure f) ∉ ipNativeRoutedBelow c₀ e) {now : Nat} {address : TakenAddress}
    (first : OrderedFirstHopWithStatic (hostConfigTaking (s.hostConfig c₀) address) s.tried4 s.tried6 s.q.paths now k hop) :
    OrderedFirstHopWithStatic (hostConfigTaking (t.hostConfig c₀) address) t.tried4 t.tried6 t.q.paths now k hop := by
  obtain ⟨_, keeps, keeps'⟩ := ipNativeRoutedRuns_route4_det one two quiet told
  have host := sameHost4_of_runs one two
  rw [← host.host, ← host.tried4, ← (ipNativeRoutedRuns_tried_det one two).2]
  exact keeps.next_hop keeps' first

end IpLayerTop
