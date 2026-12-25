import StackProofs.Acceptance.Sent
import IpLayer.Top.HostSettings
import Ip.Facts.Machines

/-! # The first hop of an IPv4 path has four octets

IP's rules let a packet for an IPv4 address go to the address itself, to a router of a route or to the default one, or
to the one its route cache names. The cache is filled by those rules and by Redirects alone, so whatever IP's record is,
each of them is an IPv4 address (`goes_to_four`). -/

open Aeneas Aeneas.Std Result fictionet_core IpLayerWire
open fictionet_layer_ip IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackAccept

/-- Each entry of the route cache for an IPv4 destination names an IPv4 address. -/
def Names4 (routes : List RouteEntry) : Prop :=
  ∀ e ∈ routes, e.key.ipv6 = false → e.key.destination.length = 4 → e.gateway.length = 4

/-- So does the list of default routers. -/
def Routers4 (cfg : HostConfig) : Prop := ∀ g ∈ cfg.gateways4, g.length = 4

theorem Names4.route {st : HostPaths} (named : Names4 st.routes) {k : PathKey} {e : RouteEntry} (found : st.route k = some e)
    (v4 : k.ipv6 = false) (four : k.destination.length = 4) : e.gateway.length = 4 := by
  have key : e.key = k := of_decide_eq_true (List.find?_some (p := fun e : RouteEntry => decide (e.key = k)) found)
  exact named e (List.mem_of_find?_eq_some found) (key ▸ v4) (key ▸ four)

theorem Names4.filter {routes : List RouteEntry} (named : Names4 routes) (keep : RouteEntry → Bool) :
    Names4 (routes.filter keep) := fun e mem => named e (List.mem_of_mem_filter mem)

theorem Names4.add {old new : List RouteEntry} (named : Names4 old) {k : PathKey} {hop : List UInt8}
    (from_ : ∀ e ∈ new, e ∈ old ∨ e = ⟨k, hop⟩) (four : k.ipv6 = false → k.destination.length = 4 → hop.length = 4) :
    Names4 new := by
  intro e mem v6 dst
  rcases from_ e mem with mem | rfl
  · exact named e mem v6 dst
  · exact four v6 dst

theorem firstHop_four {cfg : HostConfig} {st : HostPaths} {k : PathKey} {hop : List UInt8} (routers : Routers4 cfg)
    (named : Names4 st.routes) (goes : FirstHop cfg st k hop) (v4 : k.ipv6 = false) (four : k.destination.length = 4) :
    hop.length = 4 := by
  cases goes with
  | onLink => exact four
  | cached e _ found => exact named.route found v4 four
  | byDefault g _ _ listed => exact routers _ (by simpa [defaultGateways, v4] using listed)

theorem Names4.sent {cfg : HostConfig} {st st' : HostPaths} {k : PathKey} {hop : List UInt8} (routers : Routers4 cfg)
    (named : Names4 st.routes) (goes : FirstHop cfg st k hop) (cached : CacheAfterSend cfg st k hop st') : Names4 st'.routes :=
  named.add cached.2.2.2.1 (firstHop_four routers named goes)

/-! ## The events that touch the cache -/

theorem tooBig6_routes {slots : Nat} {cfg : HostConfig} {st st' : HostPaths} {now : Nat} {k : PathKey} {reported : Nat}
    {sent : Bool} (is : Whole.cachedTooBig6 slots cfg st now k reported sent st') : st'.routes = st.routes := by
  unfold Whole.cachedTooBig6 TooBigReceived6 at is
  split at is
  · rw [is]
  · split at is
    · rcases is with ⟨-, is⟩ | ⟨_, -, is⟩
      · rw [is]
      · exact is.2.2.1
    · rw [is]

theorem answer6_routes {cfg : HostConfig} {ch : Whole.Choices} {now : Nat} {st st' : HostPaths}
    {sent6 : List (List UInt8 × List UInt8)} {frag frag' : List (Nat × BitVec 128 × BitVec 128 × BitVec 32 × FictionetSpec.Ip.Bytes)}
    {p : List UInt8} {position : Nat} {act : Icmp6Action} {owe : List StackBoundary.Frame} {had : Bool} {slots : Nat}
    (is : Whole.Answer6 cfg ch now st sent6 frag p position act owe frag' st' had slots) : st'.routes = st.routes := by
  by_cases wrong : ∃ e, FictionetSpec.Ip.Icmp6HasError (addr6 (source6 p)) (addr6 (destination6 p))
      (slice p position (limit6 p - position)) e
  · rw [(is.2 wrong).2.2.2]
  · obtain ⟨x, _, -, -, -, is⟩ := is.1 (not_exists.mp wrong)
    split at is
    · rw [is.2]
    · obtain ⟨-, -, is⟩ := is
      split at is
      · rw [is]
      · exact tooBig6_routes is
    · obtain ⟨-, -, is⟩ := is
      split at is
      · rw [is]
      · unfold Whole.discardPaths6 at is
        split at is
        · split at is
          · exact tooBig6_routes is
          · rw [is]
        · rw [is]
    · rw [is.2.2]

theorem answer4_names {cfg : HostConfig} {ch : Whole.Choices} {now : Nat} {st st' : HostPaths} {p : List UInt8}
    {link : StackBoundary.LinkCast} {act : Icmp4Action} {owe : List StackBoundary.Frame} (named : Names4 st.routes)
    (is : Whole.Answer4 cfg ch now st p link act owe st') : Names4 st'.routes := by
  by_cases takes : IcmpAccepted4 cfg p link ch.timestampOption
  · obtain ⟨d, -, right, wrong⟩ := is.1 takes
    by_cases error : ∃ e, FictionetSpec.Ip.Icmp4HasError d.payload e
    · rw [(wrong error).2.2]; exact named
    · obtain ⟨x, spec, -, -, _, _, _, _, _, -, is⟩ := right (not_exists.mp error)
      split at is
      · rw [is.2]; exact named
      · obtain ⟨-, right, wrong⟩ := is
        rcases Classical.em _ with good | good
        · exact named.add (right good).2.1 fun _ _ => FictionetSpec.Ip.Host.Witness.natBytes_length ..
        · rw [wrong good]; exact named
      · obtain ⟨-, is⟩ := is
        split at is
        · unfold TooBigReceived4 at is
          split at is
          · obtain ⟨_, _, -, -, is⟩ := is
            rw [is.2.2.1]; exact named
          · rw [is]; exact named
        · rw [is]; exact named
      · rw [is.2]; exact named
  · rw [(is.2 takes).2.2]; exact named

theorem step_names {cfg : HostConfig} {ch : Whole.Choices} {q q' : Whole.State} {e : Whole.Ev} (routers : Routers4 cfg)
    (named : Names4 q.paths.routes) (step : Whole.Step cfg ch q e q') : Names4 q'.paths.routes := by
  cases e
  case icmp4 =>
    simp only [Whole.Step] at step
    obtain ⟨-, -, -, _, _, answer, -, rfl⟩ := step
    exact answer4_names named answer
  case completeReasmIcmp4 =>
    simp only [Whole.Step] at step
    obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, _, _, answer, -, rfl⟩ := step
    exact answer4_names named answer
  case icmp6 =>
    simp only [Whole.Step] at step
    obtain ⟨-, _, _, _, -, answer, rfl⟩ := step
    exact (answer6_routes answer).symm ▸ named
  case completeReasmIcmp6 =>
    simp only [Whole.Step] at step
    obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, -, _, _, _, -, answer, rfl⟩ := step
    exact (answer6_routes answer).symm ▸ named
  case send4 now clockMs req r frames u =>
    simp only [Whole.Step] at step
    obtain ⟨-, _, sent, -, -, -, rfl⟩ := step
    cases r with
    | sent hop wire =>
      obtain ⟨_, -, _, ⟨-, goes, cached, -⟩, -⟩ := sent
      exact named.sent routers goes cached
    | refused => obtain ⟨rfl, -⟩ := sent; exact named
    | localError => obtain rfl := sent; exact named
  case send6 now req frames u =>
    simp only [Whole.Step] at step
    obtain ⟨-, -, -, -, -, _, _, is, rfl⟩ := step
    have six {f : StackBoundary.Frame} {paths : HostPaths} (hands : HandsLink6 (q.cfg6 cfg) q.paths now f paths) :
        Names4 paths.routes := named.add hands.2.1.2.2.2.1 fun no => by cases no
    rcases is with ⟨-, rfl, -⟩ | ⟨f, -, -, hands, -⟩ | ⟨-, -, _, _, _, _, pkts, -, -, many, same, each, -⟩
    · exact named
    · exact six hands
    · cases frames with
      | nil =>
        have none_ : pkts = [] := List.length_eq_zero_iff.mp same.symm
        subst none_
        obtain ⟨pieces, two, count, -⟩ := many
        rw [count] at two; exact absurd two (by decide)
      | cons f rest =>
        cases pkts with
        | nil => cases same
        | cons p more => exact six (each (p, f) (by simp)).2.2
  case out now f =>
    simp only [Whole.Step] at step
    obtain ⟨_, _, -, -, -, goes, cached, is⟩ := step
    have named := named.sent routers goes cached
    split at is
    · rw [is]; exact named
    · obtain ⟨_, -, -, rfl⟩ := is; exact named
  case releaseHeld now k packet4 =>
    simp only [Whole.Step] at step
    obtain ⟨-, _, _, _, _, _, -, -, is, -, rfl⟩ := step
    split at is
    · rw [is]; exact named
    · unfold Whole.HeldReleased at is
      split at is
      · obtain ⟨_, _, -, -, ⟨_, _, -, is⟩ | ⟨-, is⟩⟩ := is
        · exact (tooBig6_routes is).symm ▸ named
        · rw [is]; exact named
      · rw [is]; exact named
  case advice sense k =>
    simp only [Whole.Step] at step
    obtain ⟨_, is, rfl⟩ := step
    unfold AdviceReceived at is
    split at is
    · exact is.1.symm ▸ named
    · rw [is]; exact named
  case linkFailure f =>
    simp only [Whole.Step] at step
    obtain ⟨_, rfl | ⟨-, -, is⟩, rfl⟩ := step
    · exact named
    · exact is.1.symm ▸ named
  case linkUnreachable =>
    simp only [Whole.Step] at step
    obtain ⟨_, rfl | ⟨-, is⟩, rfl⟩ := step
    · exact named.filter _
    · exact is.1.symm ▸ named
  case raise =>
    simp only [Whole.Step] at step
    obtain ⟨_, ⟨-, -, -, -, -, -, is, -⟩, rfl⟩ := step
    exact is.symm ▸ named
  case forget =>
    simp only [Whole.Step] at step
    obtain ⟨_, ⟨-, -, -, is, -⟩, rfl⟩ := step
    exact is.symm ▸ named
  case pathTooBig =>
    simp only [Whole.Step] at step
    obtain ⟨_, _, is, rfl⟩ := step
    unfold Whole.PathReported at is
    split at is
    · obtain ⟨-, is⟩ := is
      split at is
      · rw [is]; exact named
      · exact (tooBig6_routes is).symm ▸ named
    · rw [is.1]; exact named
  all_goals
    have same : q'.paths.routes = q.paths.routes := by
      simp only [Whole.Step, Whole.State.owe, Whole.Aged, Whole.Queued6] at step
      repeat' (first | subst q' | (obtain ⟨_, step⟩ := step) | (rcases step with step | step))
      all_goals first | rfl | (rename_i branch; rw [branch.2])
    exact same.symm ▸ named

/-! ## The record -/

theorem static_four {cfg : HostConfig} (routers : Routers4 cfg) (sg4 : Option U32) (sg6 : Option U128) :
    Routers4 (hostConfigWithStatic cfg sg4 sg6) := by
  cases sg4 with
  | none => exact routers
  | some gw => intro g mem; rw [List.mem_singleton.mp mem]; exact FictionetSpec.Ip.Host.Witness.natBytes_length ..

theorem redirect_four (redirect : Option (U32 × U32 × U8 × U32)) : Names4 (redirectRoutes redirect) := by
  intro e mem _ _
  cases redirect with
  | none => cases mem
  | some r => rw [List.mem_singleton.mp mem]; exact FictionetSpec.Ip.Host.Witness.natBytes_length ..

/-- The route cache and the default router of IP's record, for IPv4. -/
structure Four (st : IpEvolvedState) : Prop where
  named : Names4 st.q.paths.routes
  router : ∀ g ∈ st.q.gateway4.toList, g.length = 4

theorem Four.routers {st : IpEvolvedState} (four : Four st) (c₀ : fictionet_layer_ip.Config) : Routers4 (st.hostConfig c₀) :=
  four.router

theorem taken_step {wide cfg : HostConfig} {ch : Whole.Choices} {q q' : Whole.State} {e : Whole.Ev} (routers : Routers4 wide)
    (named : Names4 q.paths.routes) (step : TakenStep wide cfg ch q e q') :
    Names4 q'.paths.routes ∧ q'.gateway4 = q.gateway4 := by
  cases e with
  | reject6 => obtain ⟨-, rfl⟩ := step; exact ⟨named, rfl⟩
  | handBack6 => obtain ⟨-, rfl⟩ := step; exact ⟨named, rfl⟩
  | completeReasmReject6 =>
    obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, -, rfl⟩ := step; exact ⟨named, rfl⟩
  | _ => simp only [TakenStep] at step; exact ⟨step_names routers named step, Whole.step_gateway4 step⟩

theorem host_step {H : Whole.Hosts} {ch : Whole.Choices} {q q' : Whole.State} {e : Whole.Ev} (quiet : ¬ e.SetsHost)
    (routers : Routers4 (H.now q)) (named : Names4 q.paths.routes) (step : Whole.HostStep H ch q e q') :
    Names4 q'.paths.routes ∧ q'.gateway4 = q.gateway4 := by
  by_cases settles : e.Reconfig
  · cases e with
    | linkMtu =>
      rcases step with ⟨-, rfl⟩ | ⟨-, _, -, rfl⟩
      · exact ⟨named, rfl⟩
      · exact ⟨named.filter _, rfl⟩
    | linkAddress =>
      rcases step with ⟨-, rfl⟩ | ⟨-, _, -, rfl⟩
      · exact ⟨named, rfl⟩
      · exact ⟨named.filter _, rfl⟩
    | setGateway4 => exact (quiet trivial).elim
    | _ => exact settles.elim
  · have step := (Whole.hostStep_iff settles).mp step
    exact ⟨step_names routers named step, Whole.step_gateway4 step⟩

theorem Four.next {st st' : IpEvolvedState} (four : Four st) (is : Names4 st'.q.paths.routes ∧ st'.q.gateway4 = st.q.gateway4) :
    Four st' := ⟨is.1, is.2 ▸ four.router⟩

theorem Four.move {c₀ : fictionet_layer_ip.Config} {st st' : IpEvolvedState} {e : IpEvolvedEv} (four : Four st)
    (step : IpEvolvedMove c₀ st e st') : Four st' := by
  have routers := four.routers c₀
  cases e with
  | normal ev => obtain ⟨quiet, q', step, rfl⟩ := step; exact four.next (host_step quiet routers four.named step)
  | routed ev now sg4 sg6 =>
    obtain ⟨-, -, -, -, -, q', step, rfl⟩ := step
    exact four.next ⟨step_names (static_four routers sg4 sg6) four.named step, Whole.step_gateway4 step⟩
  | taken ev lookup address sg4 sg6 =>
    obtain ⟨-, -, -, -, -, -, q', step, rfl⟩ := step
    exact four.next (taken_step (wide := hostConfigTaking (hostConfigWithStatic (st.hostConfig c₀) sg4 sg6) address) (static_four routers sg4 sg6) four.named step)
  | routedWrap4 =>
    obtain ⟨_, _, _, _, _, _, q', -, -, -, -, -, ⟨_, step, rfl⟩, rfl⟩ := step
    exact four.next ⟨four.named, (Whole.step_gateway4 step :)⟩
  | routedWrap6 =>
    obtain ⟨_, _, _, q', -, -, -, -, ⟨_, step, rfl⟩, rfl⟩ := step
    exact four.next ⟨four.named, (Whole.step_gateway4 step :)⟩
  | commit change =>
    obtain ⟨-, rfl⟩ := step
    refine ⟨redirect_four _, fun g mem => ?_⟩
    replace mem : g ∈ (RfcFormIpReading.ipGateway4 change.gateway4).toList := mem
    unfold RfcFormIpReading.ipGateway4 at mem
    split at mem
    · cases mem
    · rw [List.mem_singleton.mp mem]; exact FictionetSpec.Ip.Host.Witness.natBytes_length ..
  | setting ev =>
    cases ev with
    | anyIp => obtain ⟨-, rfl⟩ := step; exact ⟨four.named, four.router⟩
    | group => obtain ⟨-, -, -, rfl⟩ := step; exact ⟨four.named, four.router⟩
    | timeout =>
      obtain ⟨q', step, rfl⟩ := step
      have step := (Whole.hostStep_iff (e := .setReassemblyTimeout _ _) (fun no => no)).mp step
      exact four.next ⟨step_names routers four.named step, Whole.step_gateway4 step⟩
  | configuredOut => obtain ⟨_, -, -, -, -, rfl⟩ := step; exact ⟨four.named, four.router⟩
  | configuredOutUnsent => obtain ⟨_, -, -, -, rfl⟩ := step; exact ⟨four.named, four.router⟩
  | configuredExpire4 => obtain ⟨_, -, -, -, -, -, rfl⟩ := step; exact ⟨four.named, four.router⟩
  | configuredReconfig6 =>
    obtain ⟨-, -, ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩⟩ := step <;> exact ⟨four.named.filter _, four.router⟩

theorem Four.step {c₀ : fictionet_layer_ip.Config} {st st' : IpEvolvedState} {e : IpNativeRoutedEv} (four : Four st)
    (step : IpNativeRoutedStep c₀ st e st') : Four st' := by
  cases e with
  | evolved ev =>
    have moved : IpEvolvedMove c₀ st ev st' := by
      have step := step.1
      cases ev <;> first | exact step.1 | exact step.2 | exact step
    exact four.move moved
  | orderedExpire4 => obtain ⟨_, -, -, -, -, -, rfl⟩ := step; exact ⟨four.named, four.router⟩
  | routedRedirect4 now k =>
    cases k with
    | none =>
      obtain ⟨-, -, -, -, -, _, _, ⟨-, answer⟩, -, -, rfl⟩ := step
      exact ⟨answer4_names four.named answer, four.router⟩
    | some k =>
      obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, ⟨-, answer⟩, -, -, rfl⟩ := step
      exact ⟨answer4_names four.named answer, four.router⟩

theorem ran_four {s : Settings} {log : List IpNativeRoutedEv} {st : IpEvolvedState}
    (run : ControlRun s.ip (ipStart s) log st) : Four st := by
  induction run with
  | nil made =>
    obtain ⟨-, -, -, -, initial, ⟨-, gateway, -⟩, -⟩ := made
    refine ⟨initial.1.1 ▸ (fun _ no => nomatch no), fun g mem => ?_⟩
    rw [gateway] at mem
    replace mem : g ∈ (RfcFormIpReading.ipGateway4 s.ip.gateway4).toList := mem
    unfold RfcFormIpReading.ipGateway4 at mem
    split at mem
    · cases mem
    · rw [List.mem_singleton.mp mem]; exact FictionetSpec.Ip.Host.Witness.natBytes_length ..
  | next _ step _ _ _ ih => exact ih.step step

/-- The first hop of a path to an IPv4 address has four octets. -/
theorem goes_to_four {s : Settings} {r : Records} {now : Nat} {path : PathKey} {hop : List UInt8}
    (goes : GoesTo s r now path hop) (v4 : path.ipv6 = false) (dst : path.destination.length = 4) : hop.length = 4 := by
  obtain ⟨st, run, goes⟩ := goes
  have four := ran_four run
  cases goes with
  | onLink => exact dst
  | cached e _ found => exact four.named.route found v4 dst
  | static4 => exact FictionetSpec.Ip.Host.Witness.natBytes_length ..
  | static6 _ v6 => rw [v4] at v6; cases v6
  | byDefault _ _ _ _ listed => exact four.routers s.ip _ (by simpa [defaultGateways, v4] using listed)

end StackAccept
