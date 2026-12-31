import StackProofs.Top.Glue.PollNetStartInterface
import IpLayer.Top.Given.Lists
import StackProofs.Top.GivenTime.IpClock
import StackProofs.Top.GivenTime.IpSettingsWrong
import StackProofs.Effect.Facade.Clock
import StackProofs.Top.Glue.PollNetTraceOwnedLoopbackExchange
import StackProofs.Top.Glue.PollPublicClockContextObservationsInstalled
import StackProofs.Top.Glue.PollPublicClockContextObservationsTime
import StackProofs.Top.Glue.PollReturnsLoopback

/-! # Five stacks that give IP an earlier time

Three make the native calls of the stack that ships and list a wrong time in one place. Each is
refused on a run of real public calls, from the constructors, over the loopback device. The other two
list the right times, and one of their settings hands IP another. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackAccept

open StackGlue.Poll

/-- The same calls, all given `now`. -/
def allAt {im : IpMemory} (now : U64) (made : List (IpCallAt im)) : List (IpCallAt im) :=
  made.map ({ · with now := now })

/-- Whether the call sets IP. -/
def setsIp {p : PublicProfile} {before after : p.State} : PublicCall p before after → Bool
  | .setIpAddrs .. | .applyRoutes .. | .setAnyIp .. | .setReassemblyTimeout .. | .joinGroup4 .. | .joinGroup6 .. | .leaveGroup4 ..
  | .leaveGroup6 .. => true
  | _ => false

/-- The native reading of a time in milliseconds is the statement's. -/
private theorem millis_given {at_ : time.Instant} {now : U64} (ran : clock.micros_to_ms at_.micros = ok now) :
    now.val = wholeMillis at_ := by
  obtain ⟨_, right, value⟩ := CoreClock.micros_to_ms_spec at_.micros
  obtain rfl := Library.ok_inj (ran.symm.trans right)
  unfold wholeMillis
  omega

/-- A poll passes on the time the program gave it, earlier or not. -/
def pollTimeAsGiven : IpCaller where
  setters := shippedSetters
  calls begun past _ _ call made := ∃ right, shippedCaller.calls begun past call right ∧
    match givenTime call with
    | none => made = right
    | some at_ => ∃ now, clock.micros_to_ms at_.micros = ok now ∧ made = allAt now right

/-- A setting passes on the time the network was built with. -/
def settingTimeOfBuild : IpCaller where
  setters := shippedSetters
  calls begun past _ _ call made := ∃ right, shippedCaller.calls begun past call right ∧
    if setsIp call then ∃ now, clock.micros_to_ms begun.micros = ok now ∧ made = allAt now right else made = right

/-- A `poll_ingress_single` that finds no frame does not keep its time, so a setting right after
it passes on the time before. -/
def emptyIngressForgets : IpCaller where
  setters := shippedSetters
  calls begun past _ _ call made := ∃ right, shippedCaller.calls begun past call right ∧
    match past with
    | ⟨_, _, .pollIngressSingle _ .None _ _⟩ :: earlier =>
      if setsIp call then ∃ now : U64, now.val = clockAfter begun earlier ∧ made = allAt now right else made = right
    | _ => made = right

section Runs

private def zeroKey : Std.Array U8 32#usize := Array.repeat 32#usize 0#u8

/-- The default route, through 10.0.0.1. -/
private def defaultRoute : fictionet_layer_ip.given.GivenRoute :=
  ⟨⟨.V4 (Array.repeat 4#usize 0#u8), 0#u8⟩, .V4 (Array.make 4#usize [10#u8, 0#u8, 0#u8, 1#u8]), none⟩

private def oneRoute : Slice fictionet_layer_ip.given.GivenRoute := Slice.from [defaultRoute] (by scalar_tac)

/-- A network with owned sockets over the empty loopback, built at any time. -/
theorem built_at (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey)
    (now : time.Instant) :
    ∃ (fresh : OwnedLoopbackNet.State) (start : PublicNetStart OwnedLoopbackNet fresh),
      start.now = now ∧ fresh.dev = ⟨[], none⟩ := by
  obtain ⟨iface0, set, start, _, _, at_, _⟩ := owned_loopback_exchange_runs sources ports ipv4Ids now 0#u32 zeroKey zeroKey
    1#u16 2#u16 (by decide) (by decide) (by decide) (Slice.from [0#u8] (by scalar_tac))
    (Slice.from [0#u8] (by scalar_tac))
    (by simp [Slice.length]) (by simp [Slice.length])
  exact ⟨_, start, at_, rfl⟩

/-- A new network given a route owes it to the next poll. -/
private theorem route_owed {p : PublicProfile} {fresh : p.State} (start : PublicNetStart p fresh) {answer : Bool}
    {next : p.Iface} (ran : iface.InterfaceOf.set_routes p.link.mem p.ip.mem fresh.ifaceState oneRoute = ok (answer, next)) :
    next.changed = true := by
  obtain ⟨list, listed, _, holds⟩ := (IpGiven.given_routes_of_spec oneRoute).2
    (by simp [oneRoute, Slice.length]) (by simp [oneRoute, defaultRoute, IpGiven.RefusedGateway]; decide)
  obtain ⟨addressing, addrs, _⟩ := StackEffect.iface_new_addresses start.ifaceNew
  rcases StackEffect.iface_set_routes_made ran with
    ⟨-, refused, -⟩ | ⟨-, _, changed, made, same, rfl⟩
  · cases Library.ok_inj (listed.symm.trans refused)
  · cases Library.ok_inj (listed.symm.trans made)
    refine Bool.eq_true_of_not_eq_false fun kept => ?_
    have routed := (IpGiven.given_routes_routing_spec _ _).symm.trans
      (iface.context.Context.asked_routed { fresh.ifaceState.cx with given_routes := list })
    have unrouted := (congrArg (·.gateway4) (Library.ok_inj routed)).trans (congrArg (·.routing.gateway4) (same.mp kept).2)
    rw [holds, start.iface, addressing, addrs] at unrouted
    simp [oneRoute, defaultRoute, IpGiven.routeStep, fictionet_layer_ip.given.GivenAddrs.list,
      fictionet_layer_ip.given.GivenAddrs.NONE, fictionet_layer_ip.given.Routing.NONE, StackEffect.noAddressing] at unrouted
    exact absurd unrouted (by decide)

/-- Its time leaves what a poll owes. -/
private theorem advance_time_owes {im : IpMemory} {s timed : ifaceOn! lm im} {timestamp eff : time.Instant}
    (ran : iface.InterfaceOf.advance_time lm.mem im.mem s timestamp = ok (eff, timed)) : timed.changed = s.changed := by
  unfold iface.InterfaceOf.advance_time at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  split at ran
  · cases (Library.ok_pair_inj ran).2; rfl
  · obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    cases (Library.ok_pair_inj ran).2; rfl

/-- A poll that owes the routes calls IP. -/
private theorem owed_poll_calls {p : PublicProfile} {s : p.State} {timestamp : time.Instant}
    {steps : List (IpStepMade p.ip p.TransportTurn)} (owed : s.ifaceState.changed = true)
    (made : PollSteps p s timestamp steps) : ∃ one, one ∈ ipCallsOf steps := by
  obtain ⟨_, timed, _, _, _, _, routes, _, _, advance, _, _, _, configured, _, _, rfl⟩ := made
  unfold RoutesSteps at configured
  rw [ite_eq_left ((advance_time_owes advance).trans owed)] at configured
  obtain ⟨_, _, rfl⟩ := configured
  simp only [ipCallsOf, List.cons_append, List.nil_append, List.flatMap_cons]
  exact ⟨_, List.mem_append_left _ (List.mem_singleton_self _)⟩

private theorem poll_returns {fresh s : OwnedLoopbackNet.State} (start : PublicNetStart OwnedLoopbackNet fresh)
    (past : PublicTrace OwnedLoopbackNet fresh s) (at_ : time.Instant) :
    (PublicAsk.poll at_ : PublicAsk OwnedLoopbackNet).Returns s :=
  loopback_poll_returns start past at_

private def noTime : time.Instant := ⟨0#i64⟩
private def three : time.Instant := ⟨3000000#i64⟩
private def five : time.Instant := ⟨5000000#i64⟩

private def someSources : fictionet_layer_link.Sources := ⟨⟨zeroKey⟩, ⟨zeroKey⟩⟩
private def somePorts : entropy.PortSource := ⟨zeroKey⟩

/-- Built at 5 seconds, a new route, then a poll at 3 seconds: IP gets 3 seconds, not 5. -/
theorem pollTimeAsGiven_refused : ¬ MeetsIpClock pollTimeAsGiven := by
  intro meets
  obtain ⟨fresh, start, built, _⟩ := built_at someSources somePorts ⟨zeroKey⟩ five
  obtain ⟨answer, next, routed⟩ := public_net_calls_return start (.nil fresh) (.setRoutes oneRoute) trivial
  obtain ⟨_, last, polled⟩ := poll_returns start (.cons (.setRoutes oneRoute answer next routed) (.nil _)) three
  have at_ := (meets.2 _ _ _ start
    (.cons (.setRoutes oneRoute answer next routed) (.cons (.poll three _ last polled) (.nil _)))).2.1
  obtain ⟨made, listed⟩ := at_.listed
  have timed := at_.timed _ listed
  obtain ⟨_, ⟨steps, native, rfl⟩, now, millis, rfl⟩ := listed
  obtain ⟨one, among⟩ := owed_poll_calls (route_owed start routed) native
  have same := timed _ (List.mem_map_of_mem among)
  change now.val = laterOf (laterOf (wholeMillis start.now) none) (some three) at same
  rw [built, millis_given millis] at same
  exact absurd same (by decide)

/-- Built at 0, a poll at 5 seconds, then a setting: IP gets 0, not 5 seconds. -/
theorem settingTimeOfBuild_refused : ¬ MeetsIpClock settingTimeOfBuild := by
  intro meets
  obtain ⟨fresh, start, built, _⟩ := built_at someSources somePorts ⟨zeroKey⟩ noTime
  obtain ⟨answer, mid, polled⟩ := poll_returns start (.nil fresh) five
  obtain ⟨next, told, set⟩ := public_net_calls_return start (.cons (.poll five answer mid polled) (.nil _))
    (.setAnyIp true) (addressesSet_owned _ _ _)
  have at_ := (meets.2 _ _ _ start (.cons (.poll five answer mid polled) (.cons (.setAnyIp true next told set) (.nil _)))).2.1
  obtain ⟨made, listed⟩ := at_.listed
  have timed := at_.timed _ listed
  obtain ⟨_, ⟨steps, native, rfl⟩, now, millis, rfl⟩ := listed
  obtain rfl := native
  have same := timed _ (List.mem_map_of_mem (List.mem_singleton_self _))
  change now.val = laterOf (laterOf (wholeMillis start.now) (some five)) none at same
  rw [millis_given millis, built] at same
  exact absurd same (by decide)

/-- Built at 0, `poll_ingress_single` at 5 seconds with no frame waiting, then a setting: IP gets 0,
not 5 seconds. -/
theorem emptyIngressForgets_refused : ¬ MeetsIpClock emptyIngressForgets := by
  intro meets
  obtain ⟨fresh, start, built, empty⟩ := built_at someSources somePorts ⟨zeroKey⟩ noTime
  obtain ⟨answer, mid, polled⟩ := public_net_calls_return start (.nil fresh) (.pollIngressSingle five)
    ⟨addressesSet_owned _ _ _, _, _, bareIpLoopback_receives, trivial⟩
  obtain rfl : answer = .None := by
    obtain ⟨_, _, _, _, _, _, _, run⟩ := ingress_single_run_iff.mp polled
    have received := run.receive
    cases received with
    | empty => rfl
    | frame receive =>
      rw [run.device, empty] at receive
      cases congrArg Prod.fst (Library.ok_inj receive)
  obtain ⟨next, told, set⟩ := public_net_calls_return start (.cons (.pollIngressSingle five .None mid polled) (.nil _))
    (.setAnyIp true) (addressesSet_owned _ _ _)
  have at_ := (meets.2 _ _ _ start
    (.cons (.pollIngressSingle five .None mid polled) (.cons (.setAnyIp true next told set) (.nil _)))).2.1
  obtain ⟨made, listed⟩ := at_.listed
  have timed := at_.timed _ listed
  obtain ⟨_, ⟨steps, native, rfl⟩, now, kept, rfl⟩ := listed
  obtain rfl := native
  have same := timed _ (List.mem_map_of_mem (List.mem_singleton_self _))
  change now.val = laterOf (laterOf (wholeMillis start.now) (some five)) none at same
  change now.val = wholeMillis start.now at kept
  rw [kept, built] at same
  exact absurd same (by decide)

/-- The list is right, and `set_any_ip` hands IP zero. -/
def anyIpHandsZero : IpCaller := { shippedCaller with setters := anyIpAtZero }

/-- The list is right, and `configure` hands IP zero. -/
def configureHandsZero : IpCaller := { shippedCaller with setters := configureAtZero }

theorem anyIpHandsZero_refused : ¬ MeetsIpClock anyIpHandsZero := by
  intro meets
  obtain ⟨fresh, _⟩ := built_at someSources somePorts ⟨zeroKey⟩ noTime
  exact anyIpAtZero_refused _ fresh.ifaceState.stack (meets.1 _)

theorem configureHandsZero_refused : ¬ MeetsIpClock configureHandsZero := by
  intro meets
  obtain ⟨fresh, start, _⟩ := built_at someSources somePorts ⟨zeroKey⟩ noTime
  obtain ⟨_, _, reached⟩ := public_net_constructed_reached start
  exact configureAtZero_refused _ fresh.ifaceState.stack reached.ipRead.configReady (meets.1 _)

end Runs

#print axioms pollTimeAsGiven_refused
#print axioms settingTimeOfBuild_refused
#print axioms emptyIngressForgets_refused
#print axioms anyIpHandsZero_refused
#print axioms configureHandsZero_refused

end StackAccept
