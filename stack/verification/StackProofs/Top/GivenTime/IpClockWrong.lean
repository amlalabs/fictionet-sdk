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

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- The same calls, all given `now`. -/
def allAt {R MB : Usize} (now : U64) (made : List (IpCallAt R MB)) : List (IpCallAt R MB) :=
  made.map ({ · with now := now })

/-- Whether the call sets IP. -/
def setsIp {p : PublicProfile} {before after : p.State} : PublicCall p before after → Bool
  | .setIpAddrs .. | .setAnyIp .. | .setReassemblyTimeout .. | .joinGroup4 .. | .joinGroup6 .. | .leaveGroup4 ..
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
  toSetters := shippedSetters
  calls begun past _ _ call made := ∃ right, shippedCaller.calls begun past call right ∧
    match givenTime call with
    | none => made = right
    | some at_ => ∃ now, clock.micros_to_ms at_.micros = ok now ∧ made = allAt now right

/-- A setting passes on the time the network was built with. -/
def settingTimeOfBuild : IpCaller where
  toSetters := shippedSetters
  calls begun past _ _ call made := ∃ right, shippedCaller.calls begun past call right ∧
    if setsIp call then ∃ now, clock.micros_to_ms begun.micros = ok now ∧ made = allAt now right else made = right

/-- A `poll_ingress_single` that finds no frame does not keep its time, so a setting right after
it passes on the time before. -/
def emptyIngressForgets : IpCaller where
  toSetters := shippedSetters
  calls begun past _ _ call made := ∃ right, shippedCaller.calls begun past call right ∧
    match past with
    | ⟨_, _, .pollIngressSingle _ .None _ _⟩ :: earlier =>
      if setsIp call then ∃ now : U64, now.val = clockAfter begun earlier ∧ made = allAt now right else made = right
    | _ => made = right

section Runs

private def zeroKey : Std.Array U8 32#usize := Array.repeat 32#usize 0#u8

private def noRoutes : Slice fictionet_layer_ip.given.GivenRoute := Slice.from [] (by scalar_tac)

/-- A network with owned sockets over the empty loopback, built at any time. -/
theorem built_at (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey)
    (now : time.Instant) :
    ∃ (fresh : OwnedLoopbackNet.State) (start : PublicNetStart OwnedLoopbackNet fresh),
      start.now = now ∧ fresh.dev = ⟨[], none⟩ := by
  obtain ⟨iface0, set, start, _, _, at_, _⟩ := owned_loopback_exchange_runs sources ports ipv4Ids now 0#u32 zeroKey zeroKey
    1#u16 2#u16 (by decide) (by decide) (by decide) (Slice.from [0#u8] (by scalar_tac))
    (Slice.from [0#u8] (by scalar_tac))
    (by simp [Slice.length]) (by simp [Slice.length]) (by simp [Slice.length])
  exact ⟨_, start, at_, rfl⟩

/-- After `set_routes` with no route, which is accepted, the routes are owed to the next poll. -/
private theorem no_routes_owed {p : PublicProfile} {s : p.State} {answer : Bool} {next : p.Iface}
    (ran : iface.InterfaceOf.set_routes s.ifaceState noRoutes = ok (answer, next)) : next.changed = true := by
  obtain ⟨list, listed, _⟩ := (IpGiven.given_routes_of_spec noRoutes).2
    (by simp [noRoutes, Slice.length]) (by simp [noRoutes])
  unfold iface.InterfaceOf.set_routes at ran
  rw [listed, bind_ok] at ran
  obtain ⟨⟨_, _, _, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, marked, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj ran
  exact (public_set_addressing_reads marked).2.2.2.2

/-- Its time leaves what a poll owes. -/
private theorem advance_time_owes {R MB : Usize} {s timed : iface.InterfaceOf R MB} {timestamp eff : time.Instant}
    (ran : iface.InterfaceOf.advance_time s timestamp = ok (eff, timed)) : timed.changed = s.changed := by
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
    {steps : List (IpStepMade p.R p.MB p.TransportTurn)} (owed : s.ifaceState.changed = true)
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

/-- Built at 5 seconds, new routes, then a poll at 3 seconds: IP gets 3 seconds, not 5. -/
theorem pollTimeAsGiven_refused : ¬ MeetsIpClock pollTimeAsGiven := by
  intro meets
  obtain ⟨fresh, start, built, _⟩ := built_at someSources somePorts ⟨zeroKey⟩ five
  obtain ⟨answer, next, routed⟩ := public_net_calls_return start (.nil fresh) (.setRoutes noRoutes) trivial
  obtain ⟨_, last, polled⟩ := poll_returns start (.cons (.setRoutes noRoutes answer next routed) (.nil _)) three
  have at_ := (meets.2 _ _ _ start
    (.cons (.setRoutes noRoutes answer next routed) (.cons (.poll three _ last polled) (.nil _)))).2.1
  obtain ⟨made, listed⟩ := at_.listed
  have timed := at_.timed _ listed
  obtain ⟨_, ⟨steps, native, rfl⟩, now, millis, rfl⟩ := listed
  obtain ⟨one, among⟩ := owed_poll_calls (no_routes_owed routed) native
  have same := timed _ (List.mem_map_of_mem among)
  change now.val = laterOf (laterOf (wholeMillis start.now) none) (some three) at same
  rw [built, millis_given millis] at same
  exact absurd same (by decide)

/-- Built at 0, a poll at 5 seconds, then a setting: IP gets 0, not 5 seconds. -/
theorem settingTimeOfBuild_refused : ¬ MeetsIpClock settingTimeOfBuild := by
  intro meets
  obtain ⟨fresh, start, built, _⟩ := built_at someSources somePorts ⟨zeroKey⟩ noTime
  obtain ⟨answer, mid, polled⟩ := poll_returns start (.nil fresh) five
  obtain ⟨next, set⟩ := public_net_calls_return start (.cons (.poll five answer mid polled) (.nil _))
    (.setAnyIp true) trivial
  have at_ := (meets.2 _ _ _ start (.cons (.poll five answer mid polled) (.cons (.setAnyIp true next set) (.nil _)))).2.1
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
    ⟨addressesSet_owned _ _ _ _, _, _, bareIpLoopback_receives, trivial⟩
  obtain rfl : answer = .None := by
    obtain ⟨_, _, _, _, _, _, _, run⟩ := ingress_single_run_iff.mp polled
    have received := run.receive
    cases received with
    | empty => rfl
    | frame receive =>
      rw [run.device, empty] at receive
      cases congrArg Prod.fst (Library.ok_inj receive)
  obtain ⟨next, set⟩ := public_net_calls_return start (.cons (.pollIngressSingle five .None mid polled) (.nil _))
    (.setAnyIp true) trivial
  have at_ := (meets.2 _ _ _ start
    (.cons (.pollIngressSingle five .None mid polled) (.cons (.setAnyIp true next set) (.nil _)))).2.1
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
def anyIpHandsZero : IpCaller := { shippedCaller with toSetters := anyIpAtZero }

/-- The list is right, and `configure` hands IP zero. -/
def configureHandsZero : IpCaller := { shippedCaller with toSetters := configureAtZero }

theorem anyIpHandsZero_refused : ¬ MeetsIpClock anyIpHandsZero := by
  intro meets
  obtain ⟨fresh, _⟩ := built_at someSources somePorts ⟨zeroKey⟩ noTime
  exact anyIpAtZero_refused fresh.ifaceState.stack (by decide) meets.1

theorem configureHandsZero_refused : ¬ MeetsIpClock configureHandsZero := by
  intro meets
  obtain ⟨fresh, start, _⟩ := built_at someSources somePorts ⟨zeroKey⟩ noTime
  obtain ⟨_, _, reached⟩ := public_net_constructed_reached start
  exact configureAtZero_refused fresh.ifaceState.stack (by decide) reached.ipRead.configReady meets.1

end Runs

#print axioms pollTimeAsGiven_refused
#print axioms settingTimeOfBuild_refused
#print axioms emptyIngressForgets_refused
#print axioms anyIpHandsZero_refused
#print axioms configureHandsZero_refused

end StackAccept
