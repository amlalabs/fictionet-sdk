import StackProofs.Top.Glue.PollNetTraceReceiveLimitConfigureStack
import StackProofs.Top.Glue.PollNetTraceStepQuietEventCore
import StackProofs.Top.Glue.PollNetTraceModel
import StackProofs.Top.Glue.PollLinkCallClock

/-! # What the Link calls of one configuration add to Link's log

Each call adds one event, which holds its argument. On Ethernet time passes first, to the stack's clock, by events
of Link's own form. On bare IP no time passes: the events of the IPv6 requests are at Link's own clock.

NOT FIXED: which entries of the ARP table are dropped as time passes, and what Link's rules say an IPv6 request
leaves (`own`, `reports`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open LinkLayerForm LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace StackGlue.Poll

/-- `event` is what the call adds, on a Link with room for `places` broadcast addresses, at `time`. -/
def ConfigureLinkCall.Logs (places time : Nat) : ConfigureLinkCall → LinkConfigEv → Prop
  | .address4 request, event => event = .directAddress4 (readAddress4Request request)
  | .broadcasts addresses, event =>
    event = .directSetIpv4Broadcasts ((addresses.val.take (min places 4)).map bytes4)
  | .request request, event => ∃ own reports, event = .directRequest6 time (readAddressRequest request) own reports

/-- `events` are what the calls `calls` of a configuration add to Link's log. -/
def ConfigurationLogged {R MB : Usize} (before : Stack R MB) (calls : List ConfigureLinkCall)
    (events : List LinkConfigEv) : Prop :=
  ∃ own asked, OnlyTime before.last_now.val own ∧ (before.link.medium = .Ip → own = []) ∧
    events = own.map .normal ++ asked ∧
    List.Forall₂ (ConfigureLinkCall.Logs before.link.broadcasts_capacity.val (linkCallClock before).val) calls asked

theorem ConfigureLinkCall.Logs.quiet {places time : Nat} {call : ConfigureLinkCall} {event : LinkConfigEv}
    (logs : call.Logs places time event) : LinkEvQuiet event := by
  cases call with
  | address4 =>
    obtain rfl := logs
    exact ⟨(fun _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
  | broadcasts =>
    obtain rfl := logs
    exact ⟨(fun _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
  | request =>
    obtain ⟨_, _, rfl⟩ := logs
    exact ⟨(fun _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩

/-- A configuration sets no station address and teaches no neighbour. -/
theorem ConfigurationLogged.quiet {R MB : Usize} {before : Stack R MB} {calls : List ConfigureLinkCall}
    {events : List LinkConfigEv} (logged : ConfigurationLogged before calls events) : ∀ e ∈ events, LinkEvQuiet e := by
  obtain ⟨own, asked, _, _, rfl, logs⟩ := logged
  intro e here
  rcases List.mem_append.mp here with here | here
  · exact (linkEvNormal_map_normal own e here).quiet
  · clear * - logs here
    induction logs with
    | nil => cases here
    | cons this _ ih =>
      rcases List.mem_cons.mp here with rfl | here
      · exact this.quiet
      · exact ih here

/-- No call of a configuration changes how many broadcast addresses Link has room for. -/
theorem ConfigureLinkCall.keeps_places {now : U64} {link next : StackDriven.LinkState} :
    ∀ {call : ConfigureLinkCall}, call.run now link = ok next → next.broadcasts_capacity = link.broadcasts_capacity
  | .address4 _, run => (link_address4_native_frame run).1 .broadcastsCapacity (by decide)
  | .broadcasts _, run => (link_set_ipv4_broadcasts_keeps_parts run).1 .broadcastsCapacity (by decide)
  | .request _, run => (request6_keeps run).2.2.2.2.2.2

/-- A relation that follows each call by one event follows the whole course. -/
theorem ConfigureLinkCourse.logged {now : U64} {places time : Nat}
    {Rel : StackDriven.LinkState → List LinkConfigEv → Prop}
    (one : ∀ {link events} (call : ConfigureLinkCall), Rel link events → ∃ next event, call.run now link = ok next ∧
      Rel next (events ++ [event]) ∧ call.Logs places time event)
    {link out : StackDriven.LinkState} {steps : List (ConfigureLinkCall × StackDriven.LinkState)}
    (course : ConfigureLinkCourse now link steps out) {events : List LinkConfigEv} (rel : Rel link events) :
    ∃ asked, Rel out (events ++ asked) ∧
      List.Forall₂ (ConfigureLinkCall.Logs places time) (steps.map Prod.fst) asked := by
  induction course generalizing events with
  | done _ => exact ⟨[], by simpa using rel, .nil⟩
  | call run _ ih =>
    obtain ⟨_, event, again, rel, logs⟩ := one _ rel
    cases Library.ok_inj (run.symm.trans again)
    obtain ⟨asked, rel, all⟩ := ih rel
    exact ⟨event :: asked, by simpa using rel, .cons logs all⟩

section One

variable {c₀ : _root_.Link.Calls.Config} {lh : LinkCrossed} {now : U64} {places : Usize}
  {link : StackDriven.LinkState} {events : List LinkConfigEv}

private theorem ethernet_logs (call : ConfigureLinkCall)
    (rel : LinkClockRel c₀ link now events lh ∧ EmptySpaced link ∧ link.broadcasts_capacity = places) :
    ∃ next event, call.run now link = ok next ∧
      (LinkClockRel c₀ next now (events ++ [event]) lh ∧ EmptySpaced next ∧ next.broadcasts_capacity = places) ∧
      call.Logs places.val now.val event := by
  obtain ⟨rel, spaced, rfl⟩ := rel
  cases call with
  | address4 request =>
    obtain ⟨next, native, _, after⟩ := rel.address4_step request
    exact ⟨next, _, native, ⟨after, spaced.address4 native,
      ConfigureLinkCall.keeps_places (now := now) (call := .address4 request) native⟩, rfl⟩
  | broadcasts addresses =>
    obtain ⟨next, native, _, after⟩ := rel.set_ipv4_broadcasts_step (fun _ => spaced) addresses
    exact ⟨next, _, native, ⟨after, spaced.set_ipv4_broadcasts native,
      ConfigureLinkCall.keeps_places (now := now) (call := .broadcasts addresses) native⟩, rfl⟩
  | request request =>
    obtain ⟨next, own, reports, native, _, after⟩ := rel.request6_at_step request
    exact ⟨next, _, native, ⟨after, spaced.request native,
      ConfigureLinkCall.keeps_places (now := now) (call := .request request) native⟩, own, reports, rfl⟩

private theorem disabledV6_logs (call : ConfigureLinkCall)
    (rel : DisabledV6EthClockRel c₀ link now events lh ∧ EmptySpaced link ∧ link.broadcasts_capacity = places) :
    ∃ next event, call.run now link = ok next ∧
      (DisabledV6EthClockRel c₀ next now (events ++ [event]) lh ∧ EmptySpaced next ∧
        next.broadcasts_capacity = places) ∧
      call.Logs places.val now.val event := by
  obtain ⟨rel, spaced, rfl⟩ := rel
  cases call with
  | address4 request =>
    obtain ⟨next, native, after, _⟩ := rel.address4_step request
    exact ⟨next, _, native, ⟨after, spaced.address4 native,
      ConfigureLinkCall.keeps_places (now := now) (call := .address4 request) native⟩, rfl⟩
  | broadcasts addresses =>
    obtain ⟨next, native, after, _⟩ := rel.set_ipv4_broadcasts_step (fun _ => spaced) addresses
    exact ⟨next, _, native, ⟨after, spaced.set_ipv4_broadcasts native,
      ConfigureLinkCall.keeps_places (now := now) (call := .broadcasts addresses) native⟩, rfl⟩
  | request request =>
    exact ⟨link, _, rel.request6_run now request, ⟨rel.request6_step now request, spaced, rfl⟩, [], [], rfl⟩

private theorem bareIp_logs {clock : U64} (call : ConfigureLinkCall)
    (rel : BareIpConfigRel c₀ link events lh ∧ link.now = clock ∧ link.broadcasts_capacity = places) :
    ∃ next event, call.run now link = ok next ∧
      (BareIpConfigRel c₀ next (events ++ [event]) lh ∧ next.now = clock ∧ next.broadcasts_capacity = places) ∧
      call.Logs places.val clock.val event := by
  obtain ⟨rel, rfl, rfl⟩ := rel
  cases call with
  | address4 request =>
    obtain ⟨next, native, after, still⟩ := rel.address4_step request
    exact ⟨next, _, native, ⟨after, still,
      ConfigureLinkCall.keeps_places (now := now) (call := .address4 request) native⟩, rfl⟩
  | broadcasts addresses =>
    obtain ⟨next, native, after, still⟩ := rel.set_ipv4_broadcasts_step addresses
    exact ⟨next, _, native, ⟨after, still,
      ConfigureLinkCall.keeps_places (now := now) (call := .broadcasts addresses) native⟩, rfl⟩
  | request request =>
    obtain ⟨next, own, reports, native, after, still⟩ := rel.request6_step now request
    exact ⟨next, _, native, ⟨after, still,
      ConfigureLinkCall.keeps_places (now := now) (call := .request request) native⟩, own, reports, rfl⟩

end One

/-- The Link calls of a configuration move Link's log by the events they log, on any medium. -/
theorem link_configured {p : PublicProfile} {base : PublicBase p} {before out : Stack p.R p.MB} {target : U64}
    {ll : List LinkConfigEv} {lh : List PollLinkEv} {steps : List (ConfigureLinkCall × StackDriven.LinkState)}
    (stage : base.linkClock.Stage before.link target ll lh) (on : before.link.medium = base.medium)
    (early : target.val ≤ before.last_now.val) (cap : before.last_now.val < U64.max)
    (course : ConfigureLinkCourse before.last_now before.link steps out.link) :
    ∃ events, base.linkClock.Stage out.link (linkCallClock before) (ll ++ events) lh ∧
      ConfigurationLogged before (steps.map Prod.fst) events := by
  have castStage : base.linkClock.Stage =
      (configuredLinkStagedClockLaws p.R p.MB base.linkCfg base.mtu base.medium).Stage :=
    LinkStagedClockLaws.cast_stage (configuredLinkStagedClockLaws p.R p.MB base.linkCfg base.mtu base.medium)
      base.linkRel.symm
  have limit := course.unbounded.2.2
  rw [castStage] at stage ⊢
  cases medium : base.medium with
  | Ip =>
    rw [medium] at stage on
    change (BareIpConfigRel base.linkCfg before.link ll lh ∧ before.link.now = target) ∧
      before.link.receive_limit = core.num.Usize.MAX at stage
    obtain ⟨asked, ⟨after, still, _⟩, logs⟩ := course.logged
      (Rel := fun s l => BareIpConfigRel base.linkCfg s l lh ∧ s.now = before.link.now ∧
        s.broadcasts_capacity = before.link.broadcasts_capacity) bareIp_logs ⟨stage.1.1, rfl, rfl⟩
    exact ⟨asked, ⟨⟨after, still.trans (linkCallClock_ip on).symm⟩, limit.trans stage.2⟩, [], asked,
      (fun _ no => nomatch no), (fun _ => rfl), rfl, by rw [linkCallClock_ip on]; exact logs⟩
  | Ethernet =>
    rw [medium] at stage on
    have noIp {own : List _root_.Link.Calls.Ev} : before.link.medium = .Ip → own = [] :=
      fun ip => by rw [on] at ip; cases ip
    by_cases ipv6 : 1280 ≤ base.mtu.val
    · rw [configuredLinkStage_ethernet ipv6] at stage ⊢
      obtain ⟨own, just, ahead⟩ := stage.1.1.later early
      obtain ⟨asked, ⟨after, spaced, _⟩, logs⟩ := course.logged
        (Rel := fun s l => LinkClockRel base.linkCfg s before.last_now l lh ∧ EmptySpaced s ∧
          s.broadcasts_capacity = before.link.broadcasts_capacity) ethernet_logs ⟨ahead, stage.1.2, rfl⟩
      exact ⟨own.map .normal ++ asked, ⟨⟨by rw [linkCallClock_ethernet on, ← List.append_assoc]; exact after, spaced⟩,
        limit.trans stage.2⟩, own, asked, just, noIp, rfl, by rw [linkCallClock_ethernet on]; exact logs⟩
    · rw [configuredLinkStage_disabledV6 ipv6] at stage ⊢
      obtain ⟨own, just, ahead⟩ := stage.1.1.later early cap
      obtain ⟨asked, ⟨after, spaced, _⟩, logs⟩ := course.logged
        (Rel := fun s l => DisabledV6EthClockRel base.linkCfg s before.last_now l lh ∧ EmptySpaced s ∧
          s.broadcasts_capacity = before.link.broadcasts_capacity) disabledV6_logs ⟨ahead, stage.1.2, rfl⟩
      exact ⟨own.map .normal ++ asked, ⟨⟨by rw [linkCallClock_ethernet on, ← List.append_assoc]; exact after, spaced⟩,
        limit.trans stage.2⟩, own, asked, just, noIp, rfl, by rw [linkCallClock_ethernet on]; exact logs⟩

#print axioms ConfigurationLogged.quiet
#print axioms ConfigureLinkCourse.logged
#print axioms link_configured

end StackGlue.Poll
