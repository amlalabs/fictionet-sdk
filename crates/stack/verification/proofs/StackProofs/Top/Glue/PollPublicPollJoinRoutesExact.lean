import StackProofs.Top.Glue.PollPublicStackStep
import StackProofs.Top.Glue.PollConfigureLinkEvents
import StackProofs.Top.Glue.PollNetTraceLinkHeld
import StackProofs.Top.Glue.PollPublicPollJoinIpLog
import StackProofs.Top.Glue.PollPublicPollJoinRoutesReached
import StackProofs.Top.Glue.StaysInsideGrown

/-! # What one native configuration adds to the logs of Link and IP

`ConfigurationAdds`: refused, nothing. Accepted, IP logs one commit of what the stack holds after it, and Link logs
the events of the calls the native loops made (`ConfigureLinkCallsOf`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open IpLayerTop LinkLayerForm

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- What the configuration `requested` from the stack `before`, which left `after`, adds when Link's log is at
`time`. -/
def ConfigurationAdds {im : IpMemory} (cfg : _root_.Link.Calls.Config)
    (prior : List LinkConfigEv) (time : Nat) (before after : stackOn! lm im) (requested : iface.Addressing)
    (accepted : Bool) (link : List LinkConfigEv) (ip : List IpNativeRoutedEv) : Prop :=
  match accepted with
  | false => link = [] ∧ ip = []
  | true => (∃ keep4 keep6, ip = (commitEvents before after keep4 keep6).map .evolved) ∧ ∃ calls,
      ConfigureLinkCallsOf before after requested.v4 requested.n4 requested.v6 requested.n6 requested.routing calls ∧
        ConfigurationLogged cfg prior time before calls link

section Adds

variable {im : IpMemory} {cfg : _root_.Link.Calls.Config} {prior : List LinkConfigEv}
  {time : Nat} {before after : stackOn! lm im} {requested : iface.Addressing} {accepted : Bool}
  {link : List LinkConfigEv} {ip : List IpNativeRoutedEv}

/-- IP gives the link nothing in it. -/
theorem ConfigurationAdds.gives_nothing (adds : ConfigurationAdds cfg prior time before after requested accepted link ip)
    (c₀ : fictionet_layer_ip.Config) : ∀ e ∈ ip, GivesNothing c₀ e := by
  cases accepted with
  | false => rw [adds.2]; exact List.forall_mem_nil _
  | true =>
    obtain ⟨⟨_, _, rfl⟩, _⟩ := adds
    exact List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_singleton.mpr rfl⟩

theorem ConfigurationAdds.linkQuiet (adds : ConfigurationAdds cfg prior time before after requested accepted link ip) :
    ∀ e ∈ link, LinkEvQuiet e := by
  cases accepted with
  | false =>
    obtain ⟨rfl, _⟩ := adds
    exact fun _ no => nomatch no
  | true =>
    obtain ⟨_, _, made, logged⟩ := adds
    exact logged.quiet made.no_anycast

theorem ConfigurationAdds.settingAt (adds : ConfigurationAdds cfg prior time before after requested accepted link ip) :
    ∀ e ∈ link, SettingAt time e := by
  cases accepted with
  | false =>
    obtain ⟨rfl, _⟩ := adds
    exact fun _ no => nomatch no
  | true =>
    obtain ⟨_, _, _, logged⟩ := adds
    exact logged.settingAt

/-- Every IPv6 request uses the solicitation deferral events at its place in the configuration log. -/
theorem ConfigurationAdds.requestsPutOff
    (adds : ConfigurationAdds cfg prior time before after requested accepted link ip) :
    RequestsPutOff cfg time prior link := by
  cases accepted with
  | false =>
    obtain ⟨rfl, _⟩ := adds
    exact requestsPutOff_of_no_request6 (by simp)
  | true =>
    obtain ⟨_, _, _, _, _, _, _, _, starts⟩ := adds
    exact starts

/-- IP's clock moves to the time of the call, and its commit has no time of its own. -/
theorem ConfigurationAdds.ipTime (adds : ConfigurationAdds cfg prior time before after requested accepted link ip)
    {cfg : fictionet_layer_ip.Config} : ∀ e ∈ ip, ∀ t, ipNativeRoutedTime cfg e = some t →
      t = (clocked before).ip.host.now.val := by
  cases accepted with
  | false =>
    obtain ⟨_, rfl⟩ := adds
    exact fun _ no => nomatch no
  | true =>
    obtain ⟨⟨_, _, rfl⟩, _⟩ := adds
    intro e here t timed
    rcases List.mem_cons.mp here with rfl | here
    · exact (Option.some.inj timed).symm
    · cases List.mem_singleton.mp here; cases timed

/-- They send no message that IP owes. -/
theorem ConfigurationAdds.silent (adds : ConfigurationAdds cfg prior time before after requested accepted link ip) :
    ipOwedOutputs ip = [] := by
  cases accepted with
  | false => obtain ⟨_, rfl⟩ := adds; rfl
  | true => obtain ⟨⟨_, _, rfl⟩, _⟩ := adds; rfl

theorem ConfigurationAdds.noIpSetting (adds : ConfigurationAdds cfg prior time before after requested accepted link ip) :
    ∀ e ∈ ip, ∀ ev, e ≠ .evolved (.setting ev) := by
  cases accepted with
  | false =>
    obtain ⟨_, rfl⟩ := adds
    exact fun _ no => nomatch no
  | true =>
    obtain ⟨⟨_, _, rfl⟩, _⟩ := adds
    simp [commitEvents]

/-- The commit on IP's log is the one of the call. -/
theorem ConfigurationAdds.commit_eq (adds : ConfigurationAdds cfg prior time before after requested accepted link ip)
    {change : IpCommit} (here : .evolved (.commit change) ∈ ip) : change = commitOf (clocked before) after := by
  cases accepted with
  | false => rw [adds.2] at here; cases here
  | true =>
    obtain ⟨⟨_, _, rfl⟩, _⟩ := adds
    simpa [commitEvents] using here

end Adds

/-- At the actual entry and return clocks of a configuration, the reached ARP table follows the same log. -/
def ConfigureArpTransfer {p : PublicProfile} (m : PublicModel p) (before after : stackOn! p.link p.ip)
    (events : List LinkConfigEv) : Prop :=
  ∃ start finish,
    m.base.linkClock.Stage (unlimitedStack before).link start m.linkLog m.linkEvents ∧
    m.base.linkClock.Stage (unlimitedStack after).link finish (m.linkLog ++ events) m.linkEvents ∧
    (m.base.medium = .Ethernet →
      LinkArpTableHeld m.base.linkCfg { (unlimitedStack before).link with now := start } m.linkLog →
      LinkArpTableHeld m.base.linkCfg { (unlimitedStack after).link with now := finish } (m.linkLog ++ events)) ∧
    (m.base.medium = .Ethernet →
      LinkArpRequestsRecorded m.base.linkCfg { (unlimitedStack before).link with now := start } m.linkLog →
      LinkArpRequestsRecorded m.base.linkCfg { (unlimitedStack after).link with now := finish } (m.linkLog ++ events))

/-- A native configuration transfers both parts of the record at the two
stages of its own Link suffix, including a refusal with no suffix. -/
theorem ConfigureArpTransfer.keeps_record {p : PublicProfile} {m next : PublicModel p} {before after : p.Iface}
    {events : List LinkConfigEv}
    (transfer : ConfigureArpTransfer m before.stack after.stack events)
    (base : next.base = m.base) (log : next.linkLog = m.linkLog ++ events)
    (prior : PublicArpRecorded p before m) :
    PublicArpRecorded p after next := by
  obtain ⟨start, finish, came, went, table, requests⟩ := transfer
  intro eth tick latest
  rw [base] at eth latest ⊢
  rw [log] at latest ⊢
  have old := prior eth start (m.base.ethernet_stage_latest eth came)
  have finishTime := UScalar.eq_of_val_eq (latest.symm.trans (m.base.ethernet_stage_latest eth went))
  cases finishTime
  exact ⟨table eth old.1, requests eth old.2⟩

/-- One native configuration, explicit or owed by a poll, accepted or refused, moves a reached Link and IP to
reached ones, by what `ConfigurationAdds` names. The interface `after` it may show an addressing of its own, which is
the one the layers hold (`held`). -/
theorem PublicLowerReached.configured {p : PublicProfile} {before next after : p.Iface} {m : PublicModel p}
    (at_ : PublicLowerReached p before m) {requested : iface.Addressing} {deferred accepted : Bool}
    (ran : NativeInterfaceConfigureRun before next requested deferred accepted) (stack : after.stack = next.stack)
    (now : after.now = next.now) (mtu : after.cx.device_ip_mtu = next.cx.device_ip_mtu)
    (held : AppliedHeld after (if accepted then requested else m.applied)) :
    ∃ link ip,
      IpCallsRan [⟨.configure requested.v4 requested.n4 requested.v6 requested.n6 requested.routing accepted,
          before.stack.last_now, before.stack.ip, next.stack.ip⟩] m.owed.ip next.stack.ip ∧
      ConfigurationAdds m.base.linkCfg m.linkLog (m.linkRules.clock m.linkLog before.stack.last_now) before.stack next.stack requested accepted
        link ip ∧
      PublicLowerReached p after (m.configured (if accepted then requested else m.applied)
        (if accepted then linkCallClock before.stack else m.linkTarget) link ip ⟨next.stack.ip⟩) ∧
      ConfigureArpTransfer m before.stack after.stack link := by
  have fields := ran.reached_fields at_.ready ⟨at_.maxTime, at_.timeRead, at_.ready.linkDue⟩ at_.installed
  have sources : StackUdpSourcesValid next.stack :=
    (IpNativeUnifiedRel.stack_configure_sources (before := before.stack) at_.lower.ip at_.sourcesValid ran.native).1
  have calls : IpCallsRan [⟨.configure requested.v4 requested.n4 requested.v6 requested.n6 requested.routing accepted,
      before.stack.last_now, before.stack.ip, next.stack.ip⟩] m.owed.ip next.stack.ip := by
    rw [at_.owed.layer]; exact .one (.configure ran.native)
  have build : ∀ target link ip,
      ColdWildcardLowerAt m.base.link m.base.linkClock m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart
        (unlimitedStack next.stack) target (m.linkLog ++ link) m.linkEvents (m.ipLog ++ ip) m.ipEvents →
      ConfigureArpTransfer m before.stack after.stack link →
      PublicLowerReached p after (m.configured (if accepted then requested else m.applied) target link ip ⟨next.stack.ip⟩) :=
    fun target link ip lower record => {
      lower := by rw [stack]; exact lower
      marked := by rw [stack]; exact stack_configure_preserves_config_gen_marked at_.marked ran.native
      ready := by rw [stack]; exact fields.ready
      sources := by rw [stack]; exact ⟨sources.1, sources.2, sources.3, sources.4⟩
      anyIpCopied := by rw [stack]; exact stack_configure_any_ip at_.anyIpCopied ran.native
      sizesCopied := by
        rw [stack]
        exact stack_configure_sizes at_.sizesCopied ran.native (m.base.device_mtus lower).1 (m.base.device_mtus lower).2
      medium := by rw [stack]; exact fields.lower.1.trans at_.medium
      deviceMtu := mtu.trans (fields.deviceMtu.trans at_.deviceMtu)
      maxTime := by rw [stack, fields.clock]; exact at_.maxTime
      timeRead := by rw [now, stack, fields.ifaceTime, fields.clock]; exact at_.timeRead
      installed := fields.installed.of_same (by rw [stack]; exact .refl _)
      owed := by rw [stack]; exact ⟨rfl⟩
      called := StackStep.keeps_linkCalled (.untouched (by rw [stack]))
        (StackStep.keeps_linkCalled (.configure ran.native) at_.called)
      held
      arp := record.keeps_record rfl rfl at_.arp }
  have ready : LowerStackReady (unlimitedStack before.stack) := at_.ready.any_limit
  obtain ⟨target0, staged⟩ := at_.lower.staged ready at_.maxTime
  cases accepted with
  | false =>
    have ⟨same, _⟩ := stack_configure_native_refused ran.native
    have transfer : ConfigureArpTransfer m before.stack after.stack [] := by
      unfold ConfigureArpTransfer
      rw [stack, same, List.append_nil]
      exact ⟨target0, target0, staged.link, staged.link, (fun _ held => held), fun _ requests => requests⟩
    exact ⟨[], [], calls, ⟨rfl, rfl⟩,
      build m.linkTarget [] [] (by rw [same]; simpa using at_.lower) transfer, transfer⟩
  | true =>
    have unbounded := (stack_configure_unbounded ran.native).1
    obtain ⟨_, _, ipKept, _, clock⟩ := stack_configure_factor unbounded
    have whole := callNow_eq_of_le_max_instant_ms at_.maxTime
    have call := whole.2
    have targetLe : target0.val ≤ before.stack.last_now.val := by
      have le := staged.targetTime
      rwa [call] at le
    obtain ⟨stages⟩ := Stack_configure_native_stages ran.native
    obtain ⟨gone, added, made⟩ := stages.linkCalls
    obtain ⟨steps, gone4, added4, course, named, made4⟩ := stages.linkCourse made
    obtain ⟨link, stage, logged, arpTable, arpRequests⟩ := link_configured (before := unlimitedStack before.stack)
      (out := unlimitedStack next.stack) staged.link ((LinkLayerTop.limited_medium ..).trans at_.medium) targetLe whole.1
        course.unbounded.1
    rw [List.map_map] at logged
    change ConfigurationLogged _ _ _ _ (steps.map Prod.fst) link at logged
    rw [named] at logged
    simp only [ConfigurationLogged, LinkReceiveLimit.limited_broadcasts_capacity] at logged
    rw [linkCallClock_any_limit] at stage arpTable arpRequests
    obtain ⟨keep4, keep6, ip, -⟩ := ipNativeUnifiedRel_configure_commit staged.ip unbounded
    have commitEq : commitEvents (unlimitedStack before.stack) (unboundedStack next.stack) keep4 keep6 =
        commitEvents before.stack next.stack keep4 keep6 := rfl
    rw [commitEq] at ip
    have lower : ColdWildcardLowerAt m.base.link m.base.linkClock m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart
        (unlimitedStack next.stack) (linkCallClock before.stack) (m.linkLog ++ link) m.linkEvents
        (m.ipLog ++ (commitEvents before.stack next.stack keep4 keep6).map .evolved) m.ipEvents := by
      refine .inl ⟨stage, ?_, ip, ?_⟩
      · change (linkCallClock before.stack).val ≤ (Machines.callNow (unboundedStack next.stack).last_now).val
        rw [clock]
        change (linkCallClock before.stack).val ≤ (Machines.callNow before.stack.last_now).val
        rw [call]
        exact linkCallClock_le at_.ready.linkClock
      · change (unboundedStack next.stack).ip.host.now.val ≤ Machines.callTime (unboundedStack next.stack).last_now
        have early := staged.clock
        rw [ipKept.now, clock, clocked_now]
        exact Nat.max_le.mpr ⟨early, le_of_eq (Machines.callNow_val _)⟩
    have transfer : ConfigureArpTransfer m before.stack after.stack link := by
      unfold ConfigureArpTransfer
      rw [stack]
      exact ⟨target0, linkCallClock before.stack, staged.link, stage, arpTable, arpRequests⟩
    exact ⟨link, _, calls, ⟨⟨keep4, keep6, rfl⟩, _, ⟨stages, gone4, added4, gone, added, made4, made, rfl⟩, logged⟩,
      build _ link _ lower transfer, transfer⟩

/-- The same of the whole reached state. TCP and UDP are as they were. -/
theorem PublicReached.configured_with_arp_table {p : PublicProfile} {before : p.State} {m : PublicModel p}
    (reached : PublicReached p before m) {next after : p.Iface} {requested : iface.Addressing} {deferred accepted : Bool}
    (ran : NativeInterfaceConfigureRun before.ifaceState next requested deferred accepted)
    (stack : after.stack = next.stack) (now : after.now = next.now)
    (mtu : after.cx.device_ip_mtu = next.cx.device_ip_mtu)
    (held : AppliedHeld after (if accepted then requested else m.applied)) :
    ∃ link ip,
      IpCallsRan [⟨.configure requested.v4 requested.n4 requested.v6 requested.n6 requested.routing accepted,
          before.ifaceState.stack.last_now, before.ifaceState.stack.ip, next.stack.ip⟩] m.owed.ip next.stack.ip ∧
      ConfigurationAdds m.base.linkCfg m.linkLog (m.linkRules.clock m.linkLog before.ifaceState.stack.last_now) before.ifaceState.stack
        next.stack requested accepted link ip ∧
      PublicReached p (before.withIface after) (m.configured (if accepted then requested else m.applied)
        (if accepted then linkCallClock before.ifaceState.stack else m.linkTarget) link ip ⟨next.stack.ip⟩) ∧
      ConfigureArpTransfer m before.ifaceState.stack after.stack link := by
  obtain ⟨link, ip, calls, adds, lower, arpTable⟩ := reached.lower.configured ran stack now mtu held
  have joined := lower.joined reached.crossed.lower.linked
  exact ⟨link, ip, calls, adds, reached.of_link_log_append rfl rfl rfl lower reached.tcp
    { reached.udp with }
    { lower := joined, ip := joined.upper, tcp := reached.crossed.tcp, udp := reached.crossed.udp
      upper := reached.crossed.upper, inside := StaysInside.quiet reached.crossed.inside (adds.gives_nothing _) } reached.synced, arpTable⟩

/-- One configuration moves the reached state through the native configuration log. -/
theorem PublicReached.configured {p : PublicProfile} {before : p.State} {m : PublicModel p}
    (reached : PublicReached p before m) {next after : p.Iface} {requested : iface.Addressing} {deferred accepted : Bool}
    (ran : NativeInterfaceConfigureRun before.ifaceState next requested deferred accepted)
    (stack : after.stack = next.stack) (now : after.now = next.now)
    (mtu : after.cx.device_ip_mtu = next.cx.device_ip_mtu)
    (held : AppliedHeld after (if accepted then requested else m.applied)) :
    ∃ link ip,
      IpCallsRan [⟨.configure requested.v4 requested.n4 requested.v6 requested.n6 requested.routing accepted,
          before.ifaceState.stack.last_now, before.ifaceState.stack.ip, next.stack.ip⟩] m.owed.ip next.stack.ip ∧
      ConfigurationAdds m.base.linkCfg m.linkLog (m.linkRules.clock m.linkLog before.ifaceState.stack.last_now) before.ifaceState.stack
        next.stack requested accepted link ip ∧
      PublicReached p (before.withIface after) (m.configured (if accepted then requested else m.applied)
        (if accepted then linkCallClock before.ifaceState.stack else m.linkTarget) link ip ⟨next.stack.ip⟩) := by
  obtain ⟨link, ip, calls, adds, reached, _⟩ := reached.configured_with_arp_table ran stack now mtu held
  exact ⟨link, ip, calls, adds, reached⟩

#print axioms PublicLowerReached.configured
#print axioms PublicReached.configured

end StackGlue.Poll
