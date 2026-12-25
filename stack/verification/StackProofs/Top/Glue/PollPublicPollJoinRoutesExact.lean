import StackProofs.Top.Glue.PollConfigureLinkEvents
import StackProofs.Top.Glue.PollPublicPollJoinRoutesReached

/-! # What one native configuration adds to the logs of Link and IP

`ConfigurationAdds`: refused, nothing. Accepted, IP logs one commit of what the stack holds after it, and Link logs
the events of the calls the native loops made (`ConfigureLinkCallsOf`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

/-- What the configuration `requested` from the stack `before`, which left `after`, adds when Link's log is at
`time`. -/
def ConfigurationAdds {R MB : Usize} (time : Nat) (before after : Stack R MB) (requested : iface.Addressing)
    (accepted : Bool) (link : List LinkConfigEv) (ip : List IpNativeRoutedEv) : Prop :=
  match accepted with
  | false => link = [] ∧ ip = []
  | true => ip = [.evolved (.commit (commitOf before after))] ∧ ∃ calls,
      ConfigureLinkCallsOf before after requested.v4 requested.n4 requested.v6 requested.n6 requested.routing calls ∧
        ConfigurationLogged time before calls link

section Adds

variable {R MB : Usize} {time : Nat} {before after : Stack R MB} {requested : iface.Addressing} {accepted : Bool}
  {link : List LinkConfigEv} {ip : List IpNativeRoutedEv}

theorem ConfigurationAdds.linkQuiet (adds : ConfigurationAdds time before after requested accepted link ip) :
    ∀ e ∈ link, LinkEvQuiet e := by
  cases accepted with
  | false =>
    obtain ⟨rfl, _⟩ := adds
    exact fun _ no => nomatch no
  | true =>
    obtain ⟨_, _, _, logged⟩ := adds
    exact logged.quiet

theorem ConfigurationAdds.settingAt (adds : ConfigurationAdds time before after requested accepted link ip) :
    ∀ e ∈ link, SettingAt time e := by
  cases accepted with
  | false =>
    obtain ⟨rfl, _⟩ := adds
    exact fun _ no => nomatch no
  | true =>
    obtain ⟨_, _, _, logged⟩ := adds
    exact logged.settingAt

/-- IP's commit has no time of its own. -/
theorem ConfigurationAdds.ipUntimed (adds : ConfigurationAdds time before after requested accepted link ip)
    {cfg : fictionet_layer_ip.Config} : ∀ e ∈ ip, ipNativeRoutedTime cfg e = none := by
  cases accepted with
  | false =>
    obtain ⟨_, rfl⟩ := adds
    exact fun _ no => nomatch no
  | true =>
    obtain ⟨rfl, _⟩ := adds
    exact fun _ here => List.mem_singleton.mp here ▸ rfl

theorem ConfigurationAdds.noIpSetting (adds : ConfigurationAdds time before after requested accepted link ip) :
    ∀ e ∈ ip, ∀ ev, e ≠ .evolved (.setting ev) := by
  cases accepted with
  | false =>
    obtain ⟨_, rfl⟩ := adds
    exact fun _ no => nomatch no
  | true =>
    obtain ⟨rfl, _⟩ := adds
    intro e here ev same
    obtain rfl := List.mem_singleton.mp here
    cases same

end Adds

/-- One native configuration, explicit or owed by a poll, accepted or refused, moves a reached Link and IP to
reached ones, by what `ConfigurationAdds` names. -/
theorem PublicLowerReached.configuredNamed {p : PublicProfile} {before next : p.Iface} {m : PublicModel p}
    (at_ : PublicLowerReached p before m) {requested : iface.Addressing} {deferred accepted : Bool}
    (ran : NativeInterfaceConfigureRun before next requested deferred accepted) :
    ∃ link ip,
      IpCallsRan [⟨.configure requested.v4 requested.n4 requested.v6 requested.n6 requested.routing accepted,
          before.stack.last_now, before.stack.ip, next.stack.ip⟩] m.owed.ip next.stack.ip ∧
      ConfigurationAdds (m.linkRules.clock m.linkLog before.stack.last_now) before.stack next.stack requested accepted
        link ip ∧
      PublicLowerReached p next (m.configured (if accepted then requested else m.applied)
        (if accepted then linkCallClock before.stack else m.linkTarget) link ip ⟨next.stack.ip⟩) := by
  have fields := ran.reached_fields at_.ready ⟨at_.maxTime, at_.timeRead, at_.ready.linkDue⟩ at_.installed
  have sources : StackUdpSourcesValid next.stack :=
    (IpNativeUnifiedRel.stack_configure_sources (before := before.stack) at_.lower.ip at_.sourcesValid ran.native).1
  have calls : IpCallsRan [⟨.configure requested.v4 requested.n4 requested.v6 requested.n6 requested.routing accepted,
      before.stack.last_now, before.stack.ip, next.stack.ip⟩] m.owed.ip next.stack.ip := by
    rw [at_.owed.layer]; exact .one (.configure ran.native)
  have build : ∀ target link ip,
      ColdWildcardLowerAt m.base.link m.base.linkClock m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart
        (unlimitedStack next.stack) target (m.linkLog ++ link) m.linkEvents (m.ipLog ++ ip) m.ipEvents →
      PublicLowerReached p next
        (m.configured (if accepted then requested else m.applied) target link ip ⟨next.stack.ip⟩) :=
    fun target link ip lower => {
      lower, marked := stack_configure_preserves_config_gen_marked at_.marked ran.native, ready := fields.ready
      sources := sources
      anyIpCopied := stack_configure_any_ip at_.anyIpCopied ran.native
      sizesCopied := stack_configure_sizes at_.sizesCopied ran.native
        (m.base.device_mtus lower).1 (m.base.device_mtus lower).2
      medium := fields.lower.1.trans at_.medium
      deviceMtu := fields.deviceMtu.trans at_.deviceMtu
      maxTime := by rw [fields.clock]; exact at_.maxTime
      timeRead := by rw [fields.ifaceTime, fields.clock]; exact at_.timeRead
      installed := fields.installed
      owed := ⟨rfl⟩ }
  cases accepted with
  | false =>
    have ⟨same, _⟩ := stack_configure_native_refused ran.native
    exact ⟨[], [], calls, ⟨rfl, rfl⟩, build m.linkTarget [] [] (by rw [same]; simpa using at_.lower)⟩
  | true =>
    have unbounded := (stack_configure_unbounded ran.native).1
    have ready : LowerStackReady (unlimitedStack before.stack) :=
      ⟨at_.ready.linkDue, at_.ready.linkClock, at_.ready.ipClock⟩
    obtain ⟨target0, staged⟩ := at_.lower.staged ready at_.maxTime
    obtain ⟨_, _, ipKept, _, clock⟩ := stack_configure_factor unbounded
    have whole := callNow_eq_of_le_max_instant_ms at_.maxTime
    have call := whole.2
    have targetLe : target0.val ≤ before.stack.last_now.val := by
      have le := staged.targetTime
      rwa [call] at le
    obtain ⟨stages⟩ := Stack_configure_native_stages ran.native
    obtain ⟨gone, added, made⟩ := stages.linkCalls
    obtain ⟨steps, gone4, course, named, outside⟩ := stages.linkCourse made
    obtain ⟨link, stage, logged⟩ := link_configured (before := unlimitedStack before.stack)
      (out := unlimitedStack next.stack) staged.link at_.medium targetLe whole.1 course.unbounded.1
    have names : (steps.map fun step => (step.1, unboundedReceive step.2)).map Prod.fst = steps.map Prod.fst := by
      rw [List.map_map]; rfl
    rw [names, named] at logged
    obtain ⟨_, _, _, _, _, _, atSt⟩ := staged.ip
    have ip := (atSt.commit_step unbounded).1
    have commitEq : commitOf (unlimitedStack before.stack) (unboundedStack next.stack) =
        commitOf before.stack next.stack := rfl
    rw [commitEq] at ip
    have lower : ColdWildcardLowerAt m.base.link m.base.linkClock m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart
        (unlimitedStack next.stack) (linkCallClock before.stack) (m.linkLog ++ link) m.linkEvents
        (m.ipLog ++ [.evolved (.commit (commitOf before.stack next.stack))]) m.ipEvents := by
      refine .inl ⟨stage, ?_, ⟨_, _, _, _, _, _, ip⟩, ?_⟩
      · change (linkCallClock before.stack).val ≤ (Machines.callNow (unboundedStack next.stack).last_now).val
        rw [clock]
        change (linkCallClock before.stack).val ≤ (Machines.callNow before.stack.last_now).val
        rw [call]
        exact linkCallClock_le at_.ready.linkClock
      · change (unboundedStack next.stack).ip.host.now.val ≤ Machines.callTime (unboundedStack next.stack).last_now
        rw [ipKept.2.2.2.2.1, clock]; exact staged.clock
    exact ⟨link, _, calls, ⟨rfl, _, ⟨stages, gone4, gone, added, made, rfl, outside⟩, logged⟩, build _ link _ lower⟩

/-- The same of the whole reached state. TCP and UDP are as they were. -/
theorem PublicReached.configuredNamed {p : PublicProfile} {before : p.State} {m : PublicModel p}
    (reached : PublicReached p before m) {next : p.Iface} {requested : iface.Addressing} {deferred accepted : Bool}
    (ran : NativeInterfaceConfigureRun before.ifaceState next requested deferred accepted) :
    ∃ link ip,
      IpCallsRan [⟨.configure requested.v4 requested.n4 requested.v6 requested.n6 requested.routing accepted,
          before.ifaceState.stack.last_now, before.ifaceState.stack.ip, next.stack.ip⟩] m.owed.ip next.stack.ip ∧
      ConfigurationAdds (m.linkRules.clock m.linkLog before.ifaceState.stack.last_now) before.ifaceState.stack
        next.stack requested accepted link ip ∧
      PublicReached p (before.withIface next) (m.configured (if accepted then requested else m.applied)
        (if accepted then linkCallClock before.ifaceState.stack else m.linkTarget) link ip ⟨next.stack.ip⟩) := by
  obtain ⟨link, ip, calls, adds, lower⟩ := reached.lower.configuredNamed ran
  have joined := lower.joined reached.crossed.lower.linked
  exact ⟨link, ip, calls, adds, {
    lower, tcp := reached.tcp
    udp := ⟨reached.udp.carrier, reached.udp.aligned, reached.udp.ledger, reached.udp.rooms⟩
    crossed := { lower := joined, ip := joined.upper, tcp := reached.crossed.tcp, udp := reached.crossed.udp
                 upper := reached.crossed.upper }
    synced := reached.synced }⟩

#print axioms PublicLowerReached.configuredNamed
#print axioms PublicReached.configuredNamed

end StackGlue.Poll
