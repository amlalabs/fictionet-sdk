import StackProofs.Top.Glue.PollConfigureGivenLog
import StackProofs.Top.Glue.PollReachedTables
import StackProofs.Top.Glue.PollPublicClockContextObservationsTcpPollWhole
import StackProofs.Top.Glue.PollNativeUnifiedIpConfigure
import StackProofs.Top.Glue.PollPublicPollJoinIpOwed
import StackProofs.Top.Glue.PollPublicPollJoinRoutesCall
import StackProofs.Top.Glue.PollPublicPollJoinSteps
import StackProofs.Top.Glue.PollPublicPollJoinRoutesExact
import StackProofs.Top.Glue.PollPublicSettingsStamped

/-! # The configuration a poll owes -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

/-- The stack is configured with the addressing that changed, and never refuses it. The model goes on by the events of Link
and IP. Nothing is set at Link. -/
theorem PublicReached.routes_configured {p : PublicProfile} {before : p.State} {m : PublicModel p}
    (reached : PublicReached p before m) (pending : before.ifaceState.changed = true) {next : p.Iface}
    (ran : iface.InterfaceOf.routes_due p.link.mem p.ip.mem before.ifaceState = ok next) :
    let a := before.ifaceState.cx.addressing
    ∃ link ip, NativeInterfaceConfigureRun before.ifaceState next a true true ∧
      IpCallsRan [⟨.configure a.v4 a.n4 a.v6 a.n6 a.routing true, before.ifaceState.stack.last_now,
        before.ifaceState.stack.ip, next.stack.ip⟩] m.owed.ip next.stack.ip ∧
      ConfigurationAdds m.base.linkCfg m.linkLog (m.linkRules.clock m.linkLog before.ifaceState.stack.last_now)
        before.ifaceState.stack next.stack a true link ip ∧
      PublicPollQuiet before (before.withIface next) (configurationSeen link ip) m.udp.log.sends ∧
      PublicReached p (before.withIface next)
        (m.configured a (linkCallClock before.ifaceState.stack) link ip ⟨next.stack.ip⟩) := by
  obtain ⟨accepted, run⟩ := native_interface_routes_due_of_run ran
  have ready := reached.lower.tablesReady
  have ⟨given, fits⟩ := reached.lower.held.shown
  obtain ⟨rfl, held⟩ := reached.lower.held.routes_due ready run
  obtain ⟨link, ip, calls, adds, after⟩ := reached.configured run rfl rfl rfl held
  obtain ⟨own, -, linkIs⟩ := adds.only_time ready fits given
  obtain ⟨linkRead, ipRead, _, _, _, tcpRead, _, udpRead, _⟩ := configurationSeen_reads (p := p) link ip
  have clock := (routes_due_clock ((ite_eq_left pending).trans ran)).1
  exact ⟨link, ip, run, calls, adds, {
    changed := fun _ => pending
    addressing := congrArg (·.cx.addressing) run.returned
    noIpSetting := by rw [ipRead]; exact adds.noIpSetting
    linkNormal := by rw [linkRead]; exact linkIs ▸ linkEvNormal_map_normal own
    commitOfRoutes := by
      intro ch he
      rw [ipRead] at he
      exact ⟨pending, before, m, next, reached, ran, rfl, clock.symm, adds.commit_eq he⟩
    noUserCall := by rw [tcpRead]; exact fun _ h => nomatch h
    noSend := by rw [udpRead]; rfl
    udpCrossed := ⟨[], by rw [udpRead]; exact .nil⟩
    noUdpCall := by rw [udpRead]; exact fun _ h => nomatch h
    heard := (PublicUnheard.of_none tcpRead udpRead).marked (.refl _) }, after⟩

/-- A poll that finds the addressing changed configures the stack with it, with no device call. -/
theorem public_routes_law (p : PublicProfile) : PublicRoutesLaw p := by
  intro before next pending ran m reached
  obtain ⟨link, ip, run, -, adds, quiet, after⟩ := reached.routes_configured pending ran
  obtain ⟨device, read, over, frames⟩ := configurationSeen_quiet (p := p) link ip
  obtain ⟨_, _, _, _, tcpStep, tcpRead, _, udpRead, _⟩ := configurationSeen_reads (p := p) link ip
  have clock := (routes_due_clock ((ite_eq_left pending).trans ran)).1
  have stamps := reached.lower.settings_stamped after.lower rfl rfl rfl adds.settingAt adds.requestsPutOff adds.ipTime
  refine ⟨_, configurationSeen link ip, m.configured_follows _ _ link ip (owed := ⟨next.stack.ip⟩), ⟨device, rfl⟩, frames,
    (fun _ here => by simp [configurationSeen] at here), (fun _ here => by rw [read] at here; cases here),
    (fun _ here => by rw [over] at here; cases here),
    (stack_configure_unbounded run.native).2, quiet.kept tcpStep tcpRead udpRead rfl rfl,
      ⟨clock, rfl, stamps.1, stamps.2, .refl _ _⟩, after, ?_⟩
  have none_ := ipOwed_quiet (es := ip) (more := []) reached.lower.lower.ip (by rw [List.append_nil]; exact after.lower.lower.ip) rfl
  refine ⟨⟨?_, .same rfl⟩, rfl, .settings adds.settingAt rfl⟩
  change ipOwedOutputs (m.ipLog ++ ip) = _
  rw [ipOwedOutputs_append, none_, List.append_nil]

#print axioms PublicReached.routes_configured
#print axioms public_routes_law

end StackGlue.Poll
