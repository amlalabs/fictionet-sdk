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

/-- A poll that finds the addressing changed configures the stack with it. Accepted or
refused, the model goes on by the events of Link and IP, and no device call is made. -/
theorem public_routes_law (p : PublicProfile) : PublicRoutesLaw p := by
  intro before next pending ran m reached
  obtain ⟨accepted, run⟩ := native_interface_routes_due_of_run ran
  obtain ⟨link, ip, -, adds, after⟩ := reached.configuredNamed run
  obtain ⟨device, read, over, frames⟩ := configurationSeen_quiet (p := p) link ip
  obtain ⟨linkRead, ipRead, _, _, _, tcpRead, _, udpRead, _⟩ := configurationSeen_reads (p := p) link ip
  have quiet : PublicPollQuiet before (before.withIface next) (configurationSeen link ip) m.udp.log.sends := {
    changed := fun _ => pending
    addressing := by
      show next.cx.addressing = before.ifaceState.cx.addressing
      refine (congrArg (fun i : p.Iface => i.cx.addressing) run.returned).trans ?_
      cases accepted <;> rfl
    noIpSetting := by rw [ipRead]; exact adds.noIpSetting
    linkQuiet := by rw [linkRead]; exact adds.linkQuiet
    whenUnchanged := fun h => by rw [pending] at h; cases h
    commitOfRoutes := by
      intro ch he
      rw [ipRead] at he
      cases accepted with
      | false =>
        rw [adds.2] at he
        cases he
      | true =>
        rw [adds.1] at he
        obtain rfl := IpEvolvedEv.commit.inj (IpNativeRoutedEv.evolved.inj (List.mem_singleton.mp he))
        obtain ⟨bounds, _, owed⟩ := ipNativeUnifiedRel_commitReadback reached.lower.lower.ip
        exact ⟨pending, before, m, next, reached, ran, rfl, rfl,
          public_configure_accepted bounds owed run.accepted_configure⟩
    noUserCall := by rw [tcpRead]; exact fun _ h => nomatch h
    noSend := by rw [udpRead]; rfl
    udpCrossed := ⟨[], by rw [udpRead]; exact .nil⟩
    noUdpCall := by rw [udpRead]; exact fun _ h => nomatch h
    heard := (PublicUnheard.of_none tcpRead udpRead).marked (.refl _) }
  have clock := (routes_due_clock (timed := before.ifaceState) (cfg := next)
    (by simp only [pending, ↓reduceIte]; exact ran)).1
  have stamps := reached.lower.settings_stamped after.lower rfl rfl rfl adds.settingAt adds.ipUntimed
  refine ⟨_, configurationSeen link ip, m.configured_follows _ _ link ip (owed := ⟨next.stack.ip⟩), ⟨device, rfl⟩, frames,
    (fun _ here => by simp [configurationSeen] at here), (fun _ here => by rw [read] at here; cases here),
    (fun _ here => by rw [over] at here; cases here),
    (stack_configure_unbounded run.native).2, quiet.kept tcpRead udpRead rfl rfl, ⟨clock, stamps.1, stamps.2, .refl _ _⟩, after, ?_⟩
  have none_ := ipOwed_quiet (es := ip) (more := []) reached.lower.lower.ip (by rw [List.append_nil]; exact after.lower.lower.ip) rfl
  refine ⟨?_, rfl⟩
  change ipOwedOutputs (m.ipLog ++ ip) = _
  rw [ipOwedOutputs_append, none_, List.append_nil]

#print axioms public_routes_law

end StackGlue.Poll
