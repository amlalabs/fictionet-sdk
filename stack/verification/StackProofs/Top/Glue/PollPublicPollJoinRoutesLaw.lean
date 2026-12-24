import StackProofs.Top.Glue.PollPublicClockContextObservationsTcpPollWhole
import StackProofs.Top.Glue.PollPublicPollJoinIpOwed
import StackProofs.Top.Glue.PollPublicPollJoinRoutesCall
import StackProofs.Top.Glue.PollPublicPollJoinSteps
import StackProofs.Top.Glue.PollNetTraceStepSetIpAddrsShows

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
  obtain ⟨target, link, ip, owed, -, lower, linkQuiet, whenFalse, whenTrue⟩ :=
    reached.lower.configured_exact run
  obtain ⟨device, read, over, frames⟩ := configurationSeen_quiet (p := p) link ip
  obtain ⟨linkRead, ipRead, _, _, _, _, _, udpRead, _⟩ := configurationSeen_reads (p := p) link ip
  have joined := lower.joined reached.crossed.lower.linked
  have after : PublicReached p (before.withIface next)
      (m.configured (if accepted then before.ifaceState.cx.addressing else m.applied) target link ip owed) :=
    { lower, tcp := reached.tcp
      udp := ⟨reached.udp.carrier, reached.udp.aligned, reached.udp.ledger, reached.udp.rooms⟩
      crossed := { lower := joined, ip := joined.upper, tcp := reached.crossed.tcp, udp := reached.crossed.udp
                   upper := reached.crossed.upper }
      synced := reached.synced }
  have quiet : PublicPollQuiet before (before.withIface next) (configurationSeen link ip) := {
    changed := fun _ => pending
    addressing := by
      show next.cx.addressing = before.ifaceState.cx.addressing
      refine (congrArg (fun i : p.Iface => i.cx.addressing) run.returned).trans ?_
      cases accepted <;> rfl
    noIpSetting := by
      rw [ipRead]
      cases accepted with
      | false =>
        rw [(whenFalse rfl).2]
        intro _ h; cases h
      | true =>
        rw [whenTrue rfl]
        intro e he ev h
        obtain rfl := List.mem_singleton.mp he
        cases h
    linkQuiet := by rw [linkRead]; exact linkQuiet
    whenUnchanged := fun h => by rw [pending] at h; cases h
    commitOfRoutes := by
      intro ch he
      rw [ipRead] at he
      cases accepted with
      | false =>
        rw [(whenFalse rfl).2] at he
        cases he
      | true =>
        rw [whenTrue rfl] at he
        obtain rfl := IpEvolvedEv.commit.inj (IpNativeRoutedEv.evolved.inj (List.mem_singleton.mp he))
        exact ⟨pending, before.ifaceState, next, ran, rfl, rfl⟩
    udpCrossed := ⟨[], by rw [udpRead]; exact .nil⟩ }
  refine ⟨_, configurationSeen link ip, m.configured_follows _ target link ip (owed := owed), ⟨device, rfl⟩, frames,
    (fun _ here => by simp [configurationSeen] at here), (fun _ here => by rw [read] at here; cases here),
    (fun _ here => by rw [over] at here; cases here),
    (stack_configure_unbounded run.native).2, quiet, .same (routes_due_clock (by simp only [pending, ↓reduceIte];
      exact ran)).1 rfl, after, ?_⟩
  have none_ := ipOwed_quiet (es := ip) (more := []) reached.lower.lower.ip (by rw [List.append_nil]; exact after.lower.lower.ip) rfl
  refine ⟨?_, rfl⟩
  change ipOwedOutputs (m.ipLog ++ ip) = _
  rw [ipOwedOutputs_append, none_, List.append_nil]

#print axioms public_routes_law

end StackGlue.Poll
