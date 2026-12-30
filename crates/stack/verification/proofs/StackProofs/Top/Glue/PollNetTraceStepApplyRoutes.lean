import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Top.Glue.PollNetTraceSocketsTold
import StackProofs.Top.Glue.PollPublicPollJoinRoutesLaw

/-! # The routes that wait are put in force by a call -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `applyRoutes` makes the one configuration a poll would make first, and then the sockets hear of it. -/
theorem PublicCall.applyRoutes_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model) {next : p.Iface} {told : p.Sockets} (waits : before.ifaceState.changed = true)
    (ran : iface.InterfaceOf.apply_routes p.link.mem p.ip.mem p.tcp p.udp before.ifaceState before.sockets = ok (next, told)) :
    (PublicCall.applyRoutes (p := p) (before := before) next told waits ran : PublicCall p before
      ((before.withIface next).withSockets told)).StepsSaw model := by
  obtain ⟨due, syncs⟩ := StackEffect.apply_routes_ran waits ran
  obtain ⟨link, ip, -, calls, adds, quiet, there⟩ := reached.routes_configured waits due
  obtain ⟨device, read, over, frames⟩ := configurationSeen_quiet (p := p) link ip
  have follows := model.configured_follows before.ifaceState.cx.addressing (linkCallClock before.ifaceState.stack) link ip
    (owed := ⟨next.stack.ip⟩)
  have valid : PublicStepValid p before (· = []) (PublicCall.applyRoutes next told waits ran).IpSteps model _ _ := {
    follows, device, frames
    ipSteps := ⟨[⟨⟨.own, [_]⟩, model, model⟩], rfl,
      .own follows (.settings adds.settingAt rfl) calls rfl (.same rfl) rfl List.prefix_rfl (configurationSeen_reads link ip).2.2.1
        (.more rfl adds.silent)⟩
    bypass := fun _ here => by simp [configurationSeen] at here
    read := fun _ here => by rw [read] at here; cases here
    overLimit := fun _ here => by rw [over] at here; cases here }
  obtain ⟨_, _, heard, still, last⟩ := there.sockets_told syncs
  exact .setting (valid.then_still still fun _ _ one none_ => by rw [none_, List.append_nil]; exact one) last
    ⟨_, _, _, ⟨link, ip, adds, rfl, rfl, quiet⟩, heard, rfl⟩

#print axioms PublicCall.applyRoutes_steps

end StackGlue.Poll
