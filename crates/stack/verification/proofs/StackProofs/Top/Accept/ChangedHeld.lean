import StackProofs.Effect.SocketViewCalls
import StackProofs.Effect.Sockets.TcpConnect
import StackProofs.Top.Glue.PollNetStartInterface
import StackProofs.Effect.Iface.Addresses
import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Top.Accept.SettingsTold
import StackProofs.Top.Glue.PollPublicSetsStack
import StackProofs.Top.Glue.PollAppliesSettings
import StackProofs.Top.Glue.PollNativeGivenSetters
import StackProofs.Top.Glue.PollNetTraceStart
import StackProofs.Top.Glue.PollSetIpAddrsShown
import StackProofs.Top.Glue.PollPublicClockContextObservationsInstalled

/-! # The program knows when routes wait for a poll

The interface marks the routes that `set_routes` gave until a poll, `set_ip_addrs` or `apply_routes` applies them
(`PublicCall.changed_after`). The ledger knows of every such mark, and there is none after a poll that settled
(`ChangedHeld`).

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

/-- **The mark after a public call.** Routes given are the one case it leaves open: they wait for a poll only when they
make another addressing. -/
theorem PublicCall.changed_after {before after : p.State} (call : PublicCall p before after) :
    after.ifaceState.changed = match shownBy call with
      | .poll .. | .pollEgress .. | .pollOne .. | .addresses _ true | .routesApplied => false
      | .routes _ true => after.ifaceState.changed
      | _ => before.ifaceState.changed := by
  have sets := call.sets_stack
  cases call
  case poll ran => exact (public_poll_route_commit_and_keep ran).2.1
  case pollEgress ran => exact public_poll_egress_applies ran
  case pollIngressSingle ran => exact public_poll_ingress_single_applies ran
  case pollAt ran => exact congrArg (·.changed) (StackEffect.poll_at_keeps_iface ran)
  case pollDelay ran => exact congrArg (·.changed) (StackEffect.poll_delay_keeps_iface ran)
  case setIpAddrs answer next _ ran =>
    change next.changed = _
    obtain ⟨_, gives, ⟨rfl, rfl, -⟩ | ⟨rfl, tells⟩⟩ := StackEffect.set_ip_addrs_ran ran
    · rcases set_ip_addrs_made gives with ⟨-, -, same⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, ⟨-, no, -⟩ | ⟨-, set⟩, same⟩
      · exact congrArg (·.changed) same
      · cases no
      · exact congrArg (·.changed) (same.trans (public_configure_refused set))
    · obtain ⟨_, _, -, pull⟩ := tell_ip_addrs_ran tells
      exact (pull_phase_keeps_installed_routes p.tcp p.udp pull).2.2.trans (give_ip_addrs_applies gives)
  case applyRoutes waits ran => exact due_routes_settle ((ite_eq_left waits).trans (StackEffect.apply_routes_ran waits ran).1)
  case setAnyIp ran => exact congrArg (·.changed) (StackEffect.set_any_ip_ran ran).2.1
  case setRoutes answer next ran =>
    change next.changed = _
    rcases StackEffect.iface_set_routes_made ran with ⟨rfl, -, same⟩ | ⟨rfl, -⟩
    · exact congrArg (·.changed) same
    · rfl
  case connect ran => exact congrArg (·.changed) (StackEffect.tcpSockets_connect_frame
    (StackEffect.tcp_view_connect _ ▸ ran))
  all_goals first | rfl | exact congrArg (·.changed) sets

structure ChangedHeld (i : p.Iface) (g : Program) : Prop where
  /-- Routes wait only when the program gave them since the last poll. -/
  waits : i.changed = true → g.routesSet = true
  settled : g.settledAt ≠ none → i.changed = false
  /-- A poll that found nothing to do settled. -/
  idle : g.idle = true → g.settledAt ≠ none

theorem ChangedHeld.start {state : p.State} (start : PublicNetStart p state) {g : Program} (settled : g.settledAt = none)
    (idle : g.idle = false) : ChangedHeld state.ifaceState g := by
  have none_ : state.ifaceState.changed = false := by
    rw [start.iface]; exact (iface_new_initial_facts _ _ _ _ _ _ _ _ _ start.ifaceNew).changedFalse
  exact ⟨by simp [none_], by simp [settled], by simp [idle]⟩

/-- **Every public call keeps it.** -/
theorem ChangedHeld.step {before after : p.State} {call : PublicCall p before after} {o : Offsets}
    {s : Settings} {r r' more : Records} {g told : Program} {step : Step} {tcpNow : Nat}
    (held : ChangedHeld before.ifaceState g) (shown : StepOf call step)
    (tells : TellsOne o s r more g told step) : ChangedHeld after.ifaceState (told.after o s step r' more tcpNow) := by
  have mark := PublicCall.changed_after call
  rw [← shown.said] at mark
  have routes : told.routesSet = g.routesSet := congrArg (·.2.2.2.2.2.2.1) tells.settings
  have settled : told.settledAt = g.settledAt := congrArg (·.2.2.2.2.2.2.2.1) tells.settings
  have idle : told.idle = g.idle := congrArg (·.2.2.2.2.2.2.2.2.1) tells.settings
  obtain ⟨waits, applied, rests⟩ := held
  rw [← routes] at waits
  rw [← settled] at applied rests
  rw [← idle] at rests
  cases said : step.call <;> rw [said] at mark <;>
    constructor <;> simp only [Program.after, said] <;> grind

#print axioms PublicCall.changed_after
#print axioms ChangedHeld.step

end StackAccept
