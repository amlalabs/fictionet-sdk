import StackProofs.Effect.Sockets.TcpConnect
import StackProofs.Top.Glue.PollNetStartInterface
import StackProofs.Effect.Iface.Addresses
import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Top.Accept.SettingsTold
import StackProofs.Top.Glue.PollPublicSetsStack
import StackProofs.Top.Glue.PollAppliesSettings
import StackProofs.Top.Glue.PollNativeGivenSetters
import StackProofs.Top.Glue.PollNetTraceStart
import StackProofs.Top.Glue.PollPublicClockContextObservationsInstalled

/-! # The program knows when routes wait for a poll

The interface marks the routes that `set_routes` gave until a poll or `set_ip_addrs` applies them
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
theorem PublicCall.changed_after {before after : p.State} {m : PublicModel p} (call : PublicCall p before after)
    (reached : PublicReached p before m) :
    after.ifaceState.changed = match shownBy call with
      | .poll .. | .pollEgress .. | .pollOne .. | .maintenance .. | .addresses _ true => false
      | .routes _ true => after.ifaceState.changed
      | _ => before.ifaceState.changed := by
  have sets := call.sets_stack
  cases call
  case poll ran => exact (public_poll_route_commit_and_keep ran).2.1
  case pollEgress ran => exact public_poll_egress_applies ran
  case pollIngressSingle ran => exact public_poll_ingress_single_applies ran
  case pollMaintenance ran => exact public_poll_maintenance_applies ran
  case pollAt ran => exact congrArg (·.changed) (StackEffect.poll_at_keeps_iface ran)
  case pollDelay ran => exact congrArg (·.changed) (StackEffect.poll_delay_keeps_iface ran)
  case setIpAddrs answer next _ ran =>
    change next.changed = _
    rcases set_ip_addrs_made (StackEffect.set_ip_addrs_ran ran).1 with ⟨-, rfl, same⟩ | ⟨_, _, _, _, _, _, mid, -, -, -, -, taken, same⟩
    · exact congrArg (·.changed) same
    rcases taken with ⟨⟨clear, -⟩, rfl, rfl⟩ | ⟨-, set⟩
    · exact (congrArg (·.changed) same).trans clear
    subst same
    cases answer with
    | false => exact congrArg (·.changed) (public_configure_refused set)
    | true =>
      obtain ⟨bounds, _, owed⟩ := ipNativeUnifiedRel_commitReadback reached.lower.lower.ip
      exact congrArg (·.changed) (iface_configure_accepted_readback bounds owed set).2.1
  case setAnyIp ran => exact congrArg (·.changed) (StackEffect.set_any_ip_ran ran).2.1
  case setRoutes answer next ran =>
    change next.changed = _
    rcases StackEffect.iface_set_routes_made ran with ⟨rfl, -, same⟩ | ⟨rfl, -⟩
    · exact congrArg (·.changed) same
    · rfl
  case connect ran => exact congrArg (·.changed) (StackEffect.tcpSockets_connect_frame ran)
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
theorem ChangedHeld.step {before after : p.State} {m : PublicModel p} {call : PublicCall p before after} {o : Offsets}
    {s : Settings} {r r' more : Records} {g told : Program} {step : Step} {tcpNow : Nat}
    (held : ChangedHeld before.ifaceState g) (reached : PublicReached p before m) (shown : StepOf call step)
    (tells : Tells o s r more g told step) : ChangedHeld after.ifaceState (told.after o s step r' more tcpNow) := by
  have mark := PublicCall.changed_after call reached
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
