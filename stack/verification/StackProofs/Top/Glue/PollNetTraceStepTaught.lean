import StackProofs.Top.Glue.PollNetTraceSteps
import StackProofs.Top.Glue.PollNetTraceStepPollQuiet
import StackProofs.Top.Glue.PollNetTraceStepQuietCalls
import StackProofs.Top.Glue.PollNetTraceStepSetIpAddrsShows

/-! # Each pair a call teaches Link comes after an event with a time

Only `learnNeighbour4` teaches a pair. It moves Link's clock to the stack's first, which logs a tick. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {model : PublicModel p}

/-- The call has a step of the model in which each pair Link is taught comes after an event with a time. -/
def PublicCall.TeachesLate (call : PublicCall p before after) (model : PublicModel p) : Prop :=
  ∃ next seen, call.Valid p model next seen ∧ PublicReached p after next ∧
    TaughtLate model.base.linkCfg (PublicObservation.linkSteps seen)

theorem TaughtLate.of_quiet {cfg : _root_.Link.Calls.Config} {log : List LinkConfigEv}
    (quiet : ∀ e ∈ log, LinkEvQuiet e) : TaughtLate cfg log :=
  .of_none fun _ _ _ there => (quiet _ there).2.1 _ _ _ rfl

theorem LearnShown.taughtLate {R MB : Usize} {s s' : Stack R MB} {medium : fictionet_layer_link.Medium} {address : U32}
    {mac : Std.Array U8 6#usize} {events : List LinkConfigEv} (shown : LearnShown medium s s' address mac events)
    (cfg : _root_.Link.Calls.Config) : TaughtLate cfg events := by
  cases medium with
  | Ip => obtain rfl : events = [] := shown; exact .nil
  | Ethernet =>
    obtain ⟨own, ⟨-, tick⟩, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := shown
    all_goals
      have none_ : ∀ address mac clock, LinkConfigEv.directLearn4 address mac clock ∉ own.map .normal := by simp
    · exact .of_none none_
    · exact .taught none_ ⟨_, List.mem_map_of_mem tick, by intro none_; cases none_⟩ _ _ _

/-- **Every public call.** -/
theorem PublicCall.teaches_late (call : PublicCall p before after) (reached : PublicReached p before model) :
    call.TeachesLate model := by
  have quiet_ {call : PublicCall p before after} (is : call.IsQuietLower) : call.TeachesLate model :=
    let ⟨next, seen, valid, there, quiet⟩ := call.quiet_shows_no_setting_events reached is
    ⟨next, seen, valid, there, TaughtLate.of_quiet quiet.2⟩
  cases call with
  | poll _ _ _ ran =>
    obtain ⟨next, seen, valid, there, quiet⟩ := PublicCall.poll_shows reached ran
    exact ⟨next, seen, valid, there, TaughtLate.of_quiet quiet.linkQuiet⟩
  | pollEgress _ _ _ ran =>
    obtain ⟨next, seen, valid, there, quiet⟩ := PublicCall.pollEgress_shows reached ran
    exact ⟨next, seen, valid, there, TaughtLate.of_quiet quiet.linkQuiet⟩
  | pollIngressSingle _ _ _ ran =>
    obtain ⟨next, seen, valid, there, quiet⟩ := PublicCall.pollIngressSingle_shows reached ran
    exact ⟨next, seen, valid, there, TaughtLate.of_quiet quiet.linkQuiet⟩
  | pollMaintenance _ _ _ ran =>
    obtain ⟨next, seen, valid, there, quiet⟩ := PublicCall.pollMaintenance_shows reached ran
    exact ⟨next, seen, valid, there, TaughtLate.of_quiet quiet.linkQuiet⟩
  | setIpAddrs _ _ _ ran =>
    obtain ⟨next, seen, valid, there, -, quiet, -⟩ := PublicCall.setIpAddrs_shows reached ran
    exact ⟨next, seen, valid, there, TaughtLate.of_quiet quiet⟩
  | syncSockets _ ran =>
    rcases PublicCall.syncSockets_shows reached ran with ⟨-, -, valid, there⟩ | ⟨-, _, _, valid, none_, -, -, -, there⟩
    · exact ⟨_, _, valid, there, .nil⟩
    · exact ⟨_, _, valid, there, none_ ▸ .nil⟩
  | setHardwareAddr _ _ _ ran =>
    rcases PublicCall.setHardwareAddr_shows reached ran with ⟨_, _, -, -, -, _, valid, there⟩ | ⟨-, -, -, valid, there⟩
    · exact ⟨_, _, valid, there, .of_none (by simp [PublicObservation.linkSteps, setAddressEv])⟩
    · exact ⟨_, _, valid, there, .nil⟩
  | learnNeighbour4 _ _ _ _ ran =>
    obtain ⟨_, events, shown, valid, there, -⟩ := PublicCall.learnNeighbour4_shows reached ran
    refine ⟨_, _, valid, there, ?_⟩
    have same : PublicObservation.linkSteps (events.map (PublicObservation.linkStep (p := p))) = events := by
      simp [PublicObservation.linkSteps, List.filterMap_map]
    rw [same]
    exact shown.taughtLate _
  | setAnyIp _ _ ran =>
    obtain ⟨_, valid, there⟩ := PublicCall.setAnyIp_shows reached ran
    exact ⟨_, _, valid, there, (configurationSeen_reads [] _).1 ▸ .nil⟩
  | joinGroup4 _ _ _ ran =>
    obtain ⟨_, valid, there⟩ := PublicCall.joinGroup4_shows reached ran
    exact ⟨_, _, valid, there, (configurationSeen_reads [] _).1 ▸ .nil⟩
  | joinGroup6 _ _ _ ran =>
    obtain ⟨_, valid, there⟩ := PublicCall.joinGroup6_shows reached ran
    exact ⟨_, _, valid, there, (configurationSeen_reads [] _).1 ▸ .nil⟩
  | leaveGroup4 _ _ _ ran =>
    obtain ⟨_, valid, there⟩ := PublicCall.leaveGroup4_shows reached ran
    exact ⟨_, _, valid, there, (configurationSeen_reads [] _).1 ▸ .nil⟩
  | leaveGroup6 _ _ _ ran =>
    obtain ⟨_, valid, there⟩ := PublicCall.leaveGroup6_shows reached ran
    exact ⟨_, _, valid, there, (configurationSeen_reads [] _).1 ▸ .nil⟩
  | setReassemblyTimeout _ _ _ ran =>
    obtain ⟨_, valid, there⟩ := PublicCall.setReassemblyTimeout_shows reached ran
    exact ⟨_, _, valid, there, .of_none (by simp [PublicObservation.linkSteps, lowerSeen, timeoutCalls])⟩
  | _ => exact quiet_ True.intro

#print axioms PublicCall.teaches_late

end StackGlue.Poll
