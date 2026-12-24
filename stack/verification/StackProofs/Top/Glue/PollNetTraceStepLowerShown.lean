import StackProofs.Top.Glue.PollNetTraceStepQuietCalls
import StackProofs.Top.Glue.PollNetTraceStepSetIpAddrsShows
import StackProofs.Top.Glue.PollNetTraceStepPollQuiet
import StackProofs.Top.Glue.PollNetTraceStepSyncSockets
import StackProofs.Top.Glue.PollNetTraceStepSetAnyIp
import StackProofs.Top.Glue.PollNetTraceStepJoinGroup4
import StackProofs.Top.Glue.PollNetTraceStepJoinGroup6
import StackProofs.Top.Glue.PollNetTraceStepLeaveGroup4
import StackProofs.Top.Glue.PollNetTraceStepLeaveGroup6
import StackProofs.Top.Glue.PollNetTraceStepSetReassemblyTimeout
import StackProofs.Top.Glue.PollNetTraceStepSetHardwareAddr
import StackProofs.Top.Glue.PollNetTraceStepLearnNeighbour4

/-! # What each public call logs at Link and at IP, in one statement

Every public call has a law that says what it added to Link's log and to IP's log: the four polls
(`poll_shows` and the three beside it), `setIpAddrs_shows`, the nine calls that set one thing, and the
fifty-eight that log nothing there (`quiet_shows_no_lower`). `PublicCall.LowerShown` is what those laws
say, call by call, and `PublicCall.lower_shown` is one step of the model for any call from a reached
state that shows it.

The step is the law's: nothing here says that every valid step of the model shows the same. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerState

set_option autoImplicit false

open LinkLayerForm

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- What the law of the call says its step added to Link's log and to IP's log. -/
def PublicCall.LowerShown {before after : p.State} (call : PublicCall p before after)
    (seen : List (PublicObservation p)) : Prop :=
  match call with
  | .poll .. | .pollEgress .. | .pollIngressSingle .. | .pollMaintenance .. => PublicPollQuiet before after seen
  | .setIpAddrs _ answer next _ =>
    (∀ e ∈ PublicObservation.ipSteps seen, ∀ ev, e ≠ .evolved (.setting ev)) ∧
      (∀ e ∈ PublicObservation.linkSteps seen, LinkEvQuiet e) ∧
      (answer = false → PublicObservation.linkSteps seen = [] ∧ PublicObservation.ipSteps seen = []) ∧
      (answer = true →
        PublicObservation.ipSteps seen = [.evolved (.commit (commitOf before.ifaceState.stack next.stack))])
  | .setAnyIp on _ _ => PublicObservation.linkSteps seen = [] ∧
      PublicObservation.ipSteps seen = [.evolved (.setting (.anyIp on (anyIpReadingOf before.ifaceState.stack)))]
  | .joinGroup4 group answer next _ => PublicObservation.linkSteps seen = [] ∧ PublicObservation.ipSteps seen =
      [.evolved (.setting (.group (groupCallOf (.join4 group) before.ifaceState.stack next answer)))]
  | .joinGroup6 group answer next _ => PublicObservation.linkSteps seen = [] ∧ PublicObservation.ipSteps seen =
      [.evolved (.setting (.group (groupCallOf (.join6 group) before.ifaceState.stack next answer)))]
  | .leaveGroup4 group answer next _ => PublicObservation.linkSteps seen = [] ∧ PublicObservation.ipSteps seen =
      [.evolved (.setting (.group (groupCallOf (.leave4 group) before.ifaceState.stack next answer)))]
  | .leaveGroup6 group answer next _ => PublicObservation.linkSteps seen = [] ∧ PublicObservation.ipSteps seen =
      [.evolved (.setting (.group (groupCallOf (.leave6 group) before.ifaceState.stack next answer)))]
  | .setReassemblyTimeout timeout answer _ _ => PublicObservation.linkSteps seen = [] ∧
      PublicObservation.ipSteps seen = [.evolved (.setting (.timeout (StackEffect.millis timeout) answer))]
  | .setHardwareAddr address answer _ _ => PublicObservation.ipSteps seen = [] ∧
      (PublicObservation.linkSteps seen = [] ∨
        ∃ (station : Std.Array U8 6#usize) (valid : LinkEffect.isInvalidEthAddress .Ethernet station = false),
          address = some station ∧ answer = true ∧
          PublicObservation.linkSteps seen = [setAddressEv station (station_individual valid)])
  | .learnNeighbour4 address link next _ _ => PublicObservation.ipSteps seen = [] ∧
      LearnShown before.ifaceState.stack.link.medium before.ifaceState.stack next address link
        (PublicObservation.linkSteps seen)
  | _ => PublicObservation.linkSteps seen = [] ∧ PublicObservation.ipSteps seen = []

/-- The event of a setter of the station address holds the octets given, and the address is the one
Link's rules read of them. -/
theorem setAddressEv_reads (station : Std.Array U8 6#usize)
    (valid : LinkEffect.isInvalidEthAddress .Ethernet station = false) :
    ∃ address, setAddressEv station (station_individual valid) = .directSetAddress address ∧
      address.hw = station.val.map _root_.Link.ofWire ∧ address.mac = _root_.Link.Calls.linkMacOrDefault station :=
  ⟨_, rfl, macOf_toList station,
    (_root_.Link.Calls.linkMacOrDefault_eq_of_individual station (station_individual valid)).symm⟩

/-- **Every public call, from a reached state,** has a step of the model that shows what its law says of
Link's log and of IP's. -/
theorem PublicCall.lower_shown {before after : p.State} (call : PublicCall p before after) {model : PublicModel p}
    (reached : PublicReached p before model) :
    ∃ next seen, call.Valid p model next seen ∧ PublicReached p after next ∧ call.LowerShown seen := by
  cases call with
  | poll _ _ _ ran => exact PublicCall.poll_shows reached ran
  | pollEgress _ _ _ ran => exact PublicCall.pollEgress_shows reached ran
  | pollIngressSingle _ _ _ ran => exact PublicCall.pollIngressSingle_shows reached ran
  | pollMaintenance _ _ _ ran => exact PublicCall.pollMaintenance_shows reached ran
  | setIpAddrs _ _ _ ran => exact PublicCall.setIpAddrs_shows reached ran
  | setAnyIp _ _ ran =>
    obtain ⟨next, valid, there⟩ := PublicCall.setAnyIp_shows reached ran
    exact ⟨next, _, valid, there, (configurationSeen_reads _ _).1, (configurationSeen_reads _ _).2.1⟩
  | joinGroup4 _ _ _ ran =>
    obtain ⟨next, valid, there⟩ := PublicCall.joinGroup4_shows reached ran
    exact ⟨next, _, valid, there, (configurationSeen_reads _ _).1, (configurationSeen_reads _ _).2.1⟩
  | joinGroup6 _ _ _ ran =>
    obtain ⟨next, valid, there⟩ := PublicCall.joinGroup6_shows reached ran
    exact ⟨next, _, valid, there, (configurationSeen_reads _ _).1, (configurationSeen_reads _ _).2.1⟩
  | leaveGroup4 _ _ _ ran =>
    obtain ⟨next, valid, there⟩ := PublicCall.leaveGroup4_shows reached ran
    exact ⟨next, _, valid, there, (configurationSeen_reads _ _).1, (configurationSeen_reads _ _).2.1⟩
  | leaveGroup6 _ _ _ ran =>
    obtain ⟨next, valid, there⟩ := PublicCall.leaveGroup6_shows reached ran
    exact ⟨next, _, valid, there, (configurationSeen_reads _ _).1, (configurationSeen_reads _ _).2.1⟩
  | setReassemblyTimeout _ _ _ ran =>
    obtain ⟨next, valid, there⟩ := PublicCall.setReassemblyTimeout_shows reached ran
    exact ⟨next, _, valid, there,
      by simp [lowerSeen, PublicObservation.linkSteps, List.filterMap_append, List.filterMap_map],
      by simp [lowerSeen, PublicObservation.ipSteps, List.filterMap_append, List.filterMap_map]⟩
  | setHardwareAddr _ _ _ ran =>
    rcases PublicCall.setHardwareAddr_shows reached ran with
      ⟨station, valid, given, -, yes, next, went, there⟩ | ⟨-, -, -, went, there⟩
    · exact ⟨next, _, went, there, rfl, .inr ⟨station, valid, given, yes, rfl⟩⟩
    · exact ⟨model, [], went, there, rfl, .inl rfl⟩
  | learnNeighbour4 _ _ _ _ ran =>
    obtain ⟨next, events, shown, valid, there, -⟩ := PublicCall.learnNeighbour4_shows reached ran
    have link : PublicObservation.linkSteps (events.map (PublicObservation.linkStep (p := p))) = events := by
      unfold PublicObservation.linkSteps
      rw [List.filterMap_map]
      exact List.filterMap_some
    have ip : PublicObservation.ipSteps (events.map (PublicObservation.linkStep (p := p))) = [] := by
      unfold PublicObservation.ipSteps
      rw [List.filterMap_map, List.filterMap_eq_nil_iff]
      exact fun _ _ => rfl
    exact ⟨next, _, valid, there, ip, by rw [link]; exact shown⟩
  | syncSockets _ ran =>
    rcases PublicCall.syncSockets_shows reached ran with
      ⟨-, -, valid, there⟩ | ⟨-, next, seen, valid, link, ip, -, -, there⟩
    · exact ⟨model, [], valid, there, rfl, rfl⟩
    · exact ⟨next, seen, valid, there, link, ip⟩
  | _ => exact PublicCall.quiet_shows_no_lower _ reached trivial

#print axioms PublicCall.lower_shown

end StackGlue.Poll
