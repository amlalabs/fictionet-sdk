import StackProofs.Top.Glue.PollNetTraceCall
import StackProofs.Top.Glue.PollPublicPollJoinRoutesReached
import StackProofs.Top.Glue.PollPublicPollJoinStackQuiet
import StackProofs.Top.Glue.PollNativeUnifiedIpTimeoutSet
import StackProofs.Top.Glue.PollEntryIpSettingNative
import LinkLayer.Top.Form.Setters.StationAddress

/-! # The step a settings call made, read off its run

`PublicCall.SettingOf call model next seen` names, for a settings call, the model after it and what it
showed, each as a function of the call's arguments, its answer and the native states before and after.

STATED FOR: `setAnyIp`, `joinGroup4`, `joinGroup6`, `leaveGroup4`, `leaveGroup6` (one event of IP's log
each), `setReassemblyTimeout` (one event of IP's log, the call IP heard from above, and its refusal when
the answer is no) and `setHardwareAddr` (one event of Link's log when the call is on Ethernet with an
address that is neither zero nor a group; nothing in every other case). The model after holds the IP
layer the call left (`owed`).

NOT STATED: `learnNeighbour4`, `syncSockets`, `setIpAddrs`. For every call not named above it is `False`:
nothing is said of them here. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls FictionetSpec.Ip.Host IpLayerTop
open LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- One event of IP's log and nothing else, at the IP layer `ip`. -/
def ipSettingStep (m : PublicModel p) (event : IpNativeRoutedEv) (ip : StackEffect.StackIp p.R p.MB)
    (next : PublicModel p) (seen : List (PublicObservation p)) : Prop :=
  next = m.configured m.applied m.linkTarget [] [event] ⟨ip⟩ ∧ seen = configurationSeen [] [event]

/-- The model after a settings call and what the call showed. -/
def PublicCall.SettingOf {before after : p.State} :
    PublicCall p before after → PublicModel p → PublicModel p → List (PublicObservation p) → Prop
  | .setAnyIp on next _, m, n, seen =>
    ipSettingStep m (.evolved (.setting (.anyIp on (anyIpReadingOf before.ifaceState.stack)))) next.ip n seen
  | .joinGroup4 group answer next _, m, n, seen =>
    ipSettingStep m (.evolved (.setting (.group (groupCallOf (.join4 group) before.ifaceState.stack next answer))))
      next.ip n seen
  | .joinGroup6 group answer next _, m, n, seen =>
    ipSettingStep m (.evolved (.setting (.group (groupCallOf (.join6 group) before.ifaceState.stack next answer))))
      next.ip n seen
  | .leaveGroup4 group answer next _, m, n, seen =>
    ipSettingStep m (.evolved (.setting (.group (groupCallOf (.leave4 group) before.ifaceState.stack next answer))))
      next.ip n seen
  | .leaveGroup6 group answer next _, m, n, seen =>
    ipSettingStep m (.evolved (.setting (.group (groupCallOf (.leave6 group) before.ifaceState.stack next answer))))
      next.ip n seen
  | .setReassemblyTimeout timeout answer next _, m, n, seen =>
    n = m.lowerWent m.applied m.linkTarget [] [] [.evolved (.setting (.timeout (StackEffect.millis timeout) answer))]
        (timeoutCalls (StackEffect.millis timeout) answer) ⟨next.ip⟩ ∧
      seen = lowerSeen p [] [] [.evolved (.setting (.timeout (StackEffect.millis timeout) answer))]
        (timeoutCalls (StackEffect.millis timeout) answer)
  | .setHardwareAddr address answer _ _, m, n, seen =>
    (∃ (station : Std.Array U8 6#usize) (valid : LinkEffect.isInvalidEthAddress .Ethernet station = false),
      address = some station ∧ before.ifaceState.stack.link.medium = .Ethernet ∧ answer = true ∧
      n = { m with linkLog := m.linkLog ++ [setAddressEv station (station_individual valid)] } ∧
      seen = [.linkStep (setAddressEv station (station_individual valid))]) ∨
    ((∀ station, address = some station → before.ifaceState.stack.link.medium = .Ethernet →
        LinkEffect.isInvalidEthAddress .Ethernet station = true) ∧ n = m ∧ seen = [])
  | _, _, _, _ => False

variable {before after : p.State} {call : PublicCall p before after} {m a b : PublicModel p}
  {seen seen' : List (PublicObservation p)}

/-- The step of a settings call is one. -/
theorem PublicCall.SettingOf.unique (x : call.SettingOf m a seen) (y : call.SettingOf m b seen') :
    seen = seen' ∧ a = b := by
  cases call with
  | setHardwareAddr address _ _ _ =>
    rcases x with ⟨station, valid, given, medium, _, rfl, rfl⟩ | ⟨refused, rfl, rfl⟩ <;>
      rcases y with ⟨station', valid', given', medium', _, rfl, rfl⟩ | ⟨refused', rfl, rfl⟩
    · obtain rfl : station = station' := Option.some.inj (given.symm.trans given')
      exact ⟨rfl, rfl⟩
    · exact (Bool.false_ne_true (valid.symm.trans (refused' station given medium))).elim
    · exact (Bool.false_ne_true (valid'.symm.trans (refused station' given' medium'))).elim
    · exact ⟨rfl, rfl⟩
  | _ =>
    first
      | exact x.elim
      | (obtain ⟨rfl, rfl⟩ := x
         obtain ⟨rfl, rfl⟩ := y
         exact ⟨rfl, rfl⟩)

/-- A settings call leaves TCP's log as it was. -/
theorem PublicCall.SettingOf.tcpLog (named : call.SettingOf m a seen) : a.tcpLog = m.tcpLog := by
  cases call <;> first
    | exact named.elim
    | (obtain ⟨rfl, _⟩ := named; rfl)
    | (rcases named with ⟨_, _, _, _, _, rfl, _⟩ | ⟨_, rfl, _⟩ <;> rfl)

/-- UDP logs nothing in it. -/
theorem PublicCall.SettingOf.udps (named : call.SettingOf m a seen) : PublicObservation.udps seen = [] := by
  cases call <;> first
    | exact named.elim
    | (obtain ⟨_, rfl⟩ := named
       first
         | exact (configurationSeen_reads _ _).2.2.2.2.2.2.2.1
         | simp [lowerSeen, PublicObservation.udps, List.filterMap_map])
    | (rcases named with ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)

#print axioms PublicCall.SettingOf.unique

end StackGlue.Poll
