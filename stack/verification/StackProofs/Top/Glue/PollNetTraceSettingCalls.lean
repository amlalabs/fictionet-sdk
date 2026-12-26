import StackProofs.Acceptance.PublicCall
import StackProofs.Top.Glue.PollPublicSlowSyncLogged
import StackProofs.Top.Glue.PollPublicPollJoinRoutesReached
import StackProofs.Top.Glue.PollPublicPollJoinStackQuiet
import StackProofs.Top.Glue.PollNativeUnifiedIpTimeoutSet
import StackProofs.Top.Glue.PollEntryIpSettingNative
import StackProofs.Top.Glue.PollNativeGivenSetters
import StackProofs.Top.Glue.PollNetTraceCrossing
import StackProofs.Top.Glue.PollPublicLearnNeighbourStage
import StackProofs.Top.Glue.PollPublicPollJoinRoutesExact
import StackProofs.Top.Glue.PollPublicSlowSyncLogged
import LinkLayer.Top.Form.Setters.StationAddress

/-! # The step a settings call made, read off its run

`PublicCall.SettingOf call model next seen` names, for a settings call, the model after it and what it
showed, each as a function of the call's arguments, its answer and the native states before and after.

STATED FOR: `setAnyIp`, `joinGroup4`, `joinGroup6`, `leaveGroup4`, `leaveGroup6` (one event of IP's log
each), `setReassemblyTimeout` (one event of IP's log, the call IP heard from above, and its refusal when
the answer is no) and `setHardwareAddr` (one event of Link's log when the call is on Ethernet with an
address that is neither zero nor a group; nothing in every other case). The model after holds the IP
layer the call left (`owed`).

`learnNeighbour4` (the pair in Link's log, or nothing where the call changed no row; on Ethernet time passes in
Link's log first), `setIpAddrs` (a refused list or a refused configuration logs nothing; an accepted one logs IP's
one commit and, in Link's log, one event for each call the native loops made on Link, `ConfigurationAdds`) and
`syncSockets` (nothing when the sockets hold the stack's generation, else what one slow sync logs, `SlowSyncRun`, with
nothing past UDP's sides, `UdpSilentLog`).

NOT FIXED: which ARP entries are dropped as time passes in Link's log (`learnNeighbour4` and `setIpAddrs` on
Ethernet), what Link's rules say an IPv6 request leaves (`setIpAddrs`), and, of a slow sync, which sources
UDP checks and the model after it, but for the logs of Link, IP and TCP. So the step is one
(`SettingOf.unique`) for the other seven only (`oneSetting`).

For every call not named above it is `False`. -/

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

/-- The step from `before` in which UDP alone took the settings of `stack`, with nothing past its sides. -/
abbrev SettingsCopied (stack : Stack p.R p.MB) (before : p.State) (m n : PublicModel p) (seen : List (PublicObservation p)) : Prop :=
  n.tcpLog = m.tcpLog ∧ PublicObservation.linkSteps seen = [] ∧ PublicObservation.ipSteps seen = [] ∧
  PublicObservation.tcpSteps seen = [] ∧ PublicObservation.tcps seen = [] ∧
  SlowSyncRun stack before.sockets.udp.udp.size4_max before.sockets.udp.udp.size6_max
    (PublicObservation.udpSteps seen) ∧
  UdpSilentLog (PublicObservation.udps seen)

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
  | .learnNeighbour4 address link next _ _, m, n, seen =>
    ∃ events, LearnShownWithForget before.ifaceState.stack.link.medium before.ifaceState.stack next address link events ∧
      n = { m with
        linkTarget := linkCallClock before.ifaceState.stack, linkLog := m.linkLog ++ events, owed := ⟨next.ip⟩ } ∧
      seen = events.map .linkStep
  | .setIpAddrs cidrs answer next _, m, n, seen =>
    (RefusedList before.ifaceState cidrs ∧ answer = false ∧ n = m ∧ seen = []) ∨
    ∃ addrs v4 n4 v6 n6 routing, fictionet_layer_ip.given.GivenAddrs.of cidrs = ok (some addrs) ∧
      fictionet_layer_ip.given.GivenAddrs.split addrs = ok (v4, n4, v6, n6) ∧
      (n4.val ≤ 4 ∧ n6.val ≤ 4 ∧ (0 < n6.val → 1280 ≤ before.ifaceState.stack.link.device_mtu.val)) ∧
      fictionet_layer_ip.given.GivenRoutes.routing before.ifaceState.cx.given_routes addrs = ok routing ∧
      ((InterfaceHolds before.ifaceState { v4, n4, v6, n6, routing } ∧ answer = true ∧ n = m ∧ seen = []) ∨
        (¬ InterfaceHolds before.ifaceState { v4, n4, v6, n6, routing } ∧ ∃ link ip,
          ConfigurationAdds (m.linkRules.clock m.linkLog before.ifaceState.stack.last_now) before.ifaceState.stack
            next.stack { v4, n4, v6, n6, routing } answer link ip ∧
          n = m.configured (if answer then { v4, n4, v6, n6, routing } else m.applied)
            (if answer then linkCallClock before.ifaceState.stack else m.linkTarget) link ip ⟨next.stack.ip⟩ ∧
          seen = configurationSeen link ip))
  | .syncSockets _ _, m, n, seen =>
    (facade.needs_config_sync before.sockets.config_gen before.ifaceState.stack.config_gen = ok false ∧
      n = m ∧ seen = []) ∨
    (facade.needs_config_sync before.sockets.config_gen before.ifaceState.stack.config_gen = ok true ∧
      SettingsCopied before.ifaceState.stack before m n seen)
  | _, _, _, _ => False

/-- The settings calls whose step is one. -/
def PublicCall.oneSetting {before after : p.State} : PublicCall p before after → Bool
  | .learnNeighbour4 .. | .setIpAddrs .. | .syncSockets .. => false
  | _ => true

variable {before after : p.State} {call : PublicCall p before after} {m a b : PublicModel p}
  {seen seen' : List (PublicObservation p)}

/-- The step of such a settings call is one. -/
theorem PublicCall.SettingOf.unique (one : call.oneSetting = true) (x : call.SettingOf m a seen)
    (y : call.SettingOf m b seen') : seen = seen' ∧ a = b := by
  cases call with
  | learnNeighbour4 | setIpAddrs | syncSockets => exact nomatch one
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
  cases call with
  | setHardwareAddr => rcases named with ⟨_, _, _, _, _, rfl, _⟩ | ⟨_, rfl, _⟩ <;> rfl
  | learnNeighbour4 => obtain ⟨_, _, rfl, _⟩ := named; rfl
  | setIpAddrs =>
    rcases named with ⟨_, _, rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, ⟨_, _, rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩⟩ <;> rfl
  | syncSockets =>
    rcases named with ⟨_, rfl, _⟩ | ⟨_, same, _⟩
    · rfl
    · exact same
  | _ => first | exact named.elim | (obtain ⟨rfl, _⟩ := named; rfl)

/-- UDP took no datagram in it, and nothing passed its sides. All but a slow sync log nothing there. -/
theorem PublicCall.SettingOf.udpSilent (named : call.SettingOf m a seen) :
    UdpSilentLog (PublicObservation.udps seen) := by
  have none_ (nothing : PublicObservation.udps seen = []) : UdpSilentLog (PublicObservation.udps seen) := by
    rw [nothing]; exact ⟨rfl, rfl, fun _ => .nil⟩
  cases call with
  | setHardwareAddr => exact none_ (by rcases named with ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
  | learnNeighbour4 =>
    obtain ⟨_, _, _, rfl⟩ := named
    exact none_ (by simp [PublicObservation.udps, List.filterMap_map])
  | setIpAddrs =>
    rcases named with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩⟩
    · exact none_ rfl
    · exact none_ rfl
    · exact none_ (configurationSeen_reads _ _).2.2.2.2.2.2.2.1
  | syncSockets =>
    rcases named with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, _, silent⟩
    · exact none_ rfl
    · exact silent
  | _ => first
    | exact named.elim
    | (obtain ⟨_, rfl⟩ := named
       first
         | exact none_ (configurationSeen_reads _ _).2.2.2.2.2.2.2.1
         | exact none_ (by simp [lowerSeen, PublicObservation.udps, List.filterMap_map]))

#print axioms PublicCall.SettingOf.unique

end StackGlue.Poll
