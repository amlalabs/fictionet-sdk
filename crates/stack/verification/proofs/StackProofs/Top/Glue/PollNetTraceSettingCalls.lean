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
import LinkLayer.Top.Form.Setters.StationAddress

/-! # The step a settings call made, read off its run

`PublicCall.SettingOf call model next seen` names, for a settings call, the model after it and what it
showed, each as a function of the call's arguments, its answer and the native states before and after.

STATED FOR: `joinGroup4`, `joinGroup6`, `leaveGroup4`, `leaveGroup6` (one event of IP's log
each), `setReassemblyTimeout` (one event of IP's log, the call IP heard from above, and its refusal when
the answer is no) and `setHardwareAddr` (one event of Link's log when the call is on Ethernet with an
address that is neither zero nor a group; nothing in every other case). The model after holds the IP
layer the call left (`owed`).

`learnNeighbour4` (the pair in Link's log, or nothing where the call changed no row; on Ethernet time passes in
Link's log first), `syncSockets` (`SocketsTold`: nothing when the sockets hold the stack's generation, else what one slow sync logs,
`SlowSyncRun`, with nothing past UDP's sides, `UdpSilentLog`), `setAnyIp` (one event of IP's log, then `SocketsTold`) and `setIpAddrs` (`AddressesGiven`: a refused list or a refused configuration logs nothing; an accepted one logs IP's
one commit and, in Link's log, one event for each call the native loops made on Link, `ConfigurationAdds`; then
`SocketsTold` unless it was refused).

NOT FIXED: which ARP entries are dropped as time passes in Link's log (`learnNeighbour4` and `setIpAddrs` on
Ethernet), what Link's rules say an IPv6 request leaves (`setIpAddrs`), and, of a slow sync (`setIpAddrs`, `setAnyIp`, `syncSockets`), which sources
UDP checks and the model after it, but for the logs of Link, IP and TCP. So the step is one
(`SettingOf.unique`) for the other six only (`oneSetting`).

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

/-- Taking a list of addresses, before the sockets hear of it. -/
def AddressesGiven (before : p.Iface) (cidrs : Slice fictionet_core.addresses.Cidr) (answer : Bool) (next : p.Iface)
    (m n : PublicModel p) (seen : List (PublicObservation p)) : Prop :=
  (RefusedList before cidrs ∧ answer = false ∧ n = m ∧ seen = []) ∨
  ∃ addrs v4 n4 v6 n6 routing, fictionet_layer_ip.given.GivenAddrs.of cidrs = ok (some addrs) ∧
    fictionet_layer_ip.given.GivenAddrs.split addrs = ok (v4, n4, v6, n6) ∧
    (n4.val ≤ 4 ∧ n6.val ≤ 4 ∧ (0 < n6.val → 1280 ≤ before.stack.link.device_mtu.val)) ∧
    fictionet_layer_ip.given.GivenRoutes.routing before.cx.given_routes addrs = ok routing ∧
    ((InterfaceHolds before { v4, n4, v6, n6, routing } ∧ answer = true ∧ n = m ∧ seen = []) ∨
      (¬ InterfaceHolds before { v4, n4, v6, n6, routing } ∧ ∃ link ip,
        ConfigurationAdds m.base.linkCfg m.linkLog (m.linkRules.clock m.linkLog before.stack.last_now) before.stack
          next.stack { v4, n4, v6, n6, routing } answer link ip ∧
        n = m.configured (if answer then { v4, n4, v6, n6, routing } else m.applied)
          (if answer then linkCallClock before.stack else m.linkTarget) link ip ⟨next.stack.ip⟩ ∧
        seen = configurationSeen link ip))

/-- `sync_sockets` from the sockets of `before`, with the interface's stack at `stack`: nothing when they hold its
generation, else one slow sync. -/
def SocketsTold (stack : Stack p.R p.MB) (before : p.State) (m n : PublicModel p) (seen : List (PublicObservation p)) : Prop :=
  (facade.needs_config_sync before.sockets.config_gen stack.config_gen = ok false ∧ n = m ∧ seen = []) ∨
  (facade.needs_config_sync before.sockets.config_gen stack.config_gen = ok true ∧ SettingsCopied stack before m n seen)

/-- The model after a settings call and what the call showed. -/
def PublicCall.SettingOf {before after : p.State} :
    PublicCall p before after → PublicModel p → PublicModel p → List (PublicObservation p) → Prop
  | .setAnyIp on next _ _, m, n, seen => ∃ k given told,
    ipSettingStep m (.evolved (.setting (.anyIp on (anyIpReadingOf before.ifaceState.stack)))) next.stack.ip k given ∧
      SocketsTold next.stack before k n told ∧ seen = given ++ told
  | .joinGroup4 group answer next _, m, n, seen =>
    ipSettingStep m (.evolved (.setting (.group (groupCallOf (.join4 group) before.ifaceState.stack next.stack answer))))
      next.stack.ip n seen
  | .joinGroup6 group answer next _, m, n, seen =>
    ipSettingStep m (.evolved (.setting (.group (groupCallOf (.join6 group) before.ifaceState.stack next.stack answer))))
      next.stack.ip n seen
  | .leaveGroup4 group answer next _, m, n, seen =>
    ipSettingStep m (.evolved (.setting (.group (groupCallOf (.leave4 group) before.ifaceState.stack next.stack answer))))
      next.stack.ip n seen
  | .leaveGroup6 group answer next _, m, n, seen =>
    ipSettingStep m (.evolved (.setting (.group (groupCallOf (.leave6 group) before.ifaceState.stack next.stack answer))))
      next.stack.ip n seen
  | .setReassemblyTimeout timeout answer next _, m, n, seen =>
    n = m.lowerWent m.applied m.linkTarget [] [] [.evolved (.setting (.timeout (StackEffect.millis timeout) answer))]
        (timeoutCalls (StackEffect.millis timeout) answer) ⟨next.stack.ip⟩ ∧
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
    ∃ events, LearnShownWithForget before.ifaceState.stack.link.medium before.ifaceState.stack next.stack address link events ∧
      n = { m with
        linkTarget := linkCallClock before.ifaceState.stack, linkLog := m.linkLog ++ events, owed := ⟨next.stack.ip⟩ } ∧
      seen = events.map .linkStep
  | .setIpAddrs cidrs answer next _ _, m, n, seen => ∃ k given told,
    AddressesGiven before.ifaceState cidrs answer next m k given ∧
      ((answer = false ∧ n = k ∧ told = []) ∨ (answer = true ∧ SocketsTold next.stack before k n told)) ∧
      seen = given ++ told
  | .syncSockets _ _, m, n, seen => SocketsTold before.ifaceState.stack before m n seen
  | _, _, _, _ => False

/-- The settings calls whose step is one. -/
def PublicCall.oneSetting {before after : p.State} : PublicCall p before after → Bool
  | .learnNeighbour4 .. | .setIpAddrs .. | .setAnyIp .. | .syncSockets .. => false
  | _ => true

variable {before after : p.State} {call : PublicCall p before after} {m a b : PublicModel p}
  {seen seen' : List (PublicObservation p)}

/-- The step of such a settings call is one. -/
theorem PublicCall.SettingOf.unique (one : call.oneSetting = true) (x : call.SettingOf m a seen)
    (y : call.SettingOf m b seen') : seen = seen' ∧ a = b := by
  cases call with
  | learnNeighbour4 | setIpAddrs | setAnyIp | syncSockets => exact nomatch one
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

/-- Such a step is quiet: it leaves TCP's log, and shows nothing of TCP and nothing past UDP's sides. -/
structure SettingQuiet (m n : PublicModel p) (seen : List (PublicObservation p)) : Prop where
  tcpLog : n.tcpLog = m.tcpLog
  tcpSteps : PublicObservation.tcpSteps seen = []
  tcps : PublicObservation.tcps seen = []
  udpSilent : UdpSilentLog (PublicObservation.udps seen)

theorem SettingQuiet.of_nothing (tcpLog : a.tcpLog = m.tcpLog) (tcpSteps : PublicObservation.tcpSteps seen = [])
    (tcps : PublicObservation.tcps seen = []) (udps : PublicObservation.udps seen = []) : SettingQuiet m a seen :=
  ⟨tcpLog, tcpSteps, tcps, by rw [udps]; exact ⟨rfl, rfl, fun _ => .nil⟩⟩

private theorem UdpSilentLog.append {log more : PublicUdpLog} (first : UdpSilentLog log) (later : UdpSilentLog more) :
    UdpSilentLog (log ++ more) where
  sends := by rw [PublicUdpLog.sends_append, first.sends, later.sends]; rfl
  model := by rw [PublicUdpLog.model_append, first.model, later.model]; rfl
  crossed old := (first.crossed old).append (later.crossed _)

theorem SettingQuiet.none : SettingQuiet m m [] := .of_nothing rfl rfl rfl rfl

theorem SettingQuiet.trans (first : SettingQuiet m a seen) (later : SettingQuiet a b seen') :
    SettingQuiet m b (seen ++ seen') where
  tcpLog := later.tcpLog.trans first.tcpLog
  tcpSteps := by rw [PublicObservation.tcpSteps, List.filterMap_append]; exact List.append_eq_nil_iff.mpr ⟨first.tcpSteps, later.tcpSteps⟩
  tcps := by rw [PublicObservation.tcps, List.filterMap_append]; exact List.append_eq_nil_iff.mpr ⟨first.tcps, later.tcps⟩
  udpSilent := by rw [PublicObservation.udps_append]; exact first.udpSilent.append later.udpSilent

theorem AddressesGiven.quiet {before next : p.Iface} {cidrs : Slice fictionet_core.addresses.Cidr} {answer : Bool}
    (given : AddressesGiven before cidrs answer next m a seen) : SettingQuiet m a seen := by
  rcases given with ⟨_, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, ⟨_, _, rfl, rfl⟩ | ⟨_, link, ip, _, rfl, rfl⟩⟩
  · exact .none
  · exact .none
  · obtain ⟨_, _, _, _, tcpSteps, tcps, _, udps, _⟩ := configurationSeen_reads (p := p) link ip
    exact .of_nothing rfl tcpSteps tcps udps

theorem SocketsTold.quiet {stack : Stack p.R p.MB} {before : p.State} (told : SocketsTold stack before m a seen) :
    SettingQuiet m a seen ∧ PublicObservation.linkSteps seen = [] ∧ PublicObservation.ipSteps seen = [] := by
  rcases told with ⟨_, rfl, rfl⟩ | ⟨_, tcpLog, link, ip, tcpSteps, tcps, _, silent⟩
  · exact ⟨.none, rfl, rfl⟩
  · exact ⟨⟨tcpLog, tcpSteps, tcps, silent⟩, link, ip⟩

/-- Link and IP log what taking the list of `setIpAddrs` logs, and nothing when the sockets hear of it. -/
theorem PublicCall.SettingOf.addresses {cidrs : Slice fictionet_core.addresses.Cidr} {answer : Bool} {next : p.Iface}
    {told : p.Sockets} {ran} (named : (PublicCall.setIpAddrs (before := before) cidrs answer next told ran).SettingOf m a seen) :
    ∃ k given, AddressesGiven before.ifaceState cidrs answer next m k given ∧
      PublicObservation.linkSteps seen = PublicObservation.linkSteps given ∧
      PublicObservation.ipSteps seen = PublicObservation.ipSteps given := by
  obtain ⟨k, given, _, gave, ⟨-, -, rfl⟩ | ⟨-, heard⟩, rfl⟩ := named
  · exact ⟨k, given, gave, by simp, by simp⟩
  · exact ⟨k, given, gave, by simp [heard.quiet.2.1], by simp [heard.quiet.2.2]⟩

/-- A settings call is quiet. -/
theorem PublicCall.SettingOf.quiet (named : call.SettingOf m a seen) : SettingQuiet m a seen := by
  have configured {owed} (link ip) :
      SettingQuiet m (m.configured m.applied m.linkTarget link ip owed) (configurationSeen link ip) :=
    let ⟨_, _, _, _, tcpSteps, tcps, _, udps, _⟩ := configurationSeen_reads (p := p) link ip
    .of_nothing rfl tcpSteps tcps udps
  cases call with
  | setHardwareAddr => rcases named with ⟨_, _, _, _, _, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> exact .of_nothing rfl rfl rfl rfl
  | learnNeighbour4 =>
    obtain ⟨_, _, rfl, rfl⟩ := named
    refine .of_nothing rfl ?_ ?_ ?_ <;>
      simp [PublicObservation.tcpSteps, PublicObservation.tcps, PublicObservation.udps, List.filterMap_map]
  | setReassemblyTimeout =>
    obtain ⟨rfl, rfl⟩ := named
    refine .of_nothing rfl ?_ ?_ ?_ <;>
      simp [lowerSeen, PublicObservation.tcpSteps, PublicObservation.tcps, PublicObservation.udps, List.filterMap_map]
  | setIpAddrs =>
    obtain ⟨_, _, _, given, ⟨_, rfl, rfl⟩ | ⟨_, told⟩, rfl⟩ := named
    · exact given.quiet.trans .none
    · exact given.quiet.trans told.quiet.1
  | syncSockets => exact (SocketsTold.quiet named).1
  | setAnyIp =>
    obtain ⟨_, _, _, ⟨rfl, rfl⟩, told, rfl⟩ := named
    exact (configured _ _).trans told.quiet.1
  | joinGroup4 | joinGroup6 | leaveGroup4 | leaveGroup6 => obtain ⟨rfl, rfl⟩ := named; exact configured _ _
  | _ => exact named.elim

#print axioms PublicCall.SettingOf.unique

end StackGlue.Poll
