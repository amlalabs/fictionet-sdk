import StackProofs.Acceptance.OnMemory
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

`applyRoutes` (`RoutesGiven`: IP's one commit and what Link logged of it, as for a list of addresses, then `SocketsTold`),
`learnNeighbour4` (the pair in Link's log, or nothing where the call changed no row; on Ethernet time passes in
Link's log first), `setAnyIp` (one event of IP's log, then `SocketsTold`: nothing when the sockets hold the stack's
generation, else what one slow sync logs, `SlowSyncRun`, with nothing past UDP's sides, `UdpSilentLog`) and `setIpAddrs` of a
list that is refused (`AddressesGiven`, which logs nothing then). `AddressesGiven` also names what a list that is taken
logs before the sockets and IP hear of it: IP's one commit and, in Link's log, one event for each call the native loops
made on Link, `ConfigurationAdds`. What they hear is in PollNetTraceSaw.lean.

NOT FIXED: which ARP entries are dropped as time passes in Link's log (`learnNeighbour4` and a list that is taken, on
Ethernet), what Link's rules say an IPv6 request leaves (a list that is taken), and, of a slow sync (`setAnyIp`), which sources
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
abbrev SettingsCopied (stack : stackOn! p.link p.R p.MB) (before : p.State) (m n : PublicModel p) (seen : List (PublicObservation p)) : Prop :=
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

/-- Putting the routes that wait in force, before the sockets hear of it: the configuration a poll would make first. -/
def RoutesGiven (before : p.State) (next : p.Iface) (m n : PublicModel p) (seen : List (PublicObservation p)) : Prop :=
  ∃ link ip, ConfigurationAdds m.base.linkCfg m.linkLog (m.linkRules.clock m.linkLog before.ifaceState.stack.last_now)
      before.ifaceState.stack next.stack before.ifaceState.cx.addressing true link ip ∧
    n = m.configured before.ifaceState.cx.addressing (linkCallClock before.ifaceState.stack) link ip ⟨next.stack.ip⟩ ∧
    seen = configurationSeen link ip ∧ PublicPollQuiet before (before.withIface next) seen m.udp.log.sends

/-- `sync_sockets` from the sockets of `before`, with the interface's stack at `stack`: nothing when they hold its
generation, else one slow sync. -/
def SocketsTold (stack : stackOn! p.link p.R p.MB) (before : p.State) (m n : PublicModel p) (seen : List (PublicObservation p)) : Prop :=
  (facade.needs_config_sync before.sockets.config_gen stack.config_gen = ok false ∧ n = m ∧ seen = []) ∨
  (facade.needs_config_sync before.sockets.config_gen stack.config_gen = ok true ∧ SettingsCopied stack before m n seen)

/-- The model after a settings call and what the call showed. -/
def PublicCall.SettingOf {before after : p.State} :
    PublicCall p before after → PublicModel p → PublicModel p → List (PublicObservation p) → Prop
  | .applyRoutes next _ _ _, m, n, seen => ∃ k given told,
    RoutesGiven before next m k given ∧ SocketsTold next.stack before k n told ∧ seen = given ++ told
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
  | .setIpAddrs cidrs answer next _ _, m, n, seen =>
    answer = false ∧ AddressesGiven before.ifaceState cidrs answer next m n seen
  | _, _, _, _ => False

/-- The settings calls whose step is one. -/
def PublicCall.oneSetting {before after : p.State} : PublicCall p before after → Bool
  | .learnNeighbour4 .. | .setIpAddrs .. | .applyRoutes .. | .setAnyIp .. => false
  | _ => true

variable {before after : p.State} {call : PublicCall p before after} {m a b : PublicModel p}
  {seen seen' : List (PublicObservation p)}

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

theorem SocketsTold.quiet {stack : stackOn! p.link p.R p.MB} {before : p.State} (told : SocketsTold stack before m a seen) :
    SettingQuiet m a seen ∧ PublicObservation.linkSteps seen = [] ∧ PublicObservation.ipSteps seen = [] := by
  rcases told with ⟨_, rfl, rfl⟩ | ⟨_, tcpLog, link, ip, tcpSteps, tcps, _, silent⟩
  · exact ⟨.none, rfl, rfl⟩
  · exact ⟨⟨tcpLog, tcpSteps, tcps, silent⟩, link, ip⟩

/-- A settings call is quiet. -/
theorem PublicCall.SettingOf.quiet (named : call.SettingOf m a seen) : SettingQuiet m a seen := by
  have configured {applied target owed} (link ip) :
      SettingQuiet m (m.configured applied target link ip owed) (configurationSeen link ip) :=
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
  | setIpAddrs => exact named.2.quiet
  | applyRoutes =>
    obtain ⟨_, _, _, ⟨_, _, -, rfl, rfl, -⟩, told, rfl⟩ := named
    exact (configured _ _).trans told.quiet.1
  | setAnyIp =>
    obtain ⟨_, _, _, ⟨rfl, rfl⟩, told, rfl⟩ := named
    exact (configured _ _).trans told.quiet.1
  | joinGroup4 | joinGroup6 | leaveGroup4 | leaveGroup6 => obtain ⟨rfl, rfl⟩ := named; exact configured _ _
  | _ => exact named.elim

end StackGlue.Poll
