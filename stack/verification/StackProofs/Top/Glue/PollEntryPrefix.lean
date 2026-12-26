import StackProofs.Top.Glue.PollPublicRun
import StackProofs.Top.Glue.PollReceivePrep
import StackProofs.Top.Glue.PollReceivePrepBootstrap
import StackProofs.Top.Glue.PollReceivePrepPull
import StackProofs.Top.Glue.PollEntryPrefixArrive
import StackProofs.Top.Glue.PollEntryPrefixPull
import StackProofs.Top.Glue.PollEntryMedium
import StackProofs.Effect.Stack.ConfigGen
import StackProofs.Effect.Stack.IsIpMedium
import StackProofs.Top.Glue.ClockedSockets

/-! # What the steps before the egress need of the joined layers, and the state they leave -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B Runs Rows Owed Meta Payload UdpRows Addresses : Type}

private abbrev tcpMem (tcp : sockets.TcpMemory TM TE B Runs Rows Owed) :=
  tcp.fictionet_layer_tcpmemoryMemoryInst
private abbrev udpMem (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses) :=
  udp.fictionet_layer_udpmemoryMemoryInst
private abbrev tcpRows (tcp : sockets.TcpMemory TM TE B Runs Rows Owed) :=
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "EInput" => PollEgressInput R MB D TM UM TE UE B Runs Rows Owed Meta Payload UdpRows Addresses
local notation "Layers" => Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses
local notation "Socks" => sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses

/-- Replay the native link reports, its final empty read and the
transport report drains that were actually taken. -/
structure PrefixReplay
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    {Q A : Type} (api : Api Layers Q A) (initial : Layers) : Prop where
  reportFailedV6 : FailedV6ReportHook (R := R) (MB := MB) tcp udp api initial
  idleLink : IdleLinkPullReplay tcp udp api
  transportReports : TransportReportReplay tcp udp api

/-- The native report receipts replay in any API that embeds their joined calls. -/
theorem PrefixReplay.lift
    {tcp : sockets.TcpMemory TM TE B Runs Rows Owed}
    {udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses}
    {Q A Q' A' : Type} {api : Api Layers Q A} {next : Api Layers Q' A'}
    {initial : Layers}
    (base : ∀ {init : Layers}, PrefixReplay tcp udp api init)
    (embed : ∀ {pre post}, PollReach tcp udp api pre post → PollReach tcp udp next pre post) :
    PrefixReplay tcp udp next initial where
  reportFailedV6 := by
    intro l0 l1 i0 i1 i2 u0 u1 u2 control turn now hop record tFail uFail why
      prior pull delivered read first second third callback resume
    exact prior.append (embed (base.reportFailedV6 l0 l1 i0 i1 i2 u0 u1 u2 control turn now hop
      record tFail uFail why .start pull delivered read first second third callback resume))
  idleLink := by
    intro initial joined tick after prior pull
    exact prior.append (embed ((base (init := initial)).idleLink .start pull))
  transportReports := by
    intro initial s before after control prior pull
    exact prior.append (embed ((base (init := initial)).transportReports .start pull))

/-- History and configuration operations that still need a joined-layer
argument after the concrete scheduler facts have been discharged. -/
structure PrefixOperations
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    {Q A : Type} (api : Api Layers Q A) (initial : Layers)
    (Live : iface.InterfaceOf R MB → Socks → Control → Layers → Prop) : Prop where
  routesApplied : ∀ (s : iface.InterfaceOf R MB) (s' : Stack R MB) (ss : Socks)
    (control : Control) (joined : Layers),
    PollReach tcp udp api initial joined →
    Related s ss control joined → Live s ss control joined →
    Stack.configure s.stack s.cx.addressing.v4 s.cx.addressing.n4
      s.cx.addressing.v6 s.cx.addressing.n6 s.cx.addressing.routing = ok (true, s') →
    let j' := joinedView { s with changed := false, stack := s' } ss control
    PollReach tcp udp api initial j' ∧
    s'.link.medium = s.stack.link.medium
  syncSocketsSlow : ∀ (s : iface.InterfaceOf R MB) (ss ss' : Socks)
    (control : Control) (joined : Layers),
    PollReach tcp udp api initial joined →
    Related s ss control joined → Live s ss control joined →
    iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss' →
    let j' := joinedView s ss' control
    PollReach tcp udp api initial j'
  setAcquiring4 : ∀ (s : iface.InterfaceOf R MB) (s' : Stack R MB) (ss : Socks)
    (acquiring : Bool) (control : Control) (joined : Layers),
    PollReach tcp udp api initial joined →
    Related s ss control joined → Live s ss control joined →
    Stack.set_acquiring4 s.stack acquiring = ok s' →
    let j' := joinedView { s with stack := s' } ss control
    PollReach tcp udp api initial j'

/-- Layer operations required when the clock and bootstrap flag can
be handled by the entry invariant itself. -/
structure PrefixSteps
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    {Q A : Type} (api : Api Layers Q A) (initial : Layers)
    (Live : iface.InterfaceOf R MB → Socks → Control → Layers → Prop) : Prop
    extends PrefixReplay tcp udp api initial where
  routesApplied : ∀ (s : iface.InterfaceOf R MB) (s' : Stack R MB) (ss : Socks)
    (control : Control) (joined : Layers),
    PollReach tcp udp api initial joined →
    Related s ss control joined → Live s ss control joined →
    Stack.configure s.stack s.cx.addressing.v4 s.cx.addressing.n4
      s.cx.addressing.v6 s.cx.addressing.n6 s.cx.addressing.routing = ok (true, s') →
    let j' := joinedView { s with changed := false, stack := s' } ss control
    PollReach tcp udp api initial j' ∧
    s'.link.medium = s.stack.link.medium ∧
    Live { s with changed := false, stack := s' } ss control j'
  syncSocketsSlow : ∀ (s : iface.InterfaceOf R MB) (ss ss' : Socks)
    (control : Control) (joined : Layers),
    PollReach tcp udp api initial joined →
    Related s ss control joined → Live s ss control joined →
    iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss' →
    let j' := joinedView s ss' control
    PollReach tcp udp api initial j' ∧
    ss'.tcp.host.too_big = ss.tcp.host.too_big ∧
    ss'.udp.udp.too_big = ss.udp.udp.too_big ∧
    (ss.tcp.host.reports_owed = false → ss'.tcp.host.reports_owed = false) ∧
    ss'.udp.udp.send_error = ss.udp.udp.send_error ∧
    (sockets.udp.UdpSockets.waiting udp ss.udp = ok false →
      sockets.udp.UdpSockets.waiting udp ss'.udp = ok false) ∧
    Live s ss' control j'
  setAcquiring4 : ∀ (s : iface.InterfaceOf R MB) (s' : Stack R MB) (ss : Socks)
    (acquiring : Bool) (control : Control) (joined : Layers),
    PollReach tcp udp api initial joined →
    Related s ss control joined → Live s ss control joined →
    Stack.set_acquiring4 s.stack acquiring = ok s' →
    let j' := joinedView { s with stack := s' } ss control
    PollReach tcp udp api initial j' ∧
    Live { s with stack := s' } ss control j'
  udpEntriesLaw : Machines.Storage.SliceLawful
    udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
    udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst
  liveArrive : ∀ s ss control joined frame st' ss' answer joined',
    Related s ss control joined → Live s ss control joined →
    Stack.deliver_frame (socketUpper tcp udp) s.stack ss frame = ok (st', ss') →
    StackGlue.ifaceArrive (tcpMem tcp) (udpMem udp) R MB joined s.stack.last_now { bytes := frame } =
      ok (answer, joined') →
    Related { s with stack := st' } ss' { control with holder := joined'.upper.holder } joined' →
    Live { s with stack := st' } ss' { control with holder := joined'.upper.holder } joined'
  liveMaint : ∀ (s : iface.InterfaceOf R MB) (s1 : Stack R MB) (ss ss1 : Socks)
    (changed : Bool) (control : Control) (joined : Layers),
    Related s ss control joined → Live s ss control joined →
    Stack.poll_maintenance_now (socketUpper tcp udp) s.stack ss = ok (changed, s1, ss1) →
    PollReach tcp udp api initial (joinedView { s with stack := s1 } ss1 control) →
    s1.last_now = s.stack.last_now →
    Live { s with stack := s1 } ss1 control (joinedView { s with stack := s1 } ss1 control)

/-- Parametric bridge for host-level operations outside `Takes` that can occur
on reconfiguring ordinary polls or IPv4 acquisition polls. Every configuration
and acquisition field is vacuous on a steady-state ordinary poll. -/
structure PrefixConfigBridge
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    {Q A : Type} (api : Api Layers Q A) (initial : Layers)
    (Live : iface.InterfaceOf R MB → Socks → Control → Layers → Prop) : Prop
    extends PrefixSteps tcp udp api initial Live where
  liveAdvanceTime : ∀ s s' ss control joined,
    Related s ss control joined → Live s ss control joined →
    s'.stack = { s.stack with last_now := s'.stack.last_now } →
    s.stack.last_now.val ≤ s'.stack.last_now.val →
    Related s' ss control joined →
    Live s' (clockedSockets ss s'.stack.last_now) control joined
  liveClearChanged : ∀ s ss control joined,
    Related s ss control joined → Live s ss control joined →
    Live { s with changed := false } ss control joined
  prepareBootstrap : ∀ (s : iface.InterfaceOf R MB) (ss ss' : Socks) (active : Bool)
    (control : Control) (joined : Layers),
    PollReach tcp udp api initial joined →
    Related s ss control joined → Live s ss control joined →
    iface.InterfaceOf.prepare_sockets_bootstrap tcp udp s ss = ok (active, ss') →
    let j' := joinedView s ss' control
    PollReach tcp udp api initial j' ∧
    ss'.tcp.host.too_big = ss.tcp.host.too_big ∧
    ss'.udp.udp.too_big = ss.udp.udp.too_big ∧
    Live s ss' control j'

/-- All egress-entry invariants established by `pollBeforeEgress`. -/
structure EgressEntryInv
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (Live : iface.InterfaceOf R MB → Socks → Control → Layers → Prop)
    (controlStart : Control) (input : EInput) (control : Control) (joined : Layers) : Prop where
  related : Related input.state.ifaceState input.state.sockets control joined
  relatedByRows : RelatedByRows (tcpRows tcp) input.state.ifaceState input.state.sockets control joined
  mediumMatch :
    (input.isIp = true → input.state.ifaceState.stack.link.medium = .Ip) ∧
    (input.isIp = false → input.state.ifaceState.stack.link.medium = .Ethernet)
  nowEq : input.state.ifaceState.now = input.now
  lastNowLeMax : input.state.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS
  clockMicros : fictionet_core.clock.micros_to_ms input.now.micros = ok input.state.ifaceState.stack.last_now
  changedFalse : input.state.ifaceState.changed = false
  linkDueSynced :
    input.state.ifaceState.stack.link_due.val =
      min input.state.ifaceState.stack.link.due.val input.state.ifaceState.stack.link.arp_due.val
  tooBigQuiet :
    input.state.sockets.tcp.host.too_big = none ∧ input.state.sockets.udp.udp.too_big = none
  tcpReportsQuiet : input.state.sockets.tcp.host.reports_owed = false
  udpEmptySpec : input.udpEmpty = true →
    input.state.sockets.udp.udp.send_error = none ∧
    sockets.udp.UdpSockets.waiting udp input.state.sockets.udp = ok false
  pendingKept :
    control.networkPending = controlStart.networkPending ∧
    control.transportPending = controlStart.transportPending
  live : Live input.state.ifaceState input.state.sockets control joined

/-- Read the native IP-medium flag as a fact about the link medium. -/
theorem is_ip_medium_spec {st : Stack R MB} {isIp : Bool}
    (h : Stack.is_ip_medium st = ok isIp) :
    (isIp = true → st.link.medium = .Ip) ∧ (isIp = false → st.link.medium = .Ethernet) := by
  simp only [StackEffect.is_ip_medium_eq] at h
  cases hm : st.link.medium with
  | Ip =>
    simp only [hm, ok.injEq] at h
    subst isIp
    exact ⟨fun _ => rfl, (fun hc => by cases hc)⟩
  | Ethernet =>
    simp only [hm, ok.injEq] at h
    subst isIp
    exact ⟨(fun hc => by cases hc), fun _ => rfl⟩

end StackGlue.Poll
