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

/-! Compose the full pre-egress prefix (`pollBeforeEgress`) across both
ordinary and acquisition branches into one receipt producing `PollReach`,
`RxDeviceTrace`, `input.received = !frames.isEmpty`, `Related`,
`RelatedByRows`, and all egress-entry invariants. -/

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
local notation "EState" => EgressState R MB D TM UM TE UE B Runs Rows Owed Meta Payload UdpRows Addresses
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

private theorem pull_phase_reaches_core
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    {Q A : Type} {api : Api Layers Q A} {initial joined : Layers}
    (Live : iface.InterfaceOf R MB → Socks → Control → Layers → Prop)
    (reportFailedV6 : FailedV6ReportHook (R := R) (MB := MB) tcp udp api initial)
    (idleLink : IdleLinkPullReplay tcp udp api)
    (transportReports : TransportReportReplay tcp udp api)
    (liveMaint : ∀ (s : iface.InterfaceOf R MB) (s1 : Stack R MB) (ss ss1 : Socks)
      (changed : Bool) (control : Control) (joined : Layers),
      Related s ss control joined → Live s ss control joined →
      Stack.poll_maintenance_now (socketUpper tcp udp) s.stack ss = ok (changed, s1, ss1) →
      PollReach tcp udp api initial (joinedView { s with stack := s1 } ss1 control) →
      s1.last_now = s.stack.last_now →
      Live { s with stack := s1 } ss1 control (joinedView { s with stack := s1 } ss1 control))
    {self self' : iface.InterfaceOf R MB} {ss ss' : Socks} {udpEmpty : Bool} {control : Control}
    (syncSocketsSlow : ∀ (s1 : Stack R MB) (ss1 ss2 : Socks),
      Stack.poll_maintenance_now (socketUpper tcp udp) self.stack ss = ok (true, s1, ss1) →
      facade.needs_config_sync ss1.config_gen s1.config_gen = ok true →
      PollReach tcp udp api initial (joinedView { self with stack := s1 } ss1 control) →
      Related { self with stack := s1 } ss1 control (joinedView { self with stack := s1 } ss1 control) →
      Live { self with stack := s1 } ss1 control (joinedView { self with stack := s1 } ss1 control) →
      iface.InterfaceOf.sync_sockets_slow tcp udp { self with stack := s1 } ss1 = ok ss2 →
      let j' := joinedView { self with stack := s1 } ss2 control
      PollReach tcp udp api initial j' ∧
      ss2.tcp.host.too_big = ss1.tcp.host.too_big ∧
      ss2.udp.udp.too_big = ss1.udp.udp.too_big ∧
      (ss1.tcp.host.reports_owed = false → ss2.tcp.host.reports_owed = false) ∧
      ss2.udp.udp.send_error = ss1.udp.udp.send_error ∧
      (sockets.udp.UdpSockets.waiting udp ss1.udp = ok false → sockets.udp.UdpSockets.waiting udp ss2.udp = ok false) ∧
      Live { self with stack := s1 } ss2 control j')
    (prior : PollReach tcp udp api initial joined)
    (related : Related self ss control joined)
    (linkDue : self.stack.link_due.val = min self.stack.link.due.val self.stack.link.arp_due.val)
    (live : Live self ss control joined)
    (hpull : iface.InterfaceOf.pull_phase tcp udp self ss = ok (udpEmpty, self', ss')) :
    let joined' : Layers := joinedView self' ss' control
    PollReach tcp udp api initial joined' ∧
    Related self' ss' control joined' ∧
    RelatedByRows (tcpRows tcp) self' ss' control joined' ∧
    self'.now = self.now ∧ self'.cx = self.cx ∧ self'.changed = self.changed ∧
    self'.stack.last_now = self.stack.last_now ∧
    self'.stack.turn = self.stack.turn ∧
    self'.stack.link.medium = self.stack.link.medium ∧
    self'.stack.link_due.val = min self'.stack.link.due.val self'.stack.link.arp_due.val ∧
    ss'.tcp.host.reports_owed = false ∧
    ss'.tcp.host.too_big = ss.tcp.host.too_big ∧
    ss'.udp.udp.too_big = ss.udp.udp.too_big ∧
    (udpEmpty = true →
      ss'.udp.udp.send_error = none ∧ sockets.udp.UdpSockets.waiting udp ss'.udp = ok false) ∧
    Live self' ss' control joined' := by
  have hpull0 := hpull
  unfold iface.InterfaceOf.pull_phase at hpull
  obtain ⟨⟨changed, s1, ss1⟩, hmaint, _⟩ := Library.bind_ok_inv hpull
  rw [pull_phase_eq tcp udp self ss hmaint] at hpull0
  obtain ⟨hreach1, hrel1, hnow1, hturn1, hdue1, hro1, htbT1, htbU1, hq1⟩ :=
    poll_maintenance_now_reaches tcp udp prior related linkDue hmaint reportFailedV6
      idleLink transportReports
  have hmed1 := maintenance_keeps_medium tcp udp (self := self) hmaint
  have hlive1 := liveMaint self s1 ss ss1 changed control joined related live hmaint hreach1 hnow1
  cases changed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hpull0
    obtain ⟨rfl, rfl, rfl⟩ := hpull0
    exact ⟨hreach1, hrel1, relatedByRows_of_related tcp hrel1,
      rfl, rfl, rfl, hnow1, hturn1, hmed1, hdue1, hro1, htbT1, htbU1, hq1, hlive1⟩
  | true =>
    simp only [↓reduceIte] at hpull0
    obtain ⟨needs, hneeds, hpull0⟩ := Library.bind_ok_inv hpull0
    cases needs with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hpull0
      obtain ⟨rfl, rfl, rfl⟩ := hpull0
      exact ⟨hreach1, hrel1, relatedByRows_of_related tcp hrel1,
        rfl, rfl, rfl, hnow1, hturn1, hmed1, hdue1, hro1, htbT1, htbU1, hq1, hlive1⟩
    | true =>
      simp only [↓reduceIte] at hpull0
      obtain ⟨ss2, hsync, hpull0⟩ := Library.bind_ok_inv hpull0
      have hEq := Library.ok_inj hpull0
      simp only [Prod.mk.injEq] at hEq
      obtain ⟨rfl, rfl, rfl⟩ := hEq
      obtain ⟨hreach2, htbT2, htbU2, hro2, herr2, hq2, hlive2⟩ :=
        syncSocketsSlow s1 ss1 ss2 hmaint hneeds hreach1 hrel1 hlive1 hsync
      exact ⟨hreach2, rfl, relatedByRows_of_related tcp rfl,
        rfl, rfl, rfl, hnow1, hturn1, hmed1, hdue1, hro2 hro1,
        htbT2.trans htbT1, htbU2.trans htbU1, fun quiet => ⟨herr2.trans (hq1 quiet).1, hq2 (hq1 quiet).2⟩, hlive2⟩

/-- Lift `InterfaceOf.pull_phase` across both the no-sync and `sync_sockets_slow`
branches into `PollReach`, `Related`, and post-pull invariants. -/
theorem pull_phase_reaches
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    {Q A : Type} {api : Api Layers Q A} {initial joined : Layers}
    (Live : iface.InterfaceOf R MB → Socks → Control → Layers → Prop)
    (bridge : PrefixConfigBridge tcp udp api initial Live)
    {self self' : iface.InterfaceOf R MB} {ss ss' : Socks} {udpEmpty : Bool} {control : Control}
    (prior : PollReach tcp udp api initial joined)
    (related : Related self ss control joined)
    (linkDue : self.stack.link_due.val = min self.stack.link.due.val self.stack.link.arp_due.val)
    (live : Live self ss control joined)
    (hpull : iface.InterfaceOf.pull_phase tcp udp self ss = ok (udpEmpty, self', ss')) :
    let joined' : Layers := joinedView self' ss' control
    PollReach tcp udp api initial joined' ∧
    Related self' ss' control joined' ∧
    RelatedByRows (tcpRows tcp) self' ss' control joined' ∧
    self'.now = self.now ∧ self'.cx = self.cx ∧ self'.changed = self.changed ∧
    self'.stack.last_now = self.stack.last_now ∧
    self'.stack.turn = self.stack.turn ∧
    self'.stack.link.medium = self.stack.link.medium ∧
    self'.stack.link_due.val = min self'.stack.link.due.val self'.stack.link.arp_due.val ∧
    ss'.tcp.host.reports_owed = false ∧
    ss'.tcp.host.too_big = ss.tcp.host.too_big ∧
    ss'.udp.udp.too_big = ss.udp.udp.too_big ∧
    (udpEmpty = true →
      ss'.udp.udp.send_error = none ∧ sockets.udp.UdpSockets.waiting udp ss'.udp = ok false) ∧
    Live self' ss' control joined' :=
  pull_phase_reaches_core tcp udp Live bridge.reportFailedV6 bridge.idleLink
    bridge.transportReports bridge.liveMaint
    (fun s1 ss1 ss2 _ _ hreach1 hrel1 hlive1 hsync =>
      bridge.syncSocketsSlow { self with stack := s1 } ss1 ss2 control _ hreach1 hrel1 hlive1 hsync)
    prior related linkDue live hpull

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

/-- Ordinary pre-egress branch (`receive_frames isIp false` followed by
`pull_phase`). -/
theorem ordinary_before_egress_prefix
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    {Q A : Type} {api : Api Layers Q A} {initial joined : Layers}
    (Live : iface.InterfaceOf R MB → Socks → Control → Layers → Prop)
    (bridge : PrefixConfigBridge tcp udp api initial Live)
    {isIp : Bool} {start : EState} {now : time.Instant} {input : EInput} {control : Control}
    (prior : PollReach tcp udp api initial joined)
    (related : Related start.ifaceState start.sockets control joined)
    (mediumMatch : (isIp = true → start.ifaceState.stack.link.medium = .Ip) ∧
      (isIp = false → start.ifaceState.stack.link.medium = .Ethernet))
    (nowEq : start.ifaceState.now = now)
    (lastNowLeMax : start.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (clockMicros : fictionet_core.clock.micros_to_ms now.micros = ok start.ifaceState.stack.last_now)
    (changedFalse : start.ifaceState.changed = false)
    (linkDue : start.ifaceState.stack.link_due.val =
      min start.ifaceState.stack.link.due.val start.ifaceState.stack.link.arp_due.val)
    (quiet : start.sockets.tcp.host.too_big = none ∧ start.sockets.udp.udp.too_big = none)
    (live : Live start.ifaceState start.sockets control joined)
    (hrun : (do
      let (_, state, sockets) ← iface.InterfaceOf.pull_phase tcp udp start.ifaceState start.sockets
      let (received, state, dev, sockets) ← iface.ingress.InterfaceOf.receive_frames isIp false
        driver tcp udp state now start.dev sockets
      let (udpEmpty, state, sockets) ← iface.InterfaceOf.pull_phase tcp udp state sockets
      ok ⟨⟨state, dev, sockets⟩, now, isIp, received, udpEmpty⟩) = ok input) :
    ∃ frames controlOut joinedOut,
      RxDeviceTrace driver input.now start.dev frames input.state.dev ∧
      input.received = !frames.isEmpty ∧
      PollReach tcp udp api initial joinedOut ∧
      EgressEntryInv tcp udp Live control input controlOut joinedOut := by
  obtain ⟨⟨_, st0, ss0⟩, hpull0, hrun⟩ := Library.bind_ok_inv hrun
  obtain ⟨⟨received, stRx, devRx, ssRx⟩, hrx, hrun⟩ := Library.bind_ok_inv hrun
  obtain ⟨⟨udpEmpty, stPull, ssPull⟩, hpull, hrun⟩ := Library.bind_ok_inv hrun
  cases Library.ok_inj hrun
  obtain ⟨hreach0, hrel0, _, hnow0, _, hchg0, hlast0, _, hmed0, hdue0, _,
      htbT0, htbU0, _, hlive0⟩ :=
    pull_phase_reaches tcp udp Live bridge prior related linkDue live hpull0
  obtain ⟨frames, ctrlRx, jRx, htrace, hflag, hreachRx, hrelRx, _, hqtRx, hquRx, hnpRx, htpRx,
      hnowRx, _, hchgRx, hlastRx, _, hmedRx, hdueRx, hliveRx⟩ :=
    receive_frames_reaches isIp false driver tcp udp now Live bridge.udpEntriesLaw
      bridge.liveArrive hreach0 hrx
      (fun _ => ⟨fun h => hmed0.trans (mediumMatch.1 h), fun h => hmed0.trans (mediumMatch.2 h)⟩)
      hrel0 ⟨htbT0.trans quiet.1, htbU0.trans quiet.2⟩ hdue0 hlive0
  obtain ⟨hreachP, hrelP, hrelRowsP, hnowP, _, hchgP, hlastP, _, hmedP, hdueP, hroP,
      htbTP, htbUP, hqP, hliveP⟩ :=
    pull_phase_reaches tcp udp Live bridge hreachRx hrelRx hdueRx hliveRx hpull
  refine ⟨frames, ctrlRx, joinedView stPull ssPull ctrlRx, htrace, hflag, hreachP,
    ⟨hrelP, hrelRowsP,
     ⟨fun h => (hmedP.trans (hmedRx.trans hmed0)).trans (mediumMatch.1 h),
      fun h => (hmedP.trans (hmedRx.trans hmed0)).trans (mediumMatch.2 h)⟩,
     hnowP.trans (hnowRx.trans (hnow0.trans nowEq)),
     by rw [hlastP, hlastRx, hlast0]; exact lastNowLeMax,
     by rw [hlastP, hlastRx, hlast0]; exact clockMicros,
     hchgP.trans (hchgRx.trans (hchg0.trans changedFalse)),
     hdueP, ⟨htbTP.trans hqtRx, htbUP.trans hquRx⟩, hroP, hqP, ⟨hnpRx, htpRx⟩, hliveP⟩⟩

/-- Acquisition pre-egress branch (`prepare_sockets_bootstrap` -> pre-RX
`pull_phase` -> `prepare_sockets_bootstrap` -> `set_acquiring4 active` ->
`receive_frames false true` -> `set_acquiring4 false` -> post-RX `pull_phase`
-> `is_ip_medium`). -/
theorem acquisition_before_egress_prefix
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    {Q A : Type} {api : Api Layers Q A} {initial joined : Layers}
    (Live : iface.InterfaceOf R MB → Socks → Control → Layers → Prop)
    (bridge : PrefixConfigBridge tcp udp api initial Live)
    {start : EState} {now : time.Instant} {input : EInput} {control : Control}
    (prior : PollReach tcp udp api initial joined)
    (related : Related start.ifaceState start.sockets control joined)
    (nowEq : start.ifaceState.now = now)
    (lastNowLeMax : start.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (clockMicros : fictionet_core.clock.micros_to_ms now.micros = ok start.ifaceState.stack.last_now)
    (changedFalse : start.ifaceState.changed = false)
    (linkDue : start.ifaceState.stack.link_due.val =
      min start.ifaceState.stack.link.due.val start.ifaceState.stack.link.arp_due.val)
    (quiet : start.sockets.tcp.host.too_big = none ∧ start.sockets.udp.udp.too_big = none)
    (live : Live start.ifaceState start.sockets control joined)
    (hrun : (do
      let (_, sockets) ← iface.InterfaceOf.prepare_sockets_bootstrap tcp udp start.ifaceState start.sockets
      let (_, state, sockets) ← iface.InterfaceOf.pull_phase tcp udp start.ifaceState sockets
      let (active, sockets) ← iface.InterfaceOf.prepare_sockets_bootstrap tcp udp state sockets
      let stack ← Stack.set_acquiring4 state.stack active
      let (received, state, dev, sockets) ← iface.ingress.InterfaceOf.receive_frames false true
        driver tcp udp { state with stack } now start.dev sockets
      let stack ← Stack.set_acquiring4 state.stack false
      let (_, state, sockets) ← iface.InterfaceOf.pull_phase tcp udp { state with stack } sockets
      let isIp ← Stack.is_ip_medium state.stack
      ok ⟨⟨state, dev, sockets⟩, now, isIp, received, false⟩) = ok input) :
    ∃ frames controlOut joinedOut,
      RxDeviceTrace driver input.now start.dev frames input.state.dev ∧
      input.received = !frames.isEmpty ∧
      PollReach tcp udp api initial joinedOut ∧
      EgressEntryInv tcp udp Live control input controlOut joinedOut := by
  obtain ⟨⟨b0, ss1⟩, hprep1, hrun⟩ := Library.bind_ok_inv hrun
  obtain ⟨⟨b1, st1, ss2⟩, hpull1, hrun⟩ := Library.bind_ok_inv hrun
  obtain ⟨⟨active, ss3⟩, hprep2, hrun⟩ := Library.bind_ok_inv hrun
  obtain ⟨stkAcq, hacq1, hrun⟩ := Library.bind_ok_inv hrun
  obtain ⟨⟨received, stRx, devRx, ssRx⟩, hrx, hrun⟩ := Library.bind_ok_inv hrun
  obtain ⟨stkReset, hacq2, hrun⟩ := Library.bind_ok_inv hrun
  obtain ⟨⟨b2, st2, ss4⟩, hpull2, hrun⟩ := Library.bind_ok_inv hrun
  obtain ⟨isIp, hisIp, hrun⟩ := Library.bind_ok_inv hrun
  cases Library.ok_inj hrun
  obtain ⟨hreach1, htbT1, htbU1, hlive1⟩ :=
    bridge.prepareBootstrap start.ifaceState start.sockets ss1 b0 control joined prior related live hprep1
  obtain ⟨hreach2, hrel2, _, hnow2, _, hchg2, hlast2, _, _, hdue2, _, htbT2, htbU2, _, hlive2⟩ :=
    pull_phase_reaches tcp udp Live bridge hreach1 rfl linkDue hlive1 hpull1
  obtain ⟨hreach3, htbT3, htbU3, hlive3⟩ :=
    bridge.prepareBootstrap st1 ss2 ss3 active control _ hreach2 hrel2 hlive2 hprep2
  obtain ⟨hreach4, hlive4⟩ :=
    bridge.setAcquiring4 st1 stkAcq ss3 active control _ hreach3 rfl hlive3 hacq1
  have hacq1Props := set_acquiring4_related st1 ss3 active (control := control) (joined := joinedView st1 ss3 control) rfl
  have hstkAcqEq : stkAcq = { st1.stack with ip := { st1.stack.ip with host := { st1.stack.ip.host with
      acquiring4 := match st1.stack.link.medium with
        | .Ethernet => if active then fictionet_layer_ip.Acquiring.OnLink else .No
        | .Ip => .No } } } := Library.ok_inj (hacq1.symm.trans hacq1Props.1)
  have hdueAcq : stkAcq.link_due.val = min stkAcq.link.due.val stkAcq.link.arp_due.val := by
    rw [hstkAcqEq]; exact hdue2
  have hlastAcq : stkAcq.last_now = st1.stack.last_now := by rw [hstkAcqEq]
  obtain ⟨frames, ctrlRx, jRx, htrace, hflag, hreachRx, hrelRx, _, hqtRx, hquRx, hnpRx, htpRx,
      hnowRx, _, hchgRx, hlastRx, _, _, hdueRx, hliveRx⟩ :=
    receive_frames_reaches false true driver tcp udp now Live bridge.udpEntriesLaw
      bridge.liveArrive hreach4 hrx (fun hc => by cases hc) rfl
      ⟨htbT3.trans (htbT2.trans (htbT1.trans quiet.1)), htbU3.trans (htbU2.trans (htbU1.trans quiet.2))⟩
      hdueAcq hlive4
  obtain ⟨hreach5, hlive5⟩ :=
    bridge.setAcquiring4 stRx stkReset ssRx false ctrlRx jRx hreachRx hrelRx hliveRx hacq2
  have hacq2Props := set_acquiring4_related stRx ssRx false (control := ctrlRx) (joined := jRx) hrelRx
  have hstkResetEq : stkReset = { stRx.stack with ip := { stRx.stack.ip with host := { stRx.stack.ip.host with
      acquiring4 := match stRx.stack.link.medium with
        | .Ethernet => .No
        | .Ip => .No } } } := Library.ok_inj (hacq2.symm.trans hacq2Props.1)
  have hdueReset : stkReset.link_due.val = min stkReset.link.due.val stkReset.link.arp_due.val := by
    rw [hstkResetEq]; exact hdueRx
  have hlastReset : stkReset.last_now = stRx.stack.last_now := by rw [hstkResetEq]
  obtain ⟨hreach6, hrel6, hrelRows6, hnow6, _, hchg6, hlast6, _, _, hdue6, hro6,
      htbT6, htbU6, _, hlive6⟩ :=
    pull_phase_reaches tcp udp Live bridge hreach5 rfl hdueReset hlive5 hpull2
  refine ⟨frames, ctrlRx, joinedView st2 ss4 ctrlRx, htrace, hflag, hreach6,
    ⟨hrel6, hrelRows6, is_ip_medium_spec hisIp,
     hnow6.trans (hnowRx.trans (hnow2.trans nowEq)),
     by rw [hlast6, hlastReset, hlastRx, hlastAcq, hlast2]; exact lastNowLeMax,
     by rw [hlast6, hlastReset, hlastRx, hlastAcq, hlast2]; exact clockMicros,
     hchg6.trans (hchgRx.trans (hchg2.trans changedFalse)),
     hdue6, ⟨htbT6.trans hqtRx, htbU6.trans hquRx⟩, hro6, (fun hc => by cases hc), ⟨hnpRx, htpRx⟩, hlive6⟩⟩

/-- Full pre-egress prefix theorem for `pollBeforeEgress`, covering BOTH
ordinary (with or without `routes_due` and `sync_sockets_slow`) and acquisition
branches. -/
theorem poll_before_egress_prefix
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    {Q A : Type} {api : Api Layers Q A} {initial joined : Layers}
    (Live : iface.InterfaceOf R MB → Socks → Control → Layers → Prop)
    (bridge : PrefixConfigBridge tcp udp api initial Live)
    {start : EState} {timestamp : time.Instant} {input : EInput} {control : Control}
    (prior : PollReach tcp udp api initial joined)
    (related : Related start.ifaceState start.sockets control joined)
    (lastNowLeMax : start.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (clockMicros : fictionet_core.clock.micros_to_ms start.ifaceState.now.micros = ok start.ifaceState.stack.last_now)
    (linkDue : start.ifaceState.stack.link_due.val =
      min start.ifaceState.stack.link.due.val start.ifaceState.stack.link.arp_due.val)
    (quiet : start.sockets.tcp.host.too_big = none ∧ start.sockets.udp.udp.too_big = none)
    (live : Live start.ifaceState start.sockets control joined)
    (hrun : pollBeforeEgress driver tcp udp start timestamp = ok input) :
    ∃ frames controlOut joinedOut,
      RxDeviceTrace driver input.now start.dev frames input.state.dev ∧
      input.received = !frames.isEmpty ∧
      PollReach tcp udp api initial joinedOut ∧
      EgressEntryInv tcp udp Live control input controlOut joinedOut := by
  unfold pollBeforeEgress at hrun
  obtain ⟨isIp, hisIp, hrun⟩ := Library.bind_ok_inv hrun
  have hmed0 := is_ip_medium_spec hisIp
  obtain ⟨⟨now, stTime, ss1⟩, hclk, hrun⟩ := Library.bind_ok_inv hrun
  obtain ⟨hadv, hss1⟩ := advance_clocks_inv hclk
  obtain ⟨eff, stTime', hadv', hnowEq, hchgEq, _, hstkTime, hmono, _, hclockInv, hrelTime⟩ :=
    advance_time_related start.ifaceState timestamp start.sockets related
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (hadv.symm.trans hadv'))
  have hrelTime1 : Related stTime ss1 control joined := by rw [hss1]; exact hrelTime
  have quiet1 : ss1.tcp.host.too_big = none ∧ ss1.udp.udp.too_big = none := by rw [hss1]; exact quiet
  obtain ⟨_, hmaxTime, hmicTime⟩ := hclockInv lastNowLeMax clockMicros
  have hdueTime : stTime.stack.link_due.val = min stTime.stack.link.due.val stTime.stack.link.arp_due.val := by
    rw [hstkTime]; exact linkDue
  have hmedTime : (isIp = true → stTime.stack.link.medium = .Ip) ∧
      (isIp = false → stTime.stack.link.medium = .Ethernet) := by
    rw [hstkTime]; exact hmed0
  have hliveTime : Live stTime ss1 control joined := by
    rw [hss1]
    exact bridge.liveAdvanceTime start.ifaceState stTime start.sockets control joined
      related live hstkTime hmono hrelTime
  obtain ⟨stCfg, hcfgStep, hrun⟩ := Library.bind_ok_inv hrun
  have hcfgProps : ∃ jCfg,
      PollReach tcp udp api initial jCfg ∧
      Related stCfg ss1 control jCfg ∧
      stCfg.now = now ∧
      stCfg.stack.last_now ≤ facade.MAX_INSTANT_MS ∧
      fictionet_core.clock.micros_to_ms now.micros = ok stCfg.stack.last_now ∧
      stCfg.changed = false ∧
      stCfg.stack.link_due.val = min stCfg.stack.link.due.val stCfg.stack.link.arp_due.val ∧
      ((isIp = true → stCfg.stack.link.medium = .Ip) ∧
       (isIp = false → stCfg.stack.link.medium = .Ethernet)) ∧
      Live stCfg ss1 control jCfg := by
    cases hchg : stTime.changed with
    | false =>
      simp only [hchg, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hcfgStep
      subst stCfg
      exact ⟨joined, prior, hrelTime1, hnowEq, hmaxTime, hmicTime, hchg, hdueTime, hmedTime, hliveTime⟩
    | true =>
      simp only [hchg, ↓reduceIte] at hcfgStep
      unfold iface.InterfaceOf.routes_due at hcfgStep
      obtain ⟨⟨applied, sCfg⟩, hcfg, hcfgStep⟩ := Library.bind_ok_inv hcfgStep
      cases Library.ok_inj hcfgStep
      obtain ⟨_, hfalse, htrue, hrelCfg⟩ := routes_due_related stTime ss1 hcfg hrelTime1
      cases applied with
      | false =>
        have hsEq := hfalse rfl
        subst sCfg
        have hrelEq : Related { stTime with changed := false } ss1 control joined := by
          exact Related.frame hrelTime1 id rfl
        exact ⟨joined, prior, hrelEq, hnowEq, hmaxTime, hmicTime, rfl, hdueTime, hmedTime,
          bridge.liveClearChanged stTime ss1 control joined hrelTime1 hliveTime⟩
      | true =>
        obtain ⟨_, hlastCfg, hdueCfg, _⟩ := htrue rfl
        obtain ⟨hreachCfg, hmedCfg, hliveCfg⟩ :=
          bridge.routesApplied stTime sCfg ss1 control joined prior hrelTime1 hliveTime hcfg
        exact ⟨_, hreachCfg, rfl, hnowEq, by rw [hlastCfg]; exact hmaxTime,
          by rw [hlastCfg]; exact hmicTime, rfl, hdueCfg,
          ⟨fun h => hmedCfg.trans (hmedTime.1 h), fun h => hmedCfg.trans (hmedTime.2 h)⟩, hliveCfg⟩
  obtain ⟨jCfg, hreachCfg, hrelCfg, hnowCfg, hmaxCfg, hmicCfg, hchgCfg, hdueCfg, hmedCfg, hliveCfg⟩ := hcfgProps
  obtain ⟨gen, _, hrun⟩ := Library.bind_ok_inv hrun
  split at hrun
  · obtain ⟨bootstrap, _, hrun⟩ := Library.bind_ok_inv hrun
    cases bootstrap with
    | true =>
      exact acquisition_before_egress_prefix driver tcp udp Live bridge
        (start := { start with ifaceState := stCfg, sockets := ss1 })
        hreachCfg hrelCfg hnowCfg hmaxCfg hmicCfg hchgCfg hdueCfg quiet1 hliveCfg hrun
    | false =>
      obtain ⟨ssSync, hsync, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨hreachS, htbTS, htbUS, _, _, _, hliveS⟩ :=
        bridge.syncSocketsSlow stCfg ss1 ssSync control jCfg hreachCfg hrelCfg hliveCfg hsync
      exact ordinary_before_egress_prefix driver tcp udp Live bridge
        (isIp := isIp) (start := { start with ifaceState := stCfg, sockets := ssSync })
        hreachS rfl hmedCfg hnowCfg hmaxCfg hmicCfg hchgCfg hdueCfg
        ⟨htbTS.trans quiet1.1, htbUS.trans quiet1.2⟩ hliveS hrun
  · exact ordinary_before_egress_prefix driver tcp udp Live bridge
      (isIp := isIp) (start := { start with ifaceState := stCfg, sockets := ss1 })
      hreachCfg hrelCfg hmedCfg hnowCfg hmaxCfg hmicCfg hchgCfg hdueCfg quiet1 hliveCfg hrun

/-- Steady-state specialization of `poll_before_egress_prefix`: when
`start.ifaceState.changed = false`, `start.sockets.config_gen = start.ifaceState.stack.config_gen`,
and `sync6` reports no config sync needed, no `routes_due`, `sync_sockets_slow`,
`prepare_sockets_bootstrap`, or `set_acquiring4` bridge is required. -/
theorem poll_before_egress_steady_reaches
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    {Q A : Type} {api : Api Layers Q A} {initial joined : Layers}
    (Live : iface.InterfaceOf R MB → Socks → Control → Layers → Prop)
    (udpEntriesLaw : Machines.Storage.SliceLawful
      udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (liveArrive : ∀ s ss control joined frame st' ss' answer joined',
      Related s ss control joined → Live s ss control joined →
      Stack.deliver_frame (socketUpper tcp udp) s.stack ss frame = ok (st', ss') →
      StackGlue.ifaceArrive (tcpMem tcp) (udpMem udp) R MB joined s.stack.last_now { bytes := frame } =
        ok (answer, joined') →
      Related { s with stack := st' } ss' { control with holder := joined'.upper.holder } joined' →
      Live { s with stack := st' } ss' { control with holder := joined'.upper.holder } joined')
    (liveAdvanceTime : ∀ s s' ss control joined,
      Related s ss control joined → Live s ss control joined →
      s'.stack = { s.stack with last_now := s'.stack.last_now } →
      s.stack.last_now.val ≤ s'.stack.last_now.val →
      Related s' ss control joined →
      Live s' (clockedSockets ss s'.stack.last_now) control joined)
    (reportFailedV6 : FailedV6ReportHook (R := R) (MB := MB) tcp udp api initial)
    (idleLink : IdleLinkPullReplay tcp udp api)
    (transportReports : TransportReportReplay tcp udp api)
    (liveMaint : ∀ (s : iface.InterfaceOf R MB) (s1 : Stack R MB) (ss ss1 : Socks)
      (changed : Bool) (control : Control) (joined : Layers),
      Related s ss control joined → Live s ss control joined →
      Stack.poll_maintenance_now (socketUpper tcp udp) s.stack ss = ok (changed, s1, ss1) →
      PollReach tcp udp api initial (joinedView { s with stack := s1 } ss1 control) →
      s1.last_now = s.stack.last_now →
      Live { s with stack := s1 } ss1 control (joinedView { s with stack := s1 } ss1 control))
    {start : EState} {timestamp : time.Instant} {input : EInput} {control : Control}
    (prior : PollReach tcp udp api initial joined)
    (related : Related start.ifaceState start.sockets control joined)
    (steadyChanged : start.ifaceState.changed = false)
    (steadyGen : start.sockets.config_gen = start.ifaceState.stack.config_gen)
    (noPostSync : ∀ (s : iface.InterfaceOf R MB) (s1 : Stack R MB) (ss ss1 : Socks),
      Stack.poll_maintenance_now (socketUpper tcp udp) s.stack ss = ok (true, s1, ss1) →
      facade.needs_config_sync ss1.config_gen s1.config_gen = ok false)
    (lastNowLeMax : start.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (clockMicros : fictionet_core.clock.micros_to_ms start.ifaceState.now.micros = ok start.ifaceState.stack.last_now)
    (linkDue : start.ifaceState.stack.link_due.val =
      min start.ifaceState.stack.link.due.val start.ifaceState.stack.link.arp_due.val)
    (quiet : start.sockets.tcp.host.too_big = none ∧ start.sockets.udp.udp.too_big = none)
    (live : Live start.ifaceState start.sockets control joined)
    (hrun : pollBeforeEgress driver tcp udp start timestamp = ok input) :
    ∃ frames controlOut joinedOut,
      RxDeviceTrace driver input.now start.dev frames input.state.dev ∧
      input.received = !frames.isEmpty ∧
      PollReach tcp udp api initial joinedOut ∧
      EgressEntryInv tcp udp Live control input controlOut joinedOut := by
  unfold pollBeforeEgress at hrun
  obtain ⟨isIp, hisIp, hrun⟩ := Library.bind_ok_inv hrun
  have hmed0 := is_ip_medium_spec hisIp
  obtain ⟨⟨now, stTime, ss1⟩, hclk, hrun⟩ := Library.bind_ok_inv hrun
  obtain ⟨hadv, hss1⟩ := advance_clocks_inv hclk
  obtain ⟨eff, stTime', hadv', hnowEq, hchgEq, _, hstkTime, hmono, _, hclockInv, hrelTime⟩ :=
    advance_time_related start.ifaceState timestamp start.sockets related
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (hadv.symm.trans hadv'))
  have hrelTime1 : Related stTime ss1 control joined := by rw [hss1]; exact hrelTime
  have quiet1 : ss1.tcp.host.too_big = none ∧ ss1.udp.udp.too_big = none := by rw [hss1]; exact quiet
  obtain ⟨_, hmaxTime, hmicTime⟩ := hclockInv lastNowLeMax clockMicros
  have hchgTime : stTime.changed = false := hchgEq.trans steadyChanged
  have hdueTime : stTime.stack.link_due.val = min stTime.stack.link.due.val stTime.stack.link.arp_due.val := by
    rw [hstkTime]; exact linkDue
  have hmedTime : (isIp = true → stTime.stack.link.medium = .Ip) ∧
      (isIp = false → stTime.stack.link.medium = .Ethernet) := by
    rw [hstkTime]; exact hmed0
  have hliveTime : Live stTime ss1 control joined := by
    rw [hss1]
    exact liveAdvanceTime start.ifaceState stTime start.sockets control joined
      related live hstkTime hmono hrelTime
  have hgenEq : ss1.config_gen = stTime.stack.config_gen := by
    rw [hss1, hstkTime]; exact steadyGen
  obtain ⟨stCfg, hcfgStep, hrun⟩ := Library.bind_ok_inv hrun
  simp only [hchgTime, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hcfgStep
  subst stCfg
  obtain ⟨gen, hgen, hrun⟩ := Library.bind_ok_inv hrun
  simp only [StackEffect.config_gen_eq] at hgen
  cases Library.ok_inj hgen
  simp only [hgenEq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hrun
  obtain ⟨⟨_, st0, ss0⟩, hprePull, hrun⟩ := Library.bind_ok_inv hrun
  obtain ⟨⟨received, stRx, devRx, ssRx⟩, hrx, hrun⟩ := Library.bind_ok_inv hrun
  obtain ⟨⟨udpEmpty, stPull, ssPull⟩, hpull, hrun⟩ := Library.bind_ok_inv hrun
  cases Library.ok_inj hrun
  obtain ⟨hreach0, hrel0, _, hnowSelf0, _, hchgSelf0, hnow0, _, hmed0p, hdue0, _,
      htbT0, htbU0, _, hlive0⟩ :=
    pull_phase_reaches_core tcp udp Live reportFailedV6 idleLink transportReports liveMaint
      (fun s1 ss1 _ hmaint hneeds _ _ _ _ => by cases Library.ok_inj (hneeds.symm.trans (noPostSync _ s1 _ ss1 hmaint)))
      prior hrelTime1 hdueTime hliveTime hprePull
  obtain ⟨frames, ctrlRx, jRx, htrace, hflag, hreachRx, hrelRx, _, hqtRx, hquRx, hnpRx, htpRx,
      hnowRx, _, hchgRx, hlastRx, _, hmedRx, hdueRx, hliveRx⟩ :=
    receive_frames_reaches isIp false driver tcp udp now Live udpEntriesLaw liveArrive
      hreach0 hrx
      (fun _ => ⟨fun h => hmed0p.trans (hmedTime.1 h), fun h => hmed0p.trans (hmedTime.2 h)⟩)
      hrel0 ⟨htbT0.trans quiet1.1, htbU0.trans quiet1.2⟩ hdue0 hlive0
  obtain ⟨hreach1, hrel1, hrelRows1, hnowSelf1, _, hchgSelf1, hnow1, _, hmed1, hdue1, hro1,
      htbT1, htbU1, hq1, hlive1⟩ :=
    pull_phase_reaches_core tcp udp Live reportFailedV6 idleLink transportReports liveMaint
      (fun s1 ss1 _ hmaint hneeds _ _ _ _ => by cases Library.ok_inj (hneeds.symm.trans (noPostSync _ s1 _ ss1 hmaint)))
      hreachRx hrelRx hdueRx hliveRx hpull
  refine ⟨frames, ctrlRx, joinedView stPull ssPull ctrlRx, htrace, hflag, hreach1,
    ⟨hrel1, hrelRows1,
     ⟨fun h => (hmed1.trans (hmedRx.trans hmed0p)).trans (hmedTime.1 h),
      fun h => (hmed1.trans (hmedRx.trans hmed0p)).trans (hmedTime.2 h)⟩,
     hnowSelf1.trans (hnowRx.trans (hnowSelf0.trans hnowEq)),
     by rw [hnow1, hlastRx, hnow0]; exact hmaxTime,
     by rw [hnow1, hlastRx, hnow0]; exact hmicTime,
     hchgSelf1.trans (hchgRx.trans (hchgSelf0.trans hchgTime)),
     hdue1, ⟨htbT1.trans hqtRx, htbU1.trans hquRx⟩, hro1, hq1, ⟨hnpRx, htpRx⟩, hlive1⟩⟩

#print axioms pull_phase_reaches
#print axioms ordinary_before_egress_prefix
#print axioms acquisition_before_egress_prefix
#print axioms poll_before_egress_prefix
#print axioms poll_before_egress_steady_reaches

end StackGlue.Poll
