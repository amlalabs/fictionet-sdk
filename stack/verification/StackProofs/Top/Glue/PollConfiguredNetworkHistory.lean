import StackProofs.Top.Glue.PollEntryAddressedConfig
import StackProofs.Top.Glue.PollInitialIface
import StackProofs.Top.Glue.PollTcpActiveNetworkHistory
import StackProofs.Top.Glue.PollUdpActiveNetworkHistory
import StackProofs.Top.Glue.PollEgressLowerReadiness
import StackProofs.Top.Glue.PollMultiPoll
import StackProofs.Top.Glue.PollIpPrepareIdleFixedPoint
import StackProofs.Top.Glue.PollScheduledTransportRetry
import StackProofs.Top.Glue.PollTerminalIdleAdapters
import StackProofs.Top.Glue.PollTransportFullOperations

/-! Network history and scheduler readiness for configured poll egress. -/

open Aeneas Aeneas.Std Result fictionet_stack
open fictionet_core
open fictionet_interface_datagrams (IpSend)
open fictionet_layer_link (MIN_FRAME)
open Machines Machines.Calls Machines.Storage
open StackDriven.Prepare (linkTakes ipTakes ipLayer networkTakes transportsTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- If both component prepares return idle directly, the native lower
writeback remains quiet at this tick once Link has settled. -/
theorem prepare_lower_both_idle_keeps_quiet
    {s : Stack R MB} {link : StackDriven.LinkState} {ip : StackDriven.IpState R MB}
    (ready : LowerStackReady s)
    (publicTime : s.last_now ≤ facade.MAX_INSTANT_MS)
    (ring : IpIcmpRingWf s.ip.host.icmp) (floor : IpPmtu6Floor s.ip.host)
    (linkIdle : linkTakes.LayerInst.prepare s.link s.last_now = ok (none, link))
    (linkFixed : linkTakes.LayerInst.prepare link s.last_now = ok (none, link))
    (ipIdle : (ipLayer R MB).prepare s.ip s.last_now = ok (none, ip)) :
    ∃ after, tx.Stack.prepare_lower s = ok (none, after) ∧ NetworkPrepareQuiet after := by
  have ran := prepare_lower_both_idle s link ip .Nothing ready.linkDue ready.linkClock ready.ipClock
    linkIdle ipIdle
  have ipFixed := (ip_prepare_idle_fixed_point_of_poll_clock publicTime ready.ipClock ring floor ipIdle).1
  exact ⟨_, ran.1, NetworkPrepareQuiet.of_fixed_points linkFixed ipFixed⟩

#print axioms prepare_lower_both_idle_keeps_quiet

local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- A native UDP Full result reserves its actual packet and replays the
denial on the configured history with the original device writeback. -/
theorem configured_udp_full_reaches_by_rows
    {deviceMtu : U32} {allowTcp : Bool} {initial : Layers} {isIp : Bool} {point : Point} {after : State}
    (rows : RowsLawful TcpRows)
    (reach : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial point.joined)
    (related : RelatedByRows TcpRows point.concrete.ifaceState point.concrete.sockets point.control point.joined)
    (second : point.concrete.ifaceState.stack.turn = .Second)
    (medium : point.concrete.ifaceState.stack.link.medium = if isIp then .Ip else .Ethernet)
    (own : isIp = true → StackDriven.Own
      (⟨point.concrete.ifaceState.stack, ⟨point.concrete.sockets.tcp.host, point.concrete.sockets.udp.udp⟩⟩ :
        StackDriven.State R MB TM B G C O UM U P Rows Addr))
    (payloadFits : isIp = true → IpPayloadFitsMtu point.concrete.ifaceState.stack.ip)
    (full : iface.egress.InterfaceOf.udp_step isIp driver tcp udp point.concrete.ifaceState now
      point.concrete.dev point.concrete.sockets = ok (.Full, after.toTuple)) :
    ∃ offset request total joined,
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined ∧
      RelatedByRows TcpRows after.ifaceState after.sockets
        { point.control with transportPending := .Upper offset request total } joined ∧
      TxDeviceTrace driver now point.concrete.dev [] after.dev := by
  let s := point.concrete.ifaceState
  let sockets := point.concrete.sockets
  have upper {unit : layer.Header (IpSend U32 Unit)} {prepared : fictionet_layer_udp.Udp UM U P Rows Addr}
      (offered : (StackGlue.udpLayer Udp).prepare sockets.udp.udp s.stack.last_now =
        ok (some unit, prepared))
      (turn : after.ifaceState.stack.turn = .Second)
      (tcpSame : after.sockets.tcp = sockets.tcp)
      (udpWritten : after.sockets.udp.udp = prepared)
      (control : Control) (holder : control.holder = point.control.holder) :
      (transportsTakes Tcp Udp).LayerInst.prepare
          (joinedView s sockets point.control).upper s.stack.last_now =
        ok (some unit, (joinedView after.ifaceState after.sockets control).upper) := by
    have selected := pair_prepare_udp_ready Tcp Udp sockets.tcp.host sockets.tcp.host sockets.udp.udp
      prepared .Second point.control.holder s.stack.last_now unit offered (by intro impossible; cases impossible)
    simp only [joinedView, show s.stack.turn = .Second from second, turn, tcpSame, udpWritten, holder]
    exact selected
  cases isIp with
  | true =>
    obtain ⟨unit, header, total, _, _, raw, back, offered, _, _, _, ipHeader, least, enabled,
      added, _, _, _, transmit, unavailable, _, written, _, _, state, socketsWrite⟩ :=
        udp_ip_step_full_operations driver tcp udp full
    let control : Control := { point.control with transportPending := .Upper header.len unit.requested total }
    have net := udp_ip_step_full_network_header point.control.networkPending medium ipHeader least enabled
      (bare_ip_offer_fits_link_of_payload_bounds (own rfl) medium (payloadFits rfl) ipHeader)
    have headerRun : (networkTakes R MB).LayerInst.header (joinedView s sockets point.control).lower unit.requested =
        ok (.Now ⟨header.len, (), 0#usize⟩, (joinedView after.ifaceState after.sockets control).lower) := by
      simpa only [joinedView, control, state] using net
    have prepared := upper offered (by rw [state]) (by rw [socketsWrite])
      (by rw [socketsWrite]) control rfl
    have noPad : ¬ total < (0#usize : Usize) := Nat.not_lt_zero _
    obtain ⟨joined, reached, kept, trace⟩ := scheduled_upper_denial_of_addressed_config_by_rows
      rows reach related prepared headerRun added
      (by simpa only [noPad, ↓reduceIte] using transmit)
      (by simpa only [noPad, ↓reduceIte] using unavailable) written
    exact ⟨header.len, unit.requested, total, joined, reached, kept, trace⟩
  | false =>
    obtain ⟨unit, header, _, _, offset, total, _, _, raw, back,
      _, _, offered, _, ipHeader, least, _, linkHeader, _, _,
      offsetSize, added, _, _, _, transmit, unavailable, _, written, _, _, state, socketsWrite⟩ :=
        udp_eth_step_full_operations driver tcp udp full
    let control : Control := { point.control with transportPending := .Upper offset unit.requested total }
    obtain ⟨_, _, net⟩ := udp_eth_step_full_network_header point.control.networkPending
      medium ipHeader least linkHeader offsetSize
    have headerRun : (networkTakes R MB).LayerInst.header (joinedView s sockets point.control).lower unit.requested =
        ok (.Now ⟨offset, (), MIN_FRAME⟩, (joinedView after.ifaceState after.sockets control).lower) := by
      simpa only [joinedView, control, state] using net
    have prepared := upper offered (by rw [state]) (by rw [socketsWrite])
      (by rw [socketsWrite]) control rfl
    obtain ⟨joined, reached, kept, trace⟩ := scheduled_upper_denial_of_addressed_config_by_rows
      rows reach related prepared headerRun added transmit unavailable written
    exact ⟨offset, unit.requested, total, joined, reached, kept, trace⟩

#print axioms configured_udp_full_reaches_by_rows

/-- A native TCP Full result reserves its actual packet and replays the
denial on the configured history with the original device writeback. -/
theorem configured_tcp_full_reaches_by_rows
    {deviceMtu : U32} {allowTcp : Bool} {initial : Layers} {isIp : Bool} {point : Point} {after : State}
    (rows : RowsLawful TcpRows)
    (reach : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial point.joined)
    (related : RelatedByRows TcpRows point.concrete.ifaceState point.concrete.sockets point.control point.joined)
    (first : point.concrete.ifaceState.stack.turn = .First)
    (medium : point.concrete.ifaceState.stack.link.medium = if isIp then .Ip else .Ethernet)
    (own : isIp = true → StackDriven.Own
      (⟨point.concrete.ifaceState.stack, ⟨point.concrete.sockets.tcp.host, point.concrete.sockets.udp.udp⟩⟩ :
        StackDriven.State R MB TM B G C O UM U P Rows Addr))
    (payloadFits : isIp = true → IpPayloadFitsMtu point.concrete.ifaceState.stack.ip)
    (full : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp point.concrete.ifaceState now
      point.concrete.dev point.concrete.sockets = ok (.Full, after.toTuple)) :
    ∃ offset request total joined,
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined ∧
      RelatedByRows TcpRows after.ifaceState after.sockets
        { point.control with transportPending := .Upper offset request total } joined ∧
      TxDeviceTrace driver now point.concrete.dev [] after.dev := by
  let s := point.concrete.ifaceState
  let sockets := point.concrete.sockets
  have upper {unit : layer.Header (IpSend U32 Unit)} {prepared : fictionet_layer_tcp.Tcp TM B G C O}
      (offered : (StackGlue.tcpLayer Tcp).prepare sockets.tcp.host s.stack.last_now =
        ok (some unit, prepared))
      (turn : after.ifaceState.stack.turn = .First)
      (tcpWritten : after.sockets.tcp.host = prepared)
      (udpSame : after.sockets.udp = sockets.udp)
      (control : Control) (holder : control.holder = point.control.holder) :
      (transportsTakes Tcp Udp).LayerInst.prepare
          (joinedView s sockets point.control).upper s.stack.last_now =
        ok (some unit, (joinedView after.ifaceState after.sockets control).upper) := by
    have selected := pair_prepare_tcp_ready Tcp Udp sockets.tcp.host prepared sockets.udp.udp
      sockets.udp.udp .First point.control.holder s.stack.last_now unit offered (by intro impossible; cases impossible)
    simp only [joinedView, show s.stack.turn = .First from first, turn, tcpWritten, udpSame, holder]
    exact selected
  cases isIp with
  | true =>
    obtain ⟨unit, header, total, _, _, raw, back, offered, _, _, ipHeader, least, enabled,
      added, _, _, _, transmit, unavailable, _, written, _, _, state, socketsWrite⟩ :=
        tcp_ip_step_full_operations driver tcp udp full
    let control : Control := { point.control with transportPending := .Upper header.len unit.requested total }
    have net := tcp_ip_step_full_network_header point.control.networkPending medium ipHeader least enabled
      (bare_ip_offer_fits_link_of_payload_bounds (own rfl) medium (payloadFits rfl) ipHeader)
    have headerRun : (networkTakes R MB).LayerInst.header (joinedView s sockets point.control).lower unit.requested =
        ok (.Now ⟨header.len, (), 0#usize⟩, (joinedView after.ifaceState after.sockets control).lower) := by
      simpa only [joinedView, control, state] using net
    have prepared := upper offered (by rw [state]) (by rw [socketsWrite])
      (by rw [socketsWrite]) control rfl
    have noPad : ¬ total < (0#usize : Usize) := Nat.not_lt_zero _
    obtain ⟨joined, reached, kept, trace⟩ := scheduled_upper_denial_of_addressed_config_by_rows
      rows reach related prepared headerRun added
      (by simpa only [noPad, ↓reduceIte] using transmit)
      (by simpa only [noPad, ↓reduceIte] using unavailable) written
    exact ⟨header.len, unit.requested, total, joined, reached, kept, trace⟩
  | false =>
    obtain ⟨unit, header, _, _, _, _, offset, total, _, _, raw, back,
      offered, _, _, ipHeader, least, _, _, linkHeader, _, _, _,
      offsetSize, added, _, _, _, transmit, unavailable, _, written, _, _, state, socketsWrite⟩ :=
        tcp_eth_step_full_operations driver tcp udp full
    let control : Control := { point.control with transportPending := .Upper offset unit.requested total }
    obtain ⟨_, _, net⟩ := tcp_eth_step_full_network_header point.control.networkPending
      medium ipHeader least linkHeader offsetSize
    have headerRun : (networkTakes R MB).LayerInst.header (joinedView s sockets point.control).lower unit.requested =
        ok (.Now ⟨offset, (), MIN_FRAME⟩, (joinedView after.ifaceState after.sockets control).lower) := by
      simpa only [joinedView, control, state] using net
    have prepared := upper offered (by rw [state]) (by rw [socketsWrite])
      (by rw [socketsWrite]) control rfl
    obtain ⟨joined, reached, kept, trace⟩ := scheduled_upper_denial_of_addressed_config_by_rows
      rows reach related prepared headerRun added transmit unavailable written
    exact ⟨offset, unit.requested, total, joined, reached, kept, trace⟩

#print axioms configured_tcp_full_reaches_by_rows

variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ Q₃ A₃ Q₄ A₄ : Type}
variable {a₃ : Api (fictionet_layer_tcp.Tcp TM B G C O) Q₃ A₃}
variable {a₄ : Api (fictionet_layer_udp.Udp UM U P Rows Addr) Q₄ A₄}
variable {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {rd₁ : PollLinkReading B₁ U₁ W₁ D₁} {b₁ : Nat}
variable {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
variable {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
variable {sz₁ : fictionet_interface_packets.Frame U32 → Nat → Prop}
variable {sz₁d : fictionet_interface_frames.Device → Nat → Prop}
variable {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
variable {bk₂ : fictionet_interface_datagrams.PortUnreachable
  (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
variable {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
variable {sz₂ : fictionet_interface_datagrams.IpSend U32 Unit → Nat → Prop}
variable {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
variable {r₃ : Rfc E₃ B₃ U₃ W₃ D₃} {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ Q₃ A₃} {b₃ : Nat}
variable {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ → List (PollTcpEv Q₃ A₃) → Prop}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄} {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ Q₄ A₄} {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List (PollUdpEv Q₄ A₄) → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}
variable {initial : Joined R MB TM UM B G C O U P Rows Addr}

/-- The bound on the native scheduler clocks and the joined Link/IP history. -/
abbrev ConfiguredNetworkLive
    (linkRel : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop)
    (ipRel : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop)
    (stack : Stack R MB) (network : Network R MB) : Prop :=
  LowerStackReady stack ∧ ∃ history, ChainInv linkTakes (ipTakes R MB)
    (fun state h => ∃ log, linkRel state log h) (fun state h => ∃ log, ipRel state log h) network history

/-- Combine native scheduler readiness with the component histories of the
same joined point. -/
theorem LayerStatesLive.configuredNetworkLive
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {joined : Joined R MB TM UM B G C O U P Rows Addr} {stack : Stack R MB}
    (live : LayerStatesLive bundle joined) (ready : LowerStackReady stack) :
    ConfiguredNetworkLive Rel₁ Rel₂ stack joined.lower := by
  obtain ⟨_, _, _, ⟨history, lowerLive, _⟩, _, _⟩ := live.outerInv
  exact ⟨ready, history, lowerLive⟩

/-- The actual interface constructor supplies native readiness for the
initialized joined network history. -/
theorem configured_network_live_of_iface_new
    {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {dev dev' : D} {s : iface.InterfaceOf R MB}
    {ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {bundleInitial : Layers}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (created : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (seed : LayerStatesLive bundle (joinedView s ss initControl) := by exact layerStatesLive_start) :
    ConfiguredNetworkLive Rel₁ Rel₂ s.stack (joinedView s ss initControl).lower := by
  have facts := iface_new_initial_facts driver address linkSources ports ipv4Ids dev dev' now s created
  have own := facts.own ⟨ss.tcp.host, ss.udp.udp⟩
  exact seed.configuredNetworkLive
    ⟨own.link_due, own.link_clock.trans (Nat.min_le_left _ _), own.ip_clock⟩

/-- The exact configured receive prefix supplies the network history at
egress entry from the joined reach and the native readiness transfer. -/
theorem configured_network_live_after_prefix
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {deviceMtu : U32}
    (extract : ∀ {joined}, PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial joined →
      LayerStatesLive bundle joined)
    {start : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {input : PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr}
    {timestamp : time.Instant} {joined : Joined R MB TM UM B G C O U P Rows Addr}
    (keepsReady : LowerStackReady start.ifaceState.stack →
      pollBeforeEgress driver tcp udp start timestamp = ok input → LowerStackReady input.state.ifaceState.stack)
    (ready : LowerStackReady start.ifaceState.stack)
    (run : pollBeforeEgress driver tcp udp start timestamp = ok input)
    (reached : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial joined) :
    ConfiguredNetworkLive Rel₁ Rel₂ input.state.ifaceState.stack joined.lower :=
  (extract reached).configuredNetworkLive (keepsReady ready run)

/-- Discharge the configured history builder's lower-step input using the
native buffer grant and readiness contracts. -/
theorem configured_lower_step_replay
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (deviceGrant : ExactTxGrant driver now)
    (keepsReady : ∀ {s s' : Stack R MB} {dev dev' : D} {answer : iface.Went},
      LowerStackReady s →
      iface.egress.InterfaceOf.lower_step driver s now dev = ok (answer, s', dev') →
      LowerStackReady s')
    (point : Point) (answer : iface.Went) (stack : Stack R MB) (dev : D)
    (live : UdpNetworkLiveEgressPoint tcp udp (ConfiguredNetworkLive Rel₁ Rel₂) point)
    (step : iface.egress.InterfaceOf.lower_step driver point.concrete.ifaceState.stack now
      point.concrete.dev = ok (answer, stack, dev)) :
    ∃ control joined output,
      let next : Point := ⟨{ point.concrete with
        ifaceState := { point.concrete.ifaceState with stack }, dev }, control, joined⟩
      LowerCall driver now Tcp udp.fictionet_layer_udpmemoryMemoryInst point answer output next ∧
      RelatedByRows TcpRows next.concrete.ifaceState next.concrete.sockets next.control next.joined ∧
      ConfiguredNetworkLive Rel₁ Rel₂ stack joined.lower := by
  obtain ⟨ready, _, network⟩ := live.2
  obtain ⟨control, joined, output, call, kept, written⟩ :=
    lower_step_replay_of_network_history (bundle := bundle) network live.1.1 ready sizeBound
      (deviceTransmitExact_of_exactTxGrant point.concrete.dev deviceGrant) step
  exact ⟨control, joined, output, call, kept, keepsReady ready step, written⟩

#print axioms LayerStatesLive.configuredNetworkLive
#print axioms configured_network_live_of_iface_new
#print axioms configured_network_live_after_prefix
#print axioms configured_lower_step_replay

/-- Assemble the native lower replay and both transport outcomes on the
same Link/IP history. -/
theorem configured_egress_history_of_native_steps
    {deviceMtu : U32} {allowTcp : Bool} {isIp udpEmpty tcpIdle : Bool} {stackReady : Stack R MB → Prop}
    {bundleInitial : Joined R MB TM UM B G C O U P Rows Addr}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun req n => n = req.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (udpHooks : UdpActiveNetworkHooks driver now bundle isIp stackReady)
    (stackExpires : StackReadyExpires stackReady)
    (keepsLowerReady : ∀ {s s' : Stack R MB} {dev dev' : D} {answer : iface.Went},
      stackReady s →
      iface.egress.InterfaceOf.lower_step driver s now dev = ok (answer, s', dev') →
      stackReady s')
    (tcpOutcome : ∀ {dev0 : D}, TcpActiveOutcomeAtCursor driver now tcp udp
      (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial
      (UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂ stackReady)) isIp dev0)
    (udpReplay : ∀ {dev0 : D}, UdpStepOutcomeAtCursor driver now tcp udp
      (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial
      (UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂ stackReady)) isIp dev0) :
    EgressHistorySpec driver now tcp udp isIp udpEmpty tcpIdle (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      initial (UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂ stackReady)) := by
  refine egress_history_of_addressed_config_with_network udpHooks.tcpRows udpHooks.udpRows
    (networkExpires_of_ready bundle.expires₂ stackExpires) ?_ tcpOutcome udpReplay
  intro point answer stack dev live step
  obtain ⟨⟨history, network⟩, ready⟩ := live.2
  have frameBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max :=
    Nat.le_trans (Nat.le_add_right _ _) udpHooks.frameBound
  obtain ⟨control, joined, output, call, related, written⟩ :=
    lower_step_replay_of_network_history (bundle := bundle) (history := history) network live.1.1
      (udpHooks.toLowerReady ready) frameBound
      (deviceTransmitExact_of_exactTxGrant point.concrete.dev udpHooks.exactTx) step
  exact ⟨control, joined, output, call, related, written, keepsLowerReady ready step⟩

#print axioms configured_egress_history_of_native_steps

/-- Consume any recorded lower writeback and settle one native transport
denial with its prepared reservation and original device loan return. -/
theorem configured_full_outcome_at_cursor
    {deviceMtu : U32} {allowTcp : Bool} {isIp : Bool} {stackReady : Stack R MB → Prop}
    {bundleInitial : Joined R MB TM UM B G C O U P Rows Addr}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun req n => n = req.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    {dev0 : D} {start after : State} {turn : layer.Turn}
    (extract : ∀ {s}, PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial s →
      LayerStatesLive bundle s)
    (hooks : UdpActiveNetworkHooks driver now bundle isIp stackReady)
    (keepsTcpReady : TcpStepKeepsStackReady isIp driver tcp udp now stackReady)
    (keepsUdpReady : UdpStepKeepsStackReady isIp driver tcp udp now stackReady)
    (cursor : EgressCursor driver now tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial
      (UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂ stackReady)) dev0 start)
    (full : (match turn with
      | .First => iface.egress.InterfaceOf.tcp_step isIp driver tcp udp start.ifaceState now start.dev start.sockets
      | .Second => iface.egress.InterfaceOf.udp_step isIp driver tcp udp start.ifaceState now start.dev start.sockets) =
        ok (.Full, after.toTuple)) :
    TurnHistoryOutcome driver now tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial
      (UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂ stackReady)) dev0 .Full after := by
  obtain ⟨point, _, rfl, reach, tx, live⟩ :=
    egress_idle_cursor_exact_of_schedule (fun ran => with_addressed_config_api ran allowTcp) cursor
  let selected := point.chooseTransport turn
  have selectedReach : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial selected.joined :=
    reach.append ((choose_transport_reaches .start point.concrete.ifaceState.stack.last_now turn).withTransportIdleCalls)
  have selectedRelated : RelatedByRows TcpRows selected.concrete.ifaceState selected.concrete.sockets
      selected.control selected.joined := live.1.1.chooseTransport turn
  obtain ⟨⟨linkLog, linkHistory, linkLive⟩, ⟨ipLog, ipHistory, ipLive⟩⟩ :=
    link_ip_live_of_networkChainHistory live.1.1 live.2.1
  have medium := hooks.linkMedium linkLive
  have payloadFits (bare : isIp = true) := hooks.ipPayloadFits bare ipLive
  have own (bare : isIp = true) : StackDriven.Own
      (⟨selected.concrete.ifaceState.stack,
        ⟨selected.concrete.sockets.tcp.host, selected.concrete.sockets.udp.udp⟩⟩ :
          StackDriven.State R MB TM B G C O UM U P Rows Addr) := by
    have native := own_of_udp_ready_point (ready := point.concrete) hooks live.2.2
      ⟨linkLog, linkHistory, linkLive⟩ ⟨ipLog, ipHistory, ipLive⟩ bare
    exact ⟨native.link_due, native.link_clock, native.ip_fits_link, native.ip_clock⟩
  have replay : ∃ offset request total joined,
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined ∧
      RelatedByRows TcpRows after.ifaceState after.sockets
        { selected.control with transportPending := .Upper offset request total } joined ∧
      TxDeviceTrace driver now selected.concrete.dev [] after.dev := by
    cases turn with
    | First =>
      have offered : ∃ unit prepared, (StackGlue.tcpLayer Tcp).prepare point.concrete.sockets.tcp.host
          point.concrete.ifaceState.stack.last_now = ok (some unit, prepared) := by
        cases isIp with
        | true =>
          obtain ⟨unit, _, _, prepared, _, _, _, ran, _⟩ := tcp_ip_step_full_operations driver tcp udp full
          exact ⟨unit, prepared, ran⟩
        | false =>
          obtain ⟨unit, _, _, _, _, _, _, _, prepared, _, _, _, ran, _⟩ :=
            tcp_eth_step_full_operations driver tcp udp full
          exact ⟨unit, prepared, ran⟩
      obtain ⟨_, _, offered⟩ := offered
      have denied := (tcp_step_with_preferred_turn (udp := udp) isIp driver point.concrete.ifaceState now
        point.concrete.dev point.concrete.sockets offered).trans full
      exact configured_tcp_full_reaches_by_rows (point := selected) hooks.tcpRows selectedReach
        selectedRelated rfl medium own payloadFits denied
    | Second =>
      have offered : ∃ unit prepared, (StackGlue.udpLayer Udp).prepare point.concrete.sockets.udp.udp
          point.concrete.ifaceState.stack.last_now = ok (some unit, prepared) := by
        cases isIp with
        | true =>
          obtain ⟨unit, _, _, prepared, _, _, _, ran, _⟩ := udp_ip_step_full_operations driver tcp udp full
          exact ⟨unit, prepared, ran⟩
        | false =>
          obtain ⟨unit, _, _, _, _, _, prepared, _, _, _, _, _, ran, _⟩ :=
            udp_eth_step_full_operations driver tcp udp full
          exact ⟨unit, prepared, ran⟩
      obtain ⟨_, _, offered⟩ := offered
      have denied := (udp_step_with_preferred_turn (ready := point.concrete) isIp offered).trans full
      exact configured_udp_full_reaches_by_rows (point := selected) hooks.tcpRows selectedReach
        selectedRelated rfl medium own payloadFits denied
  obtain ⟨offset, request, total, joined, reached, kept, device⟩ := replay
  have post : PrefixUdp Udp after.sockets.udp.count after.sockets.udp.udp ∧ stackReady after.ifaceState.stack := by
    cases turn with
    | First => exact ⟨tcp_step_keeps_prefixUdp live.1.2 full,
        keepsTcpReady (by intro impossible; cases impossible) live.2.2 full⟩
    | Second => exact ⟨udp_step_keeps_prefixUdp hooks.udpRows live.1.2 full,
        keepsUdpReady (by intro impossible; cases impossible) live.2.2 full⟩
  exact .settled (pt := ⟨after, { selected.control with transportPending := .Upper offset request total }, joined⟩)
    (by intro impossible; cases impossible) reached (tx.append device) ⟨⟨kept, post.1⟩,
      ⟨networkChainHistory_of_layerStatesLive (extract reached), post.2⟩⟩

#print axioms configured_full_outcome_at_cursor

/-- Settle a native transport retry from either cursor position. The
transport writeback is already reached when the next lower call arrives. -/
theorem configured_retry_outcome_at_cursor
    {deviceMtu : U32} {allowTcp : Bool} {isIp : Bool} {stackReady : Stack R MB → Prop}
    {bundleInitial : Joined R MB TM UM B G C O U P Rows Addr}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun req n => n = req.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    {dev0 : D} {start after : State} {turn : layer.Turn}
    (extract : ∀ {s}, PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial s →
      LayerStatesLive bundle s)
    (hooks : UdpActiveNetworkHooks driver now bundle isIp stackReady)
    (keepsTcpReady : TcpStepKeepsStackReady isIp driver tcp udp now stackReady)
    (keepsUdpReady : UdpStepKeepsStackReady isIp driver tcp udp now stackReady)
    (cursor : EgressCursor driver now tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial
      (UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂ stackReady)) dev0 start)
    (retry : (match turn with
      | .First => iface.egress.InterfaceOf.tcp_step isIp driver tcp udp start.ifaceState now start.dev start.sockets
      | .Second => iface.egress.InterfaceOf.udp_step isIp driver tcp udp start.ifaceState now start.dev start.sockets) =
        ok (.Retry, after.toTuple)) :
    TurnHistoryOutcome driver now tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial
      (UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂ stackReady)) dev0 .Retry after := by
  obtain ⟨point, _, rfl, reach, tx, live⟩ :=
    egress_idle_cursor_exact_of_schedule (fun ran => with_addressed_config_api ran allowTcp) cursor
  let selected := point.chooseTransport turn
  have selectedReach : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial selected.joined :=
    reach.append ((choose_transport_reaches .start point.concrete.ifaceState.stack.last_now turn).withTransportIdleCalls)
  have selectedRelated := live.1.1.chooseTransport turn
  obtain ⟨_, ⟨_, _, ipLive⟩⟩ := link_ip_live_of_networkChainHistory live.1.1 live.2.1
  have headerBound (_ : isIp = false) (req) (header : layer.Header (fictionet_interface_packets.Frame U32))
      (ready : (ipLayer R MB).header point.concrete.ifaceState.stack.ip req =
        ok (.Now header, point.concrete.ifaceState.stack.ip)) : header.len.val ≤ U32.max := by
    obtain ⟨_, _, ran, _, _, bounded, _⟩ := bundle.m₂.header req ipLive
    exact (bounded header (Library.ok_pair_inj (ran.symm.trans ready)).1).1.trans hooks.ipHeaderBound
  obtain ⟨device, ran⟩ := scheduled_upper_retry_of_native_step (turn := turn) point.control retry headerBound
  obtain ⟨joined, reached, related⟩ :=
    scheduled_upper_retry_of_addressed_config_by_rows hooks.tcpRows selectedReach selectedRelated ran
  have post : PrefixUdp Udp after.sockets.udp.count after.sockets.udp.udp ∧ stackReady after.ifaceState.stack := by
    cases turn with
    | First => exact ⟨tcp_step_keeps_prefixUdp live.1.2 retry,
        keepsTcpReady (by intro impossible; cases impossible) live.2.2 retry⟩
    | Second => exact ⟨udp_step_keeps_prefixUdp hooks.udpRows live.1.2 retry,
        keepsUdpReady (by intro impossible; cases impossible) live.2.2 retry⟩
  let mid : Point := ⟨after, { selected.control with transportPending := .Nothing }, joined⟩
  exact .retry (preRetry := mid) (mid := mid) reached (device ▸ tx)
    (retryHandoff_of_scheduled_lower (fun ran => with_addressed_config_api ran allowTcp))
    ⟨⟨related, post.1⟩, ⟨networkChainHistory_of_layerStatesLive (extract reached), post.2⟩⟩

#print axioms configured_retry_outcome_at_cursor

/-- Replay every configured egress branch from its native cursor and writeback. -/
theorem configured_egress_history_of_scheduled_sends
    {deviceMtu : U32} {allowTcp : Bool} {isIp udpEmpty tcpIdle : Bool} {stackReady : Stack R MB → Prop}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer}
    {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
      List (PollTcpEv TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer) → Prop}
    {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
    {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer}
    {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ →
      List (PollUdpEv UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer) → Prop}
    {bundleInitial : Joined R MB TM UM B G C O U P Rows Addr}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun req n => n = req.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (extract : ∀ {s}, PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial s →
      LayerStatesLive bundle s)
    (tcpHooks : TcpActiveNetworkHooks driver now tcp udp isIp bundle stackReady)
    (udpHooks : UdpActiveNetworkHooks driver now bundle isIp stackReady)
    (stackExpires : StackReadyExpires stackReady)
    (keepsLowerReady : ∀ {s s' : Stack R MB} {dev dev' : D} {answer : iface.Went},
      stackReady s →
      iface.egress.InterfaceOf.lower_step driver s now dev = ok (answer, s', dev') →
      stackReady s')
    (keepsTcpReady : TcpStepKeepsStackReady isIp driver tcp udp now stackReady)
    (keepsUdpReady : UdpStepKeepsStackReady isIp driver tcp udp now stackReady) :
    EgressHistorySpec driver now tcp udp isIp udpEmpty tcpIdle (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      initial (UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂ stackReady)) := by
  refine configured_egress_history_of_native_steps udpHooks stackExpires keepsLowerReady ?_ ?_
  · intro _ start after went cursor active step
    cases went with
    | Sent => exact tcp_sent_outcome_at_cursor_of_addressed_config extract tcpHooks keepsTcpReady cursor step
    | Nothing => exact (active rfl).elim
    | Full =>
      exact configured_full_outcome_at_cursor (turn := .First) extract udpHooks keepsTcpReady keepsUdpReady cursor step
    | Retry =>
      exact configured_retry_outcome_at_cursor (turn := .First) extract udpHooks keepsTcpReady keepsUdpReady cursor step
  · intro _ ready after went cursor step
    cases went with
    | Sent =>
      exact udp_sent_outcome_at_cursor_with_network
        (fun run => (run.withAcquireCalls.withSocketSyncCalls allowTcp).withRoutesCalls)
        udpHooks keepsUdpReady extract cursor step
    | Full =>
      exact configured_full_outcome_at_cursor (turn := .Second) extract udpHooks keepsTcpReady keepsUdpReady cursor step
    | Nothing =>
      exact udp_step_nothing_outcome_of_addressed_config udpHooks.udpRows cursor step
    | Retry =>
      exact configured_retry_outcome_at_cursor (turn := .Second) extract udpHooks keepsTcpReady keepsUdpReady cursor step

#print axioms configured_egress_history_of_scheduled_sends

/-- The native lower, TCP, and UDP proofs discharge all three readiness
transfers and preserve the public poll clock bound through each step. -/
theorem configured_egress_history_of_bounded_native_steps
    {deviceMtu : U32} {isIp udpEmpty tcpIdle : Bool}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun req n => n = req.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    (extract : ∀ {s}, PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial s →
      LayerStatesLive bundle s)
    (tcpHooks : TcpActiveNetworkHooks driver now tcp udp isIp bundle
      (fun stack => LowerStackReady stack ∧ stack.last_now ≤ facade.MAX_INSTANT_MS))
    (udpHooks : UdpActiveNetworkHooks driver now bundle isIp
      (fun stack => LowerStackReady stack ∧ stack.last_now ≤ facade.MAX_INSTANT_MS))
    (exactLowerQuiet : ExactLowerQuiet (D := D) tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial
      (UdpNetworkLiveEgressPoint (D := D) tcp udp (NetworkReadyHistory Rel₁ Rel₂
        (fun stack => LowerStackReady stack ∧ stack.last_now ≤ facade.MAX_INSTANT_MS)))) :
    EgressHistorySpec driver now tcp udp isIp udpEmpty tcpIdle (openPollAddressedConfigApi tcp udp deviceMtu)
      initial (UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂
        (fun stack => LowerStackReady stack ∧ stack.last_now ≤ facade.MAX_INSTANT_MS))) := by
  refine configured_egress_history_of_native_steps udpHooks boundedReady_expires ?_
    (fun {_} => TcpActiveReplayAtCursor.activeOutcome
      (tcpActiveReplayAtCursor_of_addressed_config_with_network extract tcpHooks ?_ exactLowerQuiet))
    (fun {_} => udpStepOutcomeAtCursor_of_addressed_config_with_network udpHooks
      ?_ extract exactLowerQuiet)
  · intro _ _ _ _ _ ready step
    obtain ⟨kept, clock⟩ := lower_step_keeps_ready step ready.1
    exact ⟨kept, clock.symm ▸ ready.2⟩
  · intro _ _ _ _ ready step
    obtain ⟨kept, _, clock⟩ := tcp_step_keeps_ready isIp driver tcp udp step ready.1
    exact ⟨kept, clock.symm ▸ ready.2⟩
  · intro _ _ _ _ ready step
    obtain ⟨kept, _, clock⟩ := udp_step_keeps_ready isIp driver tcp udp step ready.1
    exact ⟨kept, clock.symm ▸ ready.2⟩

#print axioms configured_egress_history_of_bounded_native_steps

/-- The initialized joined state has the same bounded native readiness
required by the configured egress replay. -/
theorem configured_bounded_network_live_of_iface_new
    {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {dev dev' : D} {s : iface.InterfaceOf R MB}
    {ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {bundleInitial : Layers}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (created : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (seed : LayerStatesLive bundle (joinedView s ss initControl) := by exact layerStatesLive_start) :
    NetworkReadyHistory Rel₁ Rel₂ (fun stack => LowerStackReady stack ∧ stack.last_now ≤ facade.MAX_INSTANT_MS)
      s.stack (joinedView s ss initControl).lower := by
  have live := configured_network_live_of_iface_new (bundle := bundle) created seed
  have facts := iface_new_initial_facts driver address linkSources ports ipv4Ids dev dev' now s created
  exact ⟨live.2, live.1, facts.ifaceInvariants.lastNowLeMax⟩

/-- The native prefix gives the joined network history, the bounded clock,
and the socket facts on the actual egress point. -/
theorem configured_bounded_egress_point_after_prefix
    {deviceMtu : U32} {allowTcp : Bool}
    {start : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {input : PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr}
    {timestamp : time.Instant} {startControl control : Control}
    {joined : Joined R MB TM UM B G C O U P Rows Addr}
    {bundleInitial : Joined R MB TM UM B G C O U P Rows Addr}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (extract : ∀ {final}, PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial final →
      LayerStatesLive bundle final)
    (ready : LowerStackReady start.ifaceState.stack)
    (run : pollBeforeEgress driver tcp udp start timestamp = ok input)
    (reached : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined)
    (entry : EgressEntryByRows tcp udp input startControl control joined) :
    UdpNetworkLiveEgressPoint tcp udp
      (NetworkReadyHistory Rel₁ Rel₂ (fun stack => LowerStackReady stack ∧ stack.last_now ≤ facade.MAX_INSTANT_MS))
      ⟨input.state, control, joined⟩ := by
  have kept := (poll_before_egress_keeps_ready driver tcp udp run ready).1
  have live := (extract reached).configuredNetworkLive kept
  exact ⟨entry.live, live.2, kept, entry.ifaceInv.lastNowLeMax⟩

#print axioms configured_bounded_network_live_of_iface_new
#print axioms configured_bounded_egress_point_after_prefix

/-- A pull phase keeps the bounded network history of the egress loop. -/
theorem configured_bounded_pull_enters
    {deviceMtu : U32} {allowTcp : Bool} {initial bundleInitial : Joined R MB TM UM B G C O U P Rows Addr}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    {cx : iface.context.Context}
    (tcpRows : RowsLawful TcpRows)
    (udpRows : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (extract : ∀ {final}, PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial final →
      LayerStatesLive bundle final)
    (contextMtu : allowTcp = false → cx.device_ip_mtu = deviceMtu)
    (admitSync : ConfiguredSyncAdmission tcp udp deviceMtu allowTcp initial) :
    PullEnters (D := D) tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial cx
      (UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂
        (fun stack => LowerStackReady stack ∧ stack.last_now ≤ facade.MAX_INSTANT_MS)))
      (UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂
        (fun stack => LowerStackReady stack ∧ stack.last_now ≤ facade.MAX_INSTANT_MS))) := by
  intro point _ _ _ ⟨⟨rows, udpReady⟩, _, ready, max⟩ same reached pulled
  obtain ⟨final, reached, rows, udpReady, -, -, -, clock, -⟩ :=
    pull_phase_reaches_in_addressed_config_by_rows tcpRows udpRows reached rows udpReady ready.linkDue pulled
      (same ▸ contextMtu) admitSync
  have kept := (pull_phase_keeps_ready tcp udp pulled ready).1
  exact ⟨⟨_, _, final⟩, rfl, reached, ⟨rows, udpReady⟩, ((extract reached).configuredNetworkLive kept).2, kept,
    clock.symm ▸ max⟩

/-- Use bounded native network history in the real per-poll receipts, from
the configured prefix through egress and the closing sweep. -/
def PollStepReceiptsOf.of_bounded_configured_network
    {deviceMtu : U32}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun req n => n = req.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    (tcpRows : RowsLawful TcpRows)
    (udpRows : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (extract : ∀ {joined}, PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial joined →
      LayerStatesLive bundle joined)
    (tcpHooks : ∀ {start : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
      {timestamp : time.Instant} {input : PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr},
      pollBeforeEgress driver tcp udp start timestamp = ok input →
      TcpActiveNetworkHooks driver input.now tcp udp input.isIp bundle
        (fun stack => LowerStackReady stack ∧ stack.last_now ≤ facade.MAX_INSTANT_MS))
    (udpHooks : ∀ {start : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
      {timestamp : time.Instant} {input : PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr},
      pollBeforeEgress driver tcp udp start timestamp = ok input →
      UdpActiveNetworkHooks driver input.now bundle input.isIp
        (fun stack => LowerStackReady stack ∧ stack.last_now ≤ facade.MAX_INSTANT_MS))
    (exactLowerQuiet : ∀ {start : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
      {timestamp : time.Instant} {input : PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr},
      pollBeforeEgress driver tcp udp start timestamp = ok input →
      ExactLowerQuiet (D := D) tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial
        (UdpNetworkLiveEgressPoint (D := D) tcp udp (NetworkReadyHistory Rel₁ Rel₂
          (fun stack => LowerStackReady stack ∧ stack.last_now ≤ facade.MAX_INSTANT_MS)))) :
    PollStepReceiptsOf driver tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial
      (fun s sockets _ joined => PrefixUdp.socketReady udp sockets ∧
        NetworkReadyHistory Rel₁ Rel₂ (fun stack => LowerStackReady stack ∧ stack.last_now ≤ facade.MAX_INSTANT_MS)
          s.stack joined.lower) :=
  PollStepReceiptsOf.of_configured_prefix_with_network tcpRows udpRows entries
    (fun state run reached entry =>
      (configured_bounded_egress_point_after_prefix extract state.startLive.2.2.1 run reached entry).2)
    (fun _ run =>
      configured_egress_history_of_bounded_native_steps extract (tcpHooks run) (udpHooks run) (exactLowerQuiet run))
    (fun _ _ => configured_bounded_pull_enters tcpRows udpRows extract nofun fun {_ _ _ _} _ _ _ => .inl rfl)

/-- Use the scheduled transport outcomes from the public poll prefix
through egress and the closing sweep. -/
def PollStepReceiptsOf.of_bounded_configured_scheduled_network
    {deviceMtu : U32} {allowTcp : Bool}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer}
    {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
      List (PollTcpEv TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer) → Prop}
    {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
    {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer}
    {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ →
      List (PollUdpEv UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer) → Prop}
    {bundleInitial : Joined R MB TM UM B G C O U P Rows Addr}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun req n => n = req.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (tcpRows : RowsLawful TcpRows)
    (udpRows : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (extract : ∀ {joined}, PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined →
      LayerStatesLive bundle joined)
    (hooks : ∀ {start : State} {timestamp : time.Instant}
      {input : PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr}
      {control : Control} {joined : Layers},
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
        (ConfiguredPollLive udp deviceMtu allowTcp
          (NetworkReadyHistory Rel₁ Rel₂ (fun stack => LowerStackReady stack ∧ stack.last_now ≤ facade.MAX_INSTANT_MS))) initial start.ifaceState start.sockets control joined →
      pollBeforeEgress driver tcp udp start timestamp = ok input →
      TcpActiveNetworkHooks driver input.now tcp udp input.isIp bundle
        (fun stack => LowerStackReady stack ∧ stack.last_now ≤ facade.MAX_INSTANT_MS) ∧
      UdpActiveNetworkHooks driver input.now bundle input.isIp
        (fun stack => LowerStackReady stack ∧ stack.last_now ≤ facade.MAX_INSTANT_MS))
    (admitSync : ConfiguredSyncAdmission tcp udp deviceMtu allowTcp initial := by
      exact fun {_ _ _ _} _ _ _ => .inl rfl) :
    PollStepReceiptsOf driver tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial
      (ConfiguredPollLive udp deviceMtu allowTcp
        (NetworkReadyHistory Rel₁ Rel₂ (fun stack => LowerStackReady stack ∧ stack.last_now ≤ facade.MAX_INSTANT_MS))) :=
  PollStepReceiptsOf.of_configured_prefix_with_network tcpRows udpRows entries
    (fun state run reached entry =>
      (configured_bounded_egress_point_after_prefix extract (WithPollContext.ready state.startLive).2.2.1 run reached entry).2)
    (fun {_ _ input _ _ _ _} state run => by
      obtain ⟨tcpHooks, udpHooks⟩ := hooks state run
      refine configured_egress_history_of_scheduled_sends extract tcpHooks udpHooks boundedReady_expires ?_ ?_ ?_
      · intro _ _ _ _ _ ready step
        obtain ⟨kept, clock⟩ := lower_step_keeps_ready step ready.1
        exact ⟨kept, clock.symm ▸ ready.2⟩
      · intro _ _ _ _ ready step
        obtain ⟨kept, _, clock⟩ := tcp_step_keeps_ready input.isIp driver tcp udp step ready.1
        exact ⟨kept, clock.symm ▸ ready.2⟩
      · intro _ _ _ _ ready step
        obtain ⟨kept, _, clock⟩ := udp_step_keeps_ready input.isIp driver tcp udp step ready.1
        exact ⟨kept, clock.symm ▸ ready.2⟩)
    (fun state run => configured_bounded_pull_enters tcpRows udpRows extract
      ((poll_before_egress_settles run).1 ▸ WithPollContext.context state.startLive) admitSync) admitSync

#print axioms PollStepReceiptsOf.of_bounded_configured_scheduled_network
#print axioms PollStepReceiptsOf.of_bounded_configured_network

end StackGlue.Poll
