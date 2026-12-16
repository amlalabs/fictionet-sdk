import StackProofs.Top.Glue.PollAdmittedClockTransportFull
import StackProofs.Top.Glue.PollNativeTransportSentEmission

/-! Successful native transport sends over the admitted poll history. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend)
open StackDriven.Prepare (ipLayer networkTakes transportsTakes)
open StackGlue (tcpLayer udpLayer)
open Machines Machines.Calls Machines.Storage
open StackDriven.Prepare (chainPrepare ifacePrepare ifaceEmit)
open StackIpTold (ipLessonCall ipLessonAnswer)
open StackHeadlineJoin (ipUpRouted)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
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
variable {sz₂ : IpSend U32 Unit → Nat → Prop}
variable {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
variable {r₃ : Rfc E₃ B₃ U₃ W₃ D₃} {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ Q₃ A₃} {b₃ : Nat}
variable {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ → List (PollTcpEv Q₃ A₃) → Prop}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄} {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ Q₄ A₄} {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List (PollUdpEv Q₄ A₄) → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}
variable {bundleInitial : Joined R MB TM UM B G C O U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "rowOps" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "udpRowOps" =>
  udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst
local notation "Bundle" =>
  AdmittedClockJoinedBundle R MB tcp udp a₃ a₄
    r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
    r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial

/-- Replay the actual prepared native transport and its device transmit
before interpreting the resulting bytes in the joined protocol history. -/
theorem native_transport_sent_at_point
    {isIp : Bool} {now : time.Instant} {point : Point} {after : State} {turn : layer.Turn}
    {linkLog : List E₁} {linkHist : List PollLinkEv} {ipLog : List E₂} {ipHist : List PollIpEv}
    (tcpRows : RowsLawful rowOps)
    (related : RelatedByRows rowOps point.concrete.ifaceState point.concrete.sockets point.control point.joined)
    (ready : AdmittedNativePollReady udp point.concrete.ifaceState point.concrete.sockets)
    (linkLive : Rel₁ point.concrete.ifaceState.stack.link linkLog linkHist)
    (ipLive : Rel₂ point.concrete.ifaceState.stack.ip ipLog ipHist)
    (linkMedium : ∀ {link log history}, Rel₁ link log history → link.medium = if isIp then .Ip else .Ethernet)
    (ipPayloadFits : isIp = true → ∀ {ip log history}, Rel₂ ip log history → IpPayloadFitsMtu ip)
    (bareIpMtus : isIp = true → ∀ {link ip l₁ h₁ l₂ h₂}, link.medium = .Ip →
      Rel₁ link l₁ h₁ → Rel₂ ip l₂ h₂ →
      link.device_mtu.val = ip.host.config.mtu.val ∧ link.nd.link_mtu.val = ip.host.config.mtu.val)
    (ethCoherent : ∀ {link : StackDriven.LinkState} {log : List E₁} {history : List PollLinkEv},
      link.medium = fictionet_layer_link.Medium.Ethernet →
      Rel₁ link log history → LinkLayerArp.LinkCoherent link)
    (exactGrant : ExactTxGrant driver now)
    (step : (match turn with
      | .First => iface.egress.InterfaceOf.tcp_step isIp driver tcp udp point.concrete.ifaceState now
          point.concrete.dev point.concrete.sockets
      | .Second => iface.egress.InterfaceOf.udp_step isIp driver tcp udp point.concrete.ifaceState now
          point.concrete.dev point.concrete.sockets) = ok (.Sent, after.toTuple)) :
    let selected := point.chooseTransport turn
    ∃ joined op frame,
      NativeTransportEmission (tcp := tcp) (udp := udp) selected.joined joined
        point.concrete.ifaceState.stack.last_now frame ∧
      RelatedByRows rowOps after.ifaceState after.sockets { selected.control with transportPending := .Nothing } joined ∧
      TxDeviceTrace driver now point.concrete.dev [op] after.dev := by
  dsimp only
  let selected := point.chooseTransport turn
  have selectedRows := related.chooseTransport turn
  have actualCap := Nat.lt_of_le_of_lt ready.lastNowLeMax max_instant_lt_u64_max
  have medium : point.concrete.ifaceState.stack.link.medium = if isIp then .Ip else .Ethernet :=
    linkMedium (link := point.concrete.ifaceState.stack.link) linkLive
  have bareOwn (bare : isIp = true) : StackDriven.Own
      (⟨selected.concrete.ifaceState.stack,
        ⟨selected.concrete.sockets.tcp.host, selected.concrete.sockets.udp.udp⟩⟩ :
          StackDriven.State R MB TM B G C O UM U P Rows Addr) := by
    refine ⟨ready.lowerReady.linkDue, ?_, fun media => bareIpMtus bare media linkLive ipLive,
      ready.lowerReady.ipClock⟩
    change point.concrete.ifaceState.stack.link.now.val ≤ callTime point.concrete.ifaceState.stack.last_now
    rw [callTime_eq_val_of_lt_max actualCap]
    exact ready.lowerReady.linkClock
  have coherent (eth : isIp = false) : LinkLayerArp.LinkCoherent point.concrete.ifaceState.stack.link :=
    ethCoherent (by simpa only [eth, Bool.false_eq_true, ↓reduceIte] using medium) linkLive
  have exactDev : DeviceTransmitExact driver point.concrete.dev now :=
    deviceTransmitExact_of_exactTxGrant point.concrete.dev exactGrant
  cases turn with
  | First =>
    have offered : ∃ unit written, (tcpLayer Tcp).prepare point.concrete.sockets.tcp.host
        point.concrete.ifaceState.stack.last_now = ok (some unit, written) := by
      cases isIp with
      | true =>
        obtain ⟨unit, _, _, written, _, _, _, prepared, _⟩ := tcp_ip_step_sent_operations driver tcp udp step
        exact ⟨unit, written, prepared⟩
      | false =>
        obtain ⟨unit, _, _, _, _, _, written, _, _, _, prepared, _⟩ :=
          tcp_eth_step_sent_operations driver tcp udp step
        exact ⟨unit, written, prepared⟩
    obtain ⟨_, _, offered⟩ := offered
    have sent := (tcp_step_with_preferred_turn (udp := udp) isIp driver point.concrete.ifaceState now
      point.concrete.dev point.concrete.sockets offered).trans step
    cases isIp with
    | true =>
      exact bare_tcp_sent_emission (point := selected) tcpRows selectedRows rfl medium (bareOwn rfl)
        (ipPayloadFits rfl ipLive) exactDev sent
    | false =>
      exact ethernet_tcp_sent_emission (point := selected) tcpRows selectedRows rfl medium (coherent rfl)
        exactDev sent
  | Second =>
    have offered : ∃ unit written, (udpLayer Udp).prepare point.concrete.sockets.udp.udp
        point.concrete.ifaceState.stack.last_now = ok (some unit, written) := by
      cases isIp with
      | true =>
        obtain ⟨unit, _, _, written, _, _, _, prepared, _⟩ := udp_ip_step_sent_operations driver tcp udp step
        exact ⟨unit, written, prepared⟩
      | false =>
        obtain ⟨unit, _, _, _, _, _, written, _, _, _, prepared, _⟩ :=
          udp_eth_step_sent_operations driver tcp udp step
        exact ⟨unit, written, prepared⟩
    obtain ⟨_, _, offered⟩ := offered
    have sent : iface.egress.InterfaceOf.udp_step isIp driver tcp udp selected.concrete.ifaceState now
        selected.concrete.dev selected.concrete.sockets = ok (.Sent, after.toTuple) :=
      (udp_step_with_preferred_turn (ready := point.concrete) isIp offered).trans step
    let replacement : sockets.tcp.TcpSockets TM TE B G C O := { selected.concrete.sockets.tcp with
      host := { selected.concrete.sockets.tcp.host with rows := selected.joined.upper.first.rows } }
    let view : Point := { selected with concrete := { selected.concrete with
      sockets := { selected.concrete.sockets with tcp := replacement } } }
    let out : State := { after with sockets := { after.sockets with tcp := replacement } }
    have framed : iface.egress.InterfaceOf.udp_step isIp driver tcp udp view.concrete.ifaceState now
        view.concrete.dev view.concrete.sockets = ok (.Sent, out.toTuple) :=
      udp_step_with_tcp isIp sent replacement
    have replay : ∃ joined op frame,
        NativeTransportEmission (tcp := tcp) (udp := udp) selected.joined joined
          point.concrete.ifaceState.stack.last_now frame ∧
        Related out.ifaceState out.sockets { selected.control with transportPending := .Nothing } joined ∧
        TxDeviceTrace driver now point.concrete.dev [op] after.dev := by
      cases isIp with
      | true =>
        have own := bareOwn rfl
        exact bare_udp_sent_emission (point := view) selectedRows.2 rfl medium
          ⟨own.link_due, own.link_clock, own.ip_fits_link, own.ip_clock⟩
          (ipPayloadFits rfl ipLive) exactDev framed
      | false =>
        exact ethernet_udp_sent_emission (point := view) selectedRows.2 rfl medium (coherent rfl)
          exactDev framed
    obtain ⟨joined, op, frame, emission, written, trace⟩ := replay
    have writtenView : joined = joinedView out.ifaceState out.sockets
        { selected.control with transportPending := .Nothing } := written
    have postRows : joined.upper.first.rows = selected.joined.upper.first.rows := by
      rw [writtenView]; rfl
    refine ⟨joined, op, frame, emission, ⟨?_, ?_⟩, trace⟩
    · rw [postRows, udp_step_tcp_eq isIp sent]
      exact selectedRows.1
    · rw [postRows, writtenView]
      simp only [joinedView, withTcpRows]
      rw [udp_step_tcp_eq isIp sent]

/-- Recover the actual successful native member writeback, its wire trace and
all admitted histories. Native UDP replay frames the caller's TCP row table. -/
theorem admitted_transport_sent_at_cursor
    {bundle : Bundle} {deviceMtu : U32} {isIp : Bool} {tick : U64} {now : time.Instant}
    {initial : Layers} {dev0 : D} {start after : State} {turn : layer.Turn}
    (tcpRows : RowsLawful rowOps)
    (udpRows : RowsLawful
      udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (linkMedium : ∀ {link log history}, Rel₁ link log history → link.medium = if isIp then .Ip else .Ethernet)
    (ipPayloadFits : isIp = true → ∀ {ip log history}, Rel₂ ip log history → IpPayloadFitsMtu ip)
    (bareIpMtus : isIp = true → ∀ {link ip l₁ h₁ l₂ h₂}, link.medium = .Ip →
      Rel₁ link l₁ h₁ → Rel₂ ip l₂ h₂ →
      link.device_mtu.val = ip.host.config.mtu.val ∧ link.nd.link_mtu.val = ip.host.config.mtu.val)
    (ethCoherent : ∀ {link : StackDriven.LinkState} {log : List E₁} {history : List PollLinkEv},
      link.medium = fictionet_layer_link.Medium.Ethernet →
      Rel₁ link log history → LinkLayerArp.LinkCoherent link)
    (exactGrant : ExactTxGrant driver now)
    (cursor : EgressCursor driver now tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
      initial (AdmittedStableEgressPoint bundle tick) dev0 start)
    (step : (match turn with
      | .First => iface.egress.InterfaceOf.tcp_step isIp driver tcp udp start.ifaceState now
          start.dev start.sockets
      | .Second => iface.egress.InterfaceOf.udp_step isIp driver tcp udp start.ifaceState now
          start.dev start.sockets) = ok (iface.Went.Sent, after.toTuple)) :
    TurnHistoryOutcome driver now tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
      initial (AdmittedStableEgressPoint bundle tick) dev0 .Sent after := by
  have embed {before out : Layers}
      (run : PollReach tcp udp (openPollApi tcp udp deviceMtu) before out) :
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false) before out :=
    with_addressed_config_api run false
  obtain ⟨point, _, rfl, reach, trace, live⟩ := egress_idle_cursor_exact_of_schedule embed cursor
  let selected := point.chooseTransport turn
  have selectedReach : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
      point.joined selected.joined :=
    (choose_transport_reaches .start point.concrete.ifaceState.stack.last_now turn).withTransportIdleCalls
  have actualCap := Nat.lt_of_le_of_lt live.2.1.lastNowLeMax max_instant_lt_u64_max
  have selectedHistory : OuterChainInvAtIpCeiling bundle selected.concrete.ifaceState.stack.last_now
      selected.joined := by
    change OuterChainInvAtIpCeiling bundle point.concrete.ifaceState.stack.last_now (chooseTransport point.joined turn)
    rw [live.2.2.1]
    exact live.2.2.2.chooseTransport turn
  have inputHistory := live.2.2.2
  obtain ⟨_, _, _, ⟨_, ⟨_, _, ⟨_, linkLive⟩, ⟨⟨_, ipLive⟩, _⟩, _⟩, _⟩, _, _⟩ := inputHistory
  rw [congrArg (fun j : Layers => j.lower.lower) live.1.2] at linkLive
  rw [congrArg (fun j : Layers => j.lower.upper) live.1.2] at ipLive
  have emitted := native_transport_sent_at_point (turn := turn) tcpRows live.1 live.2.1
    linkLive ipLive linkMedium ipPayloadFits bareIpMtus ethCoherent exactGrant step
  obtain ⟨joined, _, _, ⟨_, _, _, _, _, _, prepared, header, total, input, written, settled⟩, rows, tx⟩ := emitted
  obtain ⟨_, _, scheduled⟩ := scheduled_upper_send_of_admitted_ceiling actualCap selectedHistory
    prepared header total input written settled
  have sentReach : PollReach tcp udp (openPollApi tcp udp deviceMtu) selected.joined joined :=
    scheduled_upper_send_reaches .start scheduled
  have stable := outerChainInvAtIpCeiling_of_scheduledUpperSend actualCap selectedHistory scheduled
  obtain ⟨native, clock⟩ := AdmittedNativePollReady.of_transport_step udpRows live.2.1 step
  let next : Point := ⟨after, { selected.control with transportPending := .Nothing }, joined⟩
  exact .settled (pt := next) (by intro h; cases h) (reach.append (selectedReach.append (embed sentReach)))
    (trace.append tx) ⟨rows, native, clock.trans live.2.2.1, live.2.2.1 ▸ stable⟩

#print axioms native_transport_sent_at_point
#print axioms admitted_transport_sent_at_cursor

end StackGlue.Poll
