import StackProofs.Top.Glue.PollNativeTransportFullReservation
import StackProofs.Top.Glue.PollAdmittedClockTransportRetry

/-! Admitted history for the exact native denied-grant outcome. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend)
open StackDriven.Prepare (ipLayer networkTakes transportsTakes)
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

/-- Replay a native Full return through the admitted reservation law. The
device trace records the denied grant and the returned state retains the
actual reservation and row writebacks. -/
theorem admitted_transport_full_at_cursor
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
    (cursor : EgressCursor driver now tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
      initial (AdmittedStableEgressPoint bundle tick) dev0 start)
    (step : (match turn with
      | .First => iface.egress.InterfaceOf.tcp_step isIp driver tcp udp start.ifaceState now
          start.dev start.sockets
      | .Second => iface.egress.InterfaceOf.udp_step isIp driver tcp udp start.ifaceState now
          start.dev start.sockets) = ok (.Full, after.toTuple)) :
    TurnHistoryOutcome driver now tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
      initial (AdmittedStableEgressPoint bundle tick) dev0 .Full after := by
  have embed {before out : Layers}
      (run : PollReach tcp udp (openPollApi tcp udp deviceMtu) before out) :
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false) before out :=
    with_addressed_config_api run false
  obtain ⟨point, _, rfl, reach, trace, live⟩ := egress_idle_cursor_exact_of_schedule embed cursor
  have actualCap := Nat.lt_of_le_of_lt live.2.1.lastNowLeMax max_instant_lt_u64_max
  have inputHistory := live.2.2.2
  obtain ⟨_, _, _, ⟨_, ⟨_, _, ⟨_, linkLive⟩, ⟨⟨_, ipLive⟩, _⟩, _⟩, _⟩, _, _⟩ := inputHistory
  rw [congrArg (fun j : Layers => j.lower.lower) live.1.2] at linkLive
  rw [congrArg (fun j : Layers => j.lower.upper) live.1.2] at ipLive
  have medium : point.concrete.ifaceState.stack.link.medium = if isIp then .Ip else .Ethernet :=
    linkMedium (link := point.concrete.ifaceState.stack.link) linkLive
  have bareFits (bare : isIp = true) {request} {header : layer.Header (fictionet_interface_packets.Frame U32)}
      (head : (ipLayer R MB).header point.concrete.ifaceState.stack.ip request =
        ok (.Now header, point.concrete.ifaceState.stack.ip)) :
      ¬ header.requested.bytes > LinkEffect.sendMtu point.concrete.ifaceState.stack.link header.requested.next_hop := by
    have own : StackDriven.Own
        (⟨point.concrete.ifaceState.stack, ⟨point.concrete.sockets.tcp.host, point.concrete.sockets.udp.udp⟩⟩ :
          StackDriven.State R MB TM B G C O UM U P Rows Addr) := by
      refine ⟨live.2.1.lowerReady.linkDue, ?_, fun media => bareIpMtus bare media linkLive ipLive,
        live.2.1.lowerReady.ipClock⟩
      rw [callTime_eq_val_of_lt_max actualCap]
      exact live.2.1.lowerReady.linkClock
    exact bare_ip_offer_fits_link_of_payload_bounds own (by simpa only [bare, ↓reduceIte] using medium)
      (ipPayloadFits bare ipLive) head
  obtain ⟨offset, request, total, joined, _, reserve, rows, denied⟩ :=
    native_transport_full_reservation tcpRows live.1 medium bareFits step
  let next : Point :=
    ⟨after, { (point.chooseTransport turn).control with transportPending := .Upper offset request total }, joined⟩
  have selected : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
      point.joined (point.chooseTransport turn).joined :=
    (choose_transport_reaches .start point.concrete.ifaceState.stack.last_now turn).withTransportIdleCalls
  have reserved : PollReach tcp udp (openPollApi tcp udp deviceMtu) (point.chooseTransport turn).joined joined :=
    scheduled_upper_reservation_reaches .start reserve
  obtain ⟨native, clock⟩ := AdmittedNativePollReady.of_transport_step udpRows live.2.1 step
  have stable : OuterChainInvAtIpCeiling bundle tick joined := by
    have cap : tick.val < U64.max := by rw [← live.2.2.1]; exact actualCap
    rw [live.2.2.1] at reserve
    exact outerChainInvAtIpCeiling_of_scheduledUpperReserve cap (live.2.2.2.chooseTransport turn) reserve
  exact .settled (pt := next) (by intro h; cases h) (reach.append (selected.append (embed reserved)))
    (trace.append denied) ⟨rows, native, clock.trans live.2.2.1, stable⟩

#print axioms admitted_transport_full_at_cursor

end StackGlue.Poll
