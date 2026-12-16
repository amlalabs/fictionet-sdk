import StackProofs.Top.Glue.PollAdmittedClockTransportSent
import StackProofs.Top.Glue.PollCursorFreshJoinedLaws

/-! Successful native transport sends retain the reached IPv6 cache and the four joined histories. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams (IpSend)
open StackDriven.Prepare (ipLayer networkTakes transportsTakes)
open StackGlue (tcpLayer udpLayer)
open Machines Machines.Calls Machines.Storage
open StackDriven.Prepare (chainPrepare ifacePrepare ifaceEmit)
open StackIpTold (ipLessonCall ipLessonAnswer)
open StackHeadlineJoin (ipUpRouted ipUpRouted_total)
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
    (some (fun s => Last6Fresh (liveRoutes6 s) s))

/-- Moving the selected transport preserves the exact IP and link states;
the actual native cursor supplies the readiness used by the joined header. -/
theorem selected_transport_at_reached_clock {bundle : Bundle}
    {tick : U64} {point : Point} (turn : layer.Turn)
    (live : AdmittedStableEgressPoint bundle tick point)
    (ready : IpPollClockReady point.concrete.ifaceState.stack) :
    OuterChainInvAtIpFreshClock bundle point.concrete.ifaceState.stack.last_now
      (point.chooseTransport turn).joined := by
  have source : OuterChainInvAtIpCeiling bundle point.concrete.ifaceState.stack.last_now point.joined :=
    live.2.2.1.symm ▸ live.2.2.2
  have sameIp : point.joined.lower.upper = point.concrete.ifaceState.stack.ip :=
    congrArg (fun j : Layers => j.lower.upper) live.1.2
  have reached := OuterChainInvAtIpFreshClock.of_ceiling source
    (by simpa only [sameIp] using ready.toIpEgressClockReadyAt)
  obtain ⟨hist, link, transport, lower, upper, exactFrame⟩ := reached
  exact ⟨hist, link, transport, lower, upper, exactFrame⟩

/-- The emitted native slice and its recorded outgoing unit agree at a
cursor from which the actual IPv6 header can be replayed. -/
theorem scheduled_upper_send_at_reached_clock
    {bundle : Bundle} {before after : Layers} {tick : U64} {total : Usize}
    {upperPrepared : TransportPair TM UM B G C O U P Rows Addr}
    {lowerPrepared : Network R MB}
    {unit : layer.Header (IpSend U32 Unit)}
    {outer : layer.Header fictionet_interface_frames.Device} {input frame : Slice U8}
    (bounded : tick.val < U64.max)
    (live : OuterChainInvAtIpFreshClock bundle tick before)
    (prepared : (transportsTakes Tcp Udp).LayerInst.prepare before.upper tick =
      ok (some unit, upperPrepared))
    (header : (networkTakes R MB).LayerInst.header before.lower unit.requested =
      ok (.Now outer, lowerPrepared))
    (totalLen : total.val = outer.len.val + unit.len.val)
    (inputLen : input.length = max total.val outer.least.val)
    (emitted : ifaceEmit Tcp Udp R MB
      ⟨lowerPrepared, upperPrepared, .Upper outer.len unit.requested total⟩ tick input =
        ok (after, frame))
    (settled : after.pending = .Nothing) :
    ∃ room assembled, scheduledUpperSend (networkTakes R MB).LayerInst
      (transportsTakes Tcp Udp).LayerInst before tick room assembled =
      ok (some (after, frame.val)) ∧ OuterChainInvAtIpFreshClock bundle tick after := by
  have networkLaws := bundle.networkLawfulAtFresh tick bounded
  have transportLaws := pair_lawful (num := ipUpRouted)
    (Lawful.weaken_okT (okT' := fun now => now = tick) (fun _ _ => trivial) bundle.m₃.lawful)
    (Lawful.weaken_okT (okT' := fun now => now = tick) (fun _ _ => trivial) bundle.m₄.lawful)
    (fun _ _ => rfl) (fun _ _ => rfl) ipUpRouted_total
  obtain ⟨_, inv⟩ := live
  obtain ⟨emitLength, wrapLength⟩ := scheduledUpperSend.write_lengths
    networkLaws.unlessoned transportLaws rfl inv prepared header totalLen
  have sent : ∃ room assembled, scheduledUpperSend (networkTakes R MB).LayerInst
      (transportsTakes Tcp Udp).LayerInst before tick room assembled = ok (some (after, frame.val)) := by
    cases after with
    | mk lower upper pending =>
      cases settled
      exact scheduled_upper_send_of_iface_emit prepared header totalLen inputLen
        emitLength wrapLength emitted
  obtain ⟨room, assembled, ran⟩ := sent
  obtain ⟨_, _, _, reached⟩ := scheduledUpperSend.keeps_history
    networkLaws.unlessoned transportLaws rfl inv ran
  exact ⟨room, assembled, ran, ⟨_, reached⟩⟩

/-- Recover the actual successful native member writeback, its wire trace and
all admitted histories. Native UDP replay frames the caller's TCP row table. -/
theorem admitted_transport_sent_at_reached_clock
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
    (ready : IpPollClockReady start.ifaceState.stack)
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
  have selectedHistory := selected_transport_at_reached_clock turn live ready
  have inputHistory := live.2.2.2
  obtain ⟨_, _, _, ⟨_, ⟨_, _, ⟨_, linkLive⟩, ⟨⟨_, ipLive⟩, _⟩, _⟩, _⟩, _, _⟩ := inputHistory
  rw [congrArg (fun j : Layers => j.lower.lower) live.1.2] at linkLive
  rw [congrArg (fun j : Layers => j.lower.upper) live.1.2] at ipLive
  have emitted := native_transport_sent_at_point (turn := turn) tcpRows live.1 live.2.1
    linkLive ipLive linkMedium ipPayloadFits bareIpMtus ethCoherent exactGrant step
  obtain ⟨joined, _, _, ⟨_, _, _, _, _, _, prepared, header, total, input, written, settled⟩, rows, tx⟩ := emitted
  obtain ⟨_, _, scheduled, stable⟩ := scheduled_upper_send_at_reached_clock actualCap selectedHistory
    prepared header total input written settled
  have sentReach : PollReach tcp udp (openPollApi tcp udp deviceMtu) selected.joined joined :=
    scheduled_upper_send_reaches .start scheduled
  obtain ⟨native, clock⟩ := AdmittedNativePollReady.of_transport_step udpRows live.2.1 step
  let next : Point := ⟨after, { selected.control with transportPending := .Nothing }, joined⟩
  exact .settled (pt := next) (by intro h; cases h) (reach.append (selectedReach.append (embed sentReach)))
    (trace.append tx) ⟨rows, native, clock.trans live.2.2.1, live.2.2.1 ▸ stable.to_ceiling⟩

#print axioms scheduled_upper_send_at_reached_clock
#print axioms admitted_transport_sent_at_reached_clock

end StackGlue.Poll
