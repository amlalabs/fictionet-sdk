import StackProofs.Top.Glue.PollAdmittedClockTransportTurn
import StackProofs.Top.Glue.PollCursorFreshTransportRetry
import StackProofs.Top.Glue.PollNativeEgressClockFresh
import StackProofs.Top.Glue.PollAdmittedClockStableEgress

/-! Ordered native transport replay at the reached IPv6 cache clock. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend)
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
local notation "FreshBundle" =>
  AdmittedClockJoinedBundle R MB tcp udp a₃ a₄
    r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
    r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial
    (some (fun s => Last6Fresh (liveRoutes6 s) s))

/-- The active native scheduler carries the clock and IPv6 readiness through
its actual transport wake, idle, send and retry operations. -/
theorem admitted_egress_turn_at_reached_clock
    {bundle : FreshBundle} {deviceMtu : U32} {isIp : Bool} {tick : U64} {now : time.Instant}
    {initial : Layers} {dev0 : D} {start after : State} {due waits changed marked : Bool} {went : iface.Went}
    (tcpRows : RowsLawful rowOps)
    (udpRows : RowsLawful
      udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (stepOutcome : ∀ {turn : layer.Turn} {before out : State} {outcome : iface.Went},
      EgressCursor driver now tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false) initial
        (AdmittedStableEgressPoint bundle tick) dev0 before →
      IpPollClockReady before.ifaceState.stack →
      outcome ≠ .Nothing →
      (match turn with
        | .First => iface.egress.InterfaceOf.tcp_step isIp driver tcp udp before.ifaceState now
            before.dev before.sockets
        | .Second => iface.egress.InterfaceOf.udp_step isIp driver tcp udp before.ifaceState now
            before.dev before.sockets) = ok (outcome, out.toTuple) →
      TurnHistoryOutcome driver now tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false) initial
        (AdmittedStableEgressPoint bundle tick) dev0 outcome out)
    (cursor : EgressCursor driver now tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false) initial
      (AdmittedStableEgressPoint bundle tick) dev0 start)
    (ready : IpPollClockReady start.ifaceState.stack)
    (active : (due || waits) = true)
    (returned : iface.egress.InterfaceOf.turn isIp driver tcp udp start.ifaceState now
      start.dev start.sockets (due, waits) changed =
      ok (went, after.ifaceState, after.dev, after.sockets, marked)) :
    TurnHistoryOutcome driver now tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false) initial
      (AdmittedStableEgressPoint bundle tick) dev0 went after := by
  let live (point : Point) : Prop :=
    AdmittedStableEgressPoint bundle tick point ∧ IpPollClockReady point.concrete.ifaceState.stack
  have current {before : State}
      (cursor : EgressCursor driver now tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        initial live dev0 before) : IpPollClockReady before.ifaceState.stack := by
    cases cursor with
    | exact _ _ ready => exact ready.2
    | afterLowerIdle _ _ _ _ _ _ ready => exact ready.2
  have embed {before out : Layers}
      (run : PollReach tcp udp (openPollApi tcp udp deviceMtu) before out) :
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false) before out :=
    with_addressed_config_api run false
  obtain ⟨point, _, rfl, reach, trace, stable⟩ := egress_idle_cursor_exact_of_schedule embed cursor
  have startCursor : EgressCursor driver now tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
      initial live dev0 point.concrete := .exact reach trace ⟨stable, ready⟩
  have step {turn : layer.Turn} {before out : State} {outcome : iface.Went}
      (cur : EgressCursor driver now tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        initial live dev0 before)
      (ran : (match turn with
        | .First => iface.egress.InterfaceOf.tcp_step isIp driver tcp udp before.ifaceState now
            before.dev before.sockets
        | .Second => iface.egress.InterfaceOf.udp_step isIp driver tcp udp before.ifaceState now
            before.dev before.sockets) = ok (outcome, out.toTuple))
      (replayed : TurnHistoryOutcome driver now tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        initial (AdmittedStableEgressPoint bundle tick) dev0 outcome out) :
      TurnHistoryOutcome driver now tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        initial live dev0 outcome out := by
    have nextReady : IpPollClockReady out.ifaceState.stack := by
      cases turn with
      | First =>
        obtain ⟨_, _, _, _, ready⟩ := tcp_step_header_sites_and_clock_fresh isIp driver tcp udp ran (current cur)
        exact ready
      | Second =>
        obtain ⟨_, _, _, _, ready⟩ := udp_step_header_sites_and_clock_fresh isIp driver tcp udp ran (current cur)
        exact ready
    exact replayed.mapInvariant (fun q same ok => ⟨ok, by simpa only [same] using nextReady⟩)
  suffices TurnHistoryOutcome driver now tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
      initial live dev0 went after by
    exact this.mapInvariant (fun _ _ ready => ready.1)
  refine egress_turn_of_native_turns ?_ ?_ startCursor active returned
  · intro _ _ _ _ _ _ tcpCursor tcpRan
    refine tcp_turn_with_addressed_replay ?_ ?_ ?_ ?_ tcpCursor tcpRan
    · intro _ wake reached _ _
      have native := reached.1.2.1
      exact ⟨⟨tcp_due_at_keeps_relatedByRows wake reached.1.1,
        ⟨native.socketsReady, native.lowerReady, native.lastNowLeMax, native.udpSources⟩,
        reached.1.2.2.1, reached.1.2.2.2⟩, reached.2⟩
    · intro _ _ _ reached done
      have native := reached.1.2.1
      exact ⟨⟨(egress_done_keeps_relatedByRows_point reached.1.1 done).2,
        ⟨native.socketsReady, native.lowerReady, native.lastNowLeMax, native.udpSources⟩,
        reached.1.2.2.1, reached.1.2.2.2⟩, reached.2⟩
    · intro _ _ _ cur nonIdle ran
      exact step (turn := .First) cur ran
        (stepOutcome (turn := .First) (cur.mapInvariant (fun _ ready => ready.1)) (current cur) nonIdle ran)
    · intro _ _ _ _ cur idle done
      have beforeReady := current cur
      exact (admitted_tcp_idle_at_cursor tcpRows (cur.mapInvariant (fun _ ready => ready.1)) idle done).mapInvariant
        (fun q same kept => ⟨kept, by simpa only [same] using beforeReady⟩)
  · intro _ _ _ _ _ _ udpCursor udpRan
    refine udp_turn_with_addressed_replay (fun {before out outcome} cur ran => ?_) udpCursor udpRan
    have unguarded := cur.mapInvariant (fun _ ready => ready.1)
    by_cases idle : outcome = .Nothing
    · subst outcome
      exact step (turn := .Second) cur ran (admitted_udp_step_nothing_at_cursor udpRows unguarded ran)
    · exact step (turn := .Second) cur ran (stepOutcome (turn := .Second) unguarded (current cur) idle ran)

/-- The native egress loop starts transport work only at the reached poll
clock, and the exact native round keeps that fact on each continuation. -/
theorem admitted_egress_history_at_reached_clock
    {deviceMtu : U32} {now : time.Instant} {tick : U64} {isIp udpEmpty tcpIdle : Bool}
    {initial : Layers}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpSettleCall TcpSettleAnswer} {b₃ : Nat}
    {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
      List (PollTcpEv TcpSettleCall TcpSettleAnswer) → Prop}
    {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
    {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
    {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer} {b₄ : Nat}
    {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ →
      List (PollUdpEv UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer) → Prop}
    {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu) (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial
      (some (fun s => Last6Fresh (liveRoutes6 s) s))}
    (tcpRows : RowsLawful rowOps) (udpRows : RowsLawful udpRowOps)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (ipHeaderBound : b₂ ≤ U32.max) (exactGrant : ExactTxGrant driver now)
    (medium : ∀ {link log history}, Rel₁ link log history →
      link.medium = if isIp then .Ip else .Ethernet)
    (ipPayloadFits : ∀ {ip log history}, Rel₂ ip log history → IpPayloadFitsMtu ip)
    (bareIpMtus : ∀ {link ip l₁ h₁ l₂ h₂}, link.medium = .Ip →
      Rel₁ link l₁ h₁ → Rel₂ ip l₂ h₂ →
      link.device_mtu.val = ip.host.config.mtu.val ∧ link.nd.link_mtu.val = ip.host.config.mtu.val)
    (ethCoherent : ∀ {link : StackDriven.LinkState} {log : List E₁} {history : List PollLinkEv},
      link.medium = .Ethernet → Rel₁ link log history → LinkLayerArp.LinkCoherent link) :
    EgressHistorySpec driver now tcp udp isIp udpEmpty tcpIdle
      (openPollAddressedConfigApi tcp udp deviceMtu false) initial (AdmittedStableEgressPoint bundle tick)
      (some (fun s => IpPollClockReady s.ifaceState.stack)) := by
  refine admitted_stable_egress_history_of_turn udpRows sizeBound exactGrant ?_
    (fun _ ready => ready) ?_ ?_
  · intro _ _ _ _ _ _ _ _ cursor _ active ran ready
    refine admitted_egress_turn_at_reached_clock tcpRows udpRows ?_ cursor ready active ran
    intro turn _ _ went cursor nativeReady nonIdle step
    cases went with
    | Nothing => exact (nonIdle rfl).elim
    | Retry =>
      exact admitted_transport_retry_at_reached_clock (turn := turn) tcpRows udpRows
        ipHeaderBound cursor nativeReady step
    | Full =>
      exact admitted_transport_full_at_reached_clock (turn := turn) tcpRows udpRows medium
        (fun _ => ipPayloadFits) (fun _ => bareIpMtus) cursor nativeReady step
    | Sent =>
      exact admitted_transport_sent_at_reached_clock (turn := turn) tcpRows udpRows medium
        (fun _ => ipPayloadFits) (fun _ => bareIpMtus) ethCoherent exactGrant cursor nativeReady step
  · intro point _ _ _ _ live lower
    have cap := Nat.lt_of_le_of_lt live.2.1.lastNowLeMax max_instant_lt_u64_max
    exact (IpPollClockReady.of_lower_drain_run_true lower live.2.1.lowerReady cap rfl).2
  · intro _ _ _ _ ready ran
    obtain ⟨_, _, _, reached⟩ := egress_round_header_sites_and_fresh ran ready
    exact reached

#print axioms admitted_egress_turn_at_reached_clock
#print axioms admitted_egress_history_at_reached_clock

end StackGlue.Poll
