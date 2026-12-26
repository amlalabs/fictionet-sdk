import StackProofs.Top.Glue.PollAdmittedClockTransportTurn
import StackProofs.Top.Glue.PollScheduledTransportRetry
import StackProofs.Top.Glue.PollUdpSourceCacheTransportEgress

/-! Replay a selected native TCP or UDP retry under admitted poll history. -/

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

/-- Both transport steps preserve lower readiness, the actual poll tick,
and the validity of the cached UDP addresses. -/
theorem AdmittedNativePollReady.of_transport_step
    {isIp : Bool} {now : time.Instant} {before after : State} {turn : layer.Turn} {went : iface.Went}
    (udpRows : RowsLawful
      udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (ready : AdmittedNativePollReady udp before.ifaceState before.sockets)
    (step : (match turn with
      | .First => iface.egress.InterfaceOf.tcp_step isIp driver tcp udp before.ifaceState now
          before.dev before.sockets
      | .Second => iface.egress.InterfaceOf.udp_step isIp driver tcp udp before.ifaceState now
          before.dev before.sockets) = ok (went, after.toTuple)) :
    AdmittedNativePollReady udp after.ifaceState after.sockets ∧
      after.ifaceState.stack.last_now = before.ifaceState.stack.last_now := by
  cases turn with
  | First =>
    obtain ⟨lower, _, clock⟩ := tcp_step_keeps_ready isIp driver tcp udp step ready.lowerReady
    obtain ⟨sources, addresses, _⟩ := (tcp_step_send_kept step).cache
    exact ⟨⟨tcp_step_keeps_prefixUdp ready.socketsReady step, lower, clock ▸ ready.lastNowLeMax,
      ready.udpSources.of_cache_eq sources addresses⟩, clock⟩
  | Second =>
    obtain ⟨lower, _, clock⟩ := udp_step_keeps_ready isIp driver tcp udp step ready.lowerReady
    obtain ⟨sources, addresses, _⟩ := (udp_step_send_kept step).cache
    exact ⟨⟨udp_step_keeps_prefixUdp udpRows ready.socketsReady step, lower, clock ▸ ready.lastNowLeMax,
      ready.udpSources.of_cache_eq sources addresses⟩, clock⟩

/-- The actual transport Retry reaches the native writeback before the next
lower call, with the same device and the exact retry handoff. -/
theorem admitted_transport_retry_at_cursor
    {bundle : Bundle} {deviceMtu : U32} {isIp : Bool} {tick : U64} {now : time.Instant}
    {initial : Layers} {dev0 : D} {start after : State} {turn : layer.Turn}
    (tcpRows : RowsLawful rowOps)
    (udpRows : RowsLawful
      udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (ipBound : b₂ ≤ U32.max)
    (cursor : EgressCursor driver now tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
      initial (AdmittedStableEgressPoint bundle tick) dev0 start)
    (step : (match turn with
      | .First => iface.egress.InterfaceOf.tcp_step isIp driver tcp udp start.ifaceState now
          start.dev start.sockets
      | .Second => iface.egress.InterfaceOf.udp_step isIp driver tcp udp start.ifaceState now
          start.dev start.sockets) = ok (.Retry, after.toTuple)) :
    TurnHistoryOutcome driver now tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
      initial (AdmittedStableEgressPoint bundle tick) dev0 .Retry after := by
  have embed {before out : Layers}
      (run : PollReach tcp udp (openPollApi tcp udp deviceMtu) before out) :
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false) before out :=
    with_addressed_config_api run false
  obtain ⟨point, _, rfl, reach, trace, live⟩ :=
    egress_idle_cursor_exact_of_schedule embed cursor
  let selected := point.chooseTransport turn
  have selectedReach : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
      point.joined selected.joined :=
    (choose_transport_reaches .start point.concrete.ifaceState.stack.last_now turn).withTransportIdleCalls
  have selectedRows := live.1.chooseTransport turn
  have headerBound (_ : isIp = false) (rq) (header : layer.Header (fictionet_interface_packets.Frame U32))
      (ready : (ipLayer R MB).header point.concrete.ifaceState.stack.ip rq =
        ok (.Now header, point.concrete.ifaceState.stack.ip)) : header.len.val ≤ U32.max := by
    have inputHistory := live.2.2.2
    obtain ⟨_, _, _, ⟨_, ⟨_, _, _, ⟨⟨_, ipLive⟩, _⟩, _⟩, _⟩, _, _⟩ := inputHistory
    rw [congrArg (fun j : Layers => j.lower.upper) live.1.2] at ipLive
    obtain ⟨_, _, ran, _, _, bounded, _⟩ := bundle.m₂.header rq ipLive
    exact (bounded header (Library.ok_pair_inj (ran.symm.trans ready)).1).1.trans ipBound
  obtain ⟨deviceEq, retried⟩ := scheduled_upper_retry_of_native_step (turn := turn) point.control step headerBound
  obtain ⟨rows, replay, agree⟩ := scheduled_upper_retry_by_rows tcpRows selectedRows.1 retried
  have same : selected.joined = withTcpRows
      (joinedView (point.concrete.chooseTransport turn).ifaceState point.concrete.sockets point.control)
      selected.joined.upper.first.rows := selectedRows.2
  rw [← same] at replay
  let next : Point :=
    ⟨after, { selected.control with transportPending := .Nothing },
      withTcpRows (joinedView after.ifaceState after.sockets { selected.control with transportPending := .Nothing })
        rows⟩
  have reached : PollReach tcp udp (openPollApi tcp udp deviceMtu) selected.joined next.joined :=
    scheduled_upper_retry_reaches .start replay
  obtain ⟨native, clock⟩ := AdmittedNativePollReady.of_transport_step udpRows live.2.1 step
  have stable : OuterChainInvAtIpCeiling bundle tick next.joined := by
    have cap : tick.val < U64.max := by
      rw [← live.2.2.1]
      exact Nat.lt_of_le_of_lt live.2.1.lastNowLeMax max_instant_lt_u64_max
    rw [live.2.2.1] at replay
    exact outerChainInvAtIpCeiling_of_scheduledUpperRetry cap (live.2.2.2.chooseTransport turn) replay
  exact .retry (preRetry := next) (mid := next)
    (reach.append (selectedReach.append (embed reached))) (deviceEq ▸ trace)
    (retryHandoff_of_scheduled_lower embed)
    ⟨(Related.byRows rfl).writeTcpRows agree, native, clock.trans live.2.2.1, stable⟩

#print axioms AdmittedNativePollReady.of_transport_step
#print axioms admitted_transport_retry_at_cursor

end StackGlue.Poll
