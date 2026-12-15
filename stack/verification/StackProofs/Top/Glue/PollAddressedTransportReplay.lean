import StackProofs.Top.Glue.PollTcpTransportChoice
import StackProofs.Top.Glue.PollTransportIdleReplay

/-! Replay a native transport selection and any addressed idle prepare in the same scheduler. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls Machines.Storage
open StackEffect.Tx (ipMem)
open StackGlue (tcpLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "TcpRows" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "NetworkOps" => StackDriven.Prepare.networkTakes R MB
local notation "TransportOps" => StackDriven.Prepare.transportsTakes
  tcp.fictionet_layer_tcpmemoryMemoryInst udp.fictionet_layer_udpmemoryMemoryInst

/-- The two addressed transport operations, layered over the existing scheduler API. -/
abbrev pollAddressedTransportApi
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {Q A : Type} (base : Api Layers Q A) :=
  chainTransportIdleApi tcp udp (pollTransportChoiceApi base)

theorem with_addressed_transport_api {Q A : Type} {base : Api Layers Q A}
    {before after : Layers} (run : PollReach tcp udp base before after) :
    PollReach tcp udp (pollAddressedTransportApi tcp udp base) before after :=
  (with_transport_choice run).withTransportIdleCalls

theorem choose_tcp_reaches_of_addressed_transport_api {Q A : Type} {base : Api Layers Q A}
    (point : Layers) (tick : U64) :
    PollReach tcp udp (pollAddressedTransportApi tcp udp base) point (chooseTransport point .First) :=
  (choose_transport_reaches (api := base) Reach.start tick .First).withTransportIdleCalls

/-- Settle a terminal idle TCP step with the exact UDP state and pending reservation. -/
theorem terminal_tcp_idle_of_addressed_transport_api
    {Q A Q' A' : Type} {base : Api Layers Q A} {scheduler : Api Layers Q' A'}
    {initial : Layers} {inv : Point → Prop} {dev0 : D} {ready : State} {active : Bool}
    {idleTcp : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpDone : sockets.tcp.TcpSockets TM TE B G C O}
    (scheduleLift : ∀ {before after}, PollReach tcp udp
      (chainScheduleApi NetworkOps (TransportOps).LayerInst scheduler) before after →
      PollReach tcp udp base before after)
    (rows : RowsLawful TcpRows)
    (related : ∀ point : Point, inv point →
      RelatedByRows TcpRows point.concrete.ifaceState point.concrete.sockets point.control point.joined)
    (invIdle : TcpIdleInv tcp inv inv)
    (doneInv : LiveTcpDoneInv tcp inv)
    (cursor : EgressCursor driver now tcp udp (pollAddressedTransportApi tcp udp base)
      initial inv dev0 ready)
    (idle : (tcpLayer Tcp).prepare ready.sockets.tcp.host ready.ifaceState.stack.last_now = ok (none, idleTcp))
    (done : sockets.tcp.TcpSockets.egress_done tcp
      { ready.sockets.tcp with host := idleTcp } active = ok tcpDone) :
    TurnHistoryOutcome driver now tcp udp (pollAddressedTransportApi tcp udp base) initial inv dev0
      .Nothing { ready with sockets := { ready.sockets with tcp := tcpDone } } := by
  obtain ⟨point, _, rfl, reach, tx, live⟩ := egress_idle_cursor_exact_of_schedule
    (fun ran => with_addressed_transport_api (scheduleLift ran)) cursor
  exact terminal_tcp_idle_udp_skipped_prepare_exact rows related invIdle doneInv reach tx live idle done

/-- Compose each native active TCP step with the addressed terminal idle receipt. -/
theorem tcp_turn_of_addressed_transports
    {isIp : Bool} {Q A Q' A' : Type} {base : Api Layers Q A} {scheduler : Api Layers Q' A'}
    {initial : Layers} {inv : Point → Prop}
    {dev0 : D} {ready after : State} {udpMay changed marked : Bool} {went : iface.Went}
    (scheduleLift : ∀ {before after}, PollReach tcp udp
      (chainScheduleApi NetworkOps (TransportOps).LayerInst scheduler) before after →
      PollReach tcp udp base before after)
    (rows : RowsLawful TcpRows)
    (related : ∀ point : Point, inv point →
      RelatedByRows TcpRows point.concrete.ifaceState point.concrete.sockets point.control point.joined)
    (invIdle : TcpIdleInv tcp inv inv)
    (wakeInv : LiveTcpWakeInv tcp inv) (doneInv : LiveTcpDoneInv tcp inv)
    (replayActive : ∀ {start out : State} {w : iface.Went},
      EgressCursor driver now tcp udp (pollAddressedTransportApi tcp udp base) initial inv dev0 start → w ≠ .Nothing →
      iface.egress.InterfaceOf.tcp_step isIp driver tcp udp start.ifaceState now start.dev start.sockets =
        ok (w, out.toTuple) →
      ∃ (selected : Point), ∃ priorOps control joined ops,
        PollReach tcp udp (pollAddressedTransportApi tcp udp base) initial selected.joined ∧
        TxDeviceTrace driver now dev0 priorOps selected.concrete.dev ∧
        selected.concrete.ifaceState.stack.last_now = start.ifaceState.stack.last_now ∧
        TurnStepJoinedByRows driver tcp udp now selected.concrete.ifaceState selected.concrete.dev
          selected.concrete.sockets selected.control selected.joined w ops
          out.ifaceState out.dev out.sockets control joined ∧ inv ⟨out, control, joined⟩)
    (cursor : EgressCursor driver now tcp udp (pollAddressedTransportApi tcp udp base) initial inv dev0 ready)
    (returned : iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets udpMay changed =
      ok (went, after.ifaceState, after.dev, after.sockets, marked)) :
    TurnHistoryOutcome driver now tcp udp (pollAddressedTransportApi tcp udp base) initial inv dev0 went after :=
  tcp_turn_with_addressed_replay wakeInv doneInv replayActive
    (fun cursor idle done =>
      terminal_tcp_idle_of_addressed_transport_api scheduleLift rows related invIdle doneInv cursor idle done)
    cursor returned

section LiveHistory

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

/-- Preserve each native operation in the joined component histories. -/
theorem layerStatesLive_of_reach_addressed_transport
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {s : Joined R MB TM UM B G C O U P Rows Addr}
    {event : Bool → E₂}
    (acquire : IpAcquireStep
      (fun (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB) (active : Bool) =>
        fictionet_layer_ip.Ip.set_acquiring4 (ipMem R MB) ip (acquiringEnabled link.medium active))
      (fun (link : StackDriven.LinkState) (active : Bool) => acquiringEnabled link.medium active)
      event RfcFormIpReading.IpCall.acquiring Rel₂)
    (run : PollReach tcp udp
      (pollAddressedTransportApi tcp udp
        (chainAcquireApi (chainScheduleApi NetworkOps (TransportOps).LayerInst (chainApi (pairApi a₃ a₄)))))
      initial s) :
    LayerStatesLive bundle s :=
  layerStatesLive_of_reach_transport_idle_of
    (fun ran outer => (layerStatesLive_of_acquire_transport_choice_from acquire
      (layerStatesLive_of_outerChainInv outer) ran).outerInv) run

end LiveHistory

#print axioms with_addressed_transport_api
#print axioms choose_tcp_reaches_of_addressed_transport_api
#print axioms terminal_tcp_idle_of_addressed_transport_api
#print axioms tcp_turn_of_addressed_transports
#print axioms layerStatesLive_of_reach_addressed_transport

end StackGlue.Poll
