import StackProofs.Top.Glue.PollAdmittedClockStableEgress
import StackProofs.Top.Glue.PollTcpTransportChoice
import StackProofs.Top.Glue.PollUdpTransportChoice

/-! Native active-turn dispatch with admitted no-send replay. -/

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
local notation "BundleAt" => fun (guard : Option (StackDriven.IpState R MB → Prop)) =>
  AdmittedClockJoinedBundle R MB tcp udp a₃ a₄
    r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
    r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial guard
local notation "Bundle" => BundleAt none

/-- Replay the actual UDP no-send step without changing the outer network history. -/
theorem admitted_udp_step_nothing_at_cursor
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundle : BundleAt headerGuard} {deviceMtu : U32} {isIp : Bool} {tick : U64} {now : time.Instant}
    {initial : Layers} {dev0 : D} {start after : State}
    (udpRows : RowsLawful
      udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (cursor : EgressCursor driver now tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
      initial (AdmittedStableEgressPoint bundle tick) dev0 start)
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp start.ifaceState now
      start.dev start.sockets = ok (.Nothing, after.toTuple)) :
    TurnHistoryOutcome driver now tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
      initial (AdmittedStableEgressPoint bundle tick) dev0 .Nothing after := by
  obtain ⟨point, _, rfl, reach, trace, live⟩ :=
    egress_idle_cursor_exact_of_schedule
      (base := pollUdpCallsApi udp (tcpHostApiWithSettleOn Tcp deviceMtu))
      (fun run => with_addressed_config_api run false) cursor
  obtain ⟨ifaceEq, devEq, written, idle, socketsEq⟩ := udp_step_nothing_inv step
  have out : after = { point.concrete with sockets :=
      { point.concrete.sockets with udp := { point.concrete.sockets.udp with udp := written } } } := by
    cases after
    dsimp only [EgressState.toTuple] at ifaceEq devEq socketsEq
    subst ifaceEq devEq socketsEq
    rfl
  have udpEq := congrArg (fun j : Layers => j.upper.second) live.1.2
  have joinedIdle : (udpLayer Udp).prepare point.joined.upper.second
      point.concrete.ifaceState.stack.last_now = ok (none, written) := by
    rw [udpEq]
    exact idle
  let next : Point :=
    ⟨{ point.concrete with sockets :=
      { point.concrete.sockets with udp := { point.concrete.sockets.udp with udp := written } } },
      point.control, { point.joined with upper := { point.joined.upper with second := written } }⟩
  have related : RelatedByRows rowOps next.concrete.ifaceState next.concrete.sockets
      next.control next.joined := by
    refine ⟨live.1.1, ?_⟩
    dsimp only [next]
    rw [live.1.2]
    rfl
  have socketsReady := udp_step_keeps_prefixUdp udpRows live.2.1.socketsReady step
  rw [out] at socketsReady ⊢
  exact .settled (pt := next) (by intro h; cases h) (udp_idle_prepare_reaches reach joinedIdle) trace
    ⟨related, { live.2.1 with socketsReady }, live.2.2.1,
      outerChainInvAtIpCeiling_of_udp_prepare_none live.2.2.2 joinedIdle⟩

/-- Replay an idle TCP prepare at the actual row view and carry the final native
egress bookkeeping into the stable point. -/
theorem admitted_tcp_idle_at_cursor
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundle : BundleAt headerGuard} {deviceMtu : U32} {tick : U64} {now : time.Instant}
    {initial : Layers} {dev0 : D} {start : State} {active : Bool}
    {idleTcp : fictionet_layer_tcp.Tcp TM B G C O} {tcpDone : sockets.tcp.TcpSockets TM TE B G C O}
    (tcpRows : RowsLawful rowOps)
    (cursor : EgressCursor driver now tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
      initial (AdmittedStableEgressPoint bundle tick) dev0 start)
    (idle : (tcpLayer Tcp).prepare start.sockets.tcp.host start.ifaceState.stack.last_now = ok (none, idleTcp))
    (done : sockets.tcp.TcpSockets.egress_done tcp { start.sockets.tcp with host := idleTcp } active = ok tcpDone) :
    TurnHistoryOutcome driver now tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
      initial (AdmittedStableEgressPoint bundle tick) dev0 .Nothing
      { start with sockets := { start.sockets with tcp := tcpDone } } := by
  obtain ⟨point, _, rfl, reach, trace, live⟩ :=
    egress_idle_cursor_exact_of_schedule
      (base := pollUdpCallsApi udp (tcpHostApiWithSettleOn Tcp deviceMtu))
      (fun run => with_addressed_config_api run false) cursor
  obtain ⟨written, prep, agree⟩ := tcp_prepare_rows (tcp := Tcp) tcpRows live.1.1 idle
  have tcpEq : point.joined.upper.first =
      { point.concrete.sockets.tcp.host with rows := point.joined.upper.first.rows } :=
    congrArg (fun j : Layers => j.upper.first) live.1.2
  have joinedIdle : (tcpLayer Tcp).prepare point.joined.upper.first
      point.concrete.ifaceState.stack.last_now = ok (none, { idleTcp with rows := written }) := by
    rw [tcpEq]
    exact prep
  let joined : Layers := { point.joined with upper :=
    { point.joined.upper with first := { idleTcp with rows := written } } }
  let middle : Point := ⟨{ point.concrete with sockets :=
    { point.concrete.sockets with tcp := { point.concrete.sockets.tcp with host := idleTcp } } },
    point.control, joined⟩
  have middleRows : RelatedByRows rowOps middle.concrete.ifaceState middle.concrete.sockets
      middle.control middle.joined := by
    refine ⟨agree, ?_⟩
    dsimp only [middle, joined]
    rw [live.1.2]
    rfl
  have finalRows := (egress_done_keeps_relatedByRows_point (pt := middle) middleRows done).2
  let next : Point := ⟨{ point.concrete with sockets := { point.concrete.sockets with tcp := tcpDone } },
    point.control, joined⟩
  have native := live.2.1
  exact .settled (pt := next) (by intro h; cases h) (tcp_idle_prepare_reaches reach joinedIdle) trace
    ⟨finalRows, ⟨native.socketsReady, native.lowerReady, native.lastNowLeMax, native.udpSources⟩,
      live.2.2.1, outerChainInvAtIpCeiling_of_tcp_prepare_none live.2.2.2 joinedIdle⟩

/-- Replay the native turn selector, including TCP wake, bookkeeping and member
no-send cases. Non-idle transport steps supply the actual transmit or retry receipt. -/
theorem admitted_egress_turn_of_active_step
    {bundle : Bundle} {deviceMtu : U32} {isIp : Bool} {tick : U64} {now : time.Instant}
    {initial : Layers} {dev0 : D} {start after : State} {due waits changed marked : Bool} {went : iface.Went}
    (tcpRows : RowsLawful rowOps)
    (udpRows : RowsLawful
      udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (stepOutcome : ∀ {turn : layer.Turn} {before out : State} {outcome : iface.Went},
      EgressCursor driver now tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false) initial
        (AdmittedStableEgressPoint bundle tick) dev0 before →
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
    (active : (due || waits) = true)
    (returned : iface.egress.InterfaceOf.turn isIp driver tcp udp start.ifaceState now
      start.dev start.sockets (due, waits) changed =
      ok (went, after.ifaceState, after.dev, after.sockets, marked)) :
    TurnHistoryOutcome driver now tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false) initial
      (AdmittedStableEgressPoint bundle tick) dev0 went after := by
  refine egress_turn_of_native_turns ?_ ?_ cursor active returned
  · intro _ _ _ _ _ _ tcpCursor tcpRan
    refine tcp_turn_with_addressed_replay ?_ ?_
      (fun cur nonIdle step => stepOutcome (turn := .First) cur nonIdle step)
      (fun cur idle done => admitted_tcp_idle_at_cursor tcpRows cur idle done) tcpCursor tcpRan
    · intro _ wake live _ _
      have ready := live.2.1
      exact ⟨tcp_due_at_keeps_relatedByRows wake live.1,
        ⟨ready.socketsReady, ready.lowerReady, ready.lastNowLeMax, ready.udpSources⟩,
        live.2.2.1, live.2.2.2⟩
    · intro _ _ _ live done
      have ready := live.2.1
      exact ⟨(egress_done_keeps_relatedByRows_point live.1 done).2,
        ⟨ready.socketsReady, ready.lowerReady, ready.lastNowLeMax, ready.udpSources⟩,
        live.2.2.1, live.2.2.2⟩
  · intro _ _ _ _ _ _ udpCursor udpRan
    refine udp_turn_with_addressed_replay (fun {before out outcome} cur step => ?_) udpCursor udpRan
    by_cases idle : outcome = .Nothing
    · subst outcome
      exact admitted_udp_step_nothing_at_cursor udpRows cur step
    · exact stepOutcome (turn := .Second) cur idle step

#print axioms admitted_udp_step_nothing_at_cursor
#print axioms admitted_tcp_idle_at_cursor
#print axioms admitted_egress_turn_of_active_step

end StackGlue.Poll
