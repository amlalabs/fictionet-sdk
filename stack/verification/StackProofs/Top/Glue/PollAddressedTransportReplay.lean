import StackProofs.Top.Glue.PollTcpTransportChoice
import StackProofs.Top.Glue.PollTransportIdleReplay
import StackProofs.Top.Glue.PollEntrySocketSyncRows
import StackProofs.Top.Glue.PollEntryRoutesSpec
import StackProofs.Top.Glue.PollUdpTransportChoice
import StackProofs.Top.Glue.PollLowerStepReplay
import StackProofs.Top.Glue.PollEgressNetworkHistory
import StackProofs.Top.Glue.PollUdpSentOperationLeaves

/-! Replay a native transport selection and any addressed idle prepare in the same scheduler. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls Machines.Storage
open StackEffect.Tx (ipMem)
open StackGlue (tcpLayer)
open StackIpTold (ipLessonCall)
open fictionet_layer_link (HEADER MIN_FRAME)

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
    (replayOutcome : TcpActiveOutcomeAtCursor driver now tcp udp
      (pollAddressedTransportApi tcp udp base) initial inv isIp dev0)
    (cursor : EgressCursor driver now tcp udp (pollAddressedTransportApi tcp udp base) initial inv dev0 ready)
    (returned : iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets udpMay changed =
      ok (went, after.ifaceState, after.dev, after.sockets, marked)) :
    TurnHistoryOutcome driver now tcp udp (pollAddressedTransportApi tcp udp base) initial inv dev0 went after :=
  tcp_turn_with_addressed_replay wakeInv doneInv replayOutcome
    (fun cursor idle done =>
      terminal_tcp_idle_of_addressed_transport_api scheduleLift rows related invIdle doneInv cursor idle done)
    cursor returned

/-- Replay the UDP step under the same API used by addressed TCP and entry. -/
theorem udp_step_of_addressed_transports
    {isIp : Bool} {Q A Q' A' : Type} {base : Api Layers Q A} {scheduler : Api Layers Q' A'}
    {initial : Layers} {inv : Point → Prop} {dev0 : D}
    (scheduleLift : ∀ {before after}, PollReach tcp udp
      (chainScheduleApi NetworkOps (TransportOps).LayerInst scheduler) before after →
      PollReach tcp udp base before after)
    (tcpSpec : TcpEgressTurnSpec driver now tcp udp isIp
      (pollAddressedTransportApi tcp udp base) initial inv)
    (matchActive : ∀ pt : Point, inv pt →
      UdpActiveMatch (driver := driver) (now := now) (tcp := tcp) (udp := udp)
        isIp (pt.chooseTransport .Second))
    (keep : ∀ pt : Point, inv pt →
      UdpMatchPreserves (driver := driver) (now := now) (tcp := tcp) (udp := udp)
        (pt.chooseTransport .Second) inv)
    (invIdle : UdpIdleInv tcp udp inv inv) :
    UdpStepOutcomeAtCursor driver now tcp udp (pollAddressedTransportApi tcp udp base)
      initial inv isIp dev0 := by
  refine udp_step_outcome_at_cursor
    (fun ran => with_addressed_transport_api (scheduleLift ran)) ?_
    tcpSpec.invRelated ?_ matchActive keep invIdle
  · intro point tick
    exact (choose_transport_reaches (api := base) (tcp := tcp) (udp := udp)
      (initial := point) Reach.start tick .Second).withTransportIdleCalls
  · intro pt live
    obtain ⟨pending, quiet⟩ := tcpSpec.exactLowerQuiet pt live
    exact ⟨pending, UdpLowerStart.of_exact quiet⟩

/-- Record native TCP's idle writeback before starting its UDP fallback. -/
theorem udp_fallback_after_addressed_tcp
    {isIp : Bool} {Q A Q' A' : Type} {base : Api Layers Q A} {scheduler : Api Layers Q' A'}
    {initial : Layers} {inv : Point → Prop} {dev0 : D} {ready mid after : State}
    {changed marked : Bool} {went : iface.Went}
    (scheduleLift : ∀ {before after}, PollReach tcp udp
      (chainScheduleApi NetworkOps (TransportOps).LayerInst scheduler) before after →
      PollReach tcp udp base before after)
    (tcpSpec : TcpEgressTurnSpec driver now tcp udp isIp
      (pollAddressedTransportApi tcp udp base) initial inv)
    (invIdle : TcpIdleInv tcp inv inv)
    (replayUdp : UdpStepOutcomeAtCursor driver now tcp udp
      (pollAddressedTransportApi tcp udp base) initial inv isIp dev0)
    (handoff : TcpFirstNothingFallback driver now tcp udp (pollAddressedTransportApi tcp udp base)
      initial inv dev0 ready mid)
    (udpReturned : iface.egress.InterfaceOf.udp_turn isIp driver tcp udp mid.ifaceState now
      mid.dev mid.sockets false changed = ok (went, after.ifaceState, after.dev, after.sockets, marked)) :
    TurnHistoryOutcome driver now tcp udp (pollAddressedTransportApi tcp udp base)
      initial inv dev0 went after := by
  apply udp_turn_with_addressed_replay replayUdp ?_ udpReturned
  cases handoff with
  | afterSent same reach tx _ live =>
    cases same
    exact .exact reach tx live
  | afterIdle cursor idle done same =>
    subst mid
    exact (terminal_tcp_idle_of_addressed_transport_api scheduleLift tcpSpec.rowsLaw
      tcpSpec.invRelated invIdle tcpSpec.doneInv cursor idle done).exactCursor
        (fun impossible => nomatch impossible)

/-- Replay an egress round by recording each scheduled member and its actual writeback. -/
theorem egress_turn_of_addressed_transports
    {isIp udpEmpty tcpIdle : Bool} {Q A Q' A' : Type}
    {base : Api Layers Q A} {scheduler : Api Layers Q' A'} {initial : Layers} {inv : Point → Prop}
    {dev0 : D} {ready after : State} {due waits changed marked : Bool} {went : iface.Went}
    (scheduleLift : ∀ {before after}, PollReach tcp udp
      (chainScheduleApi NetworkOps (TransportOps).LayerInst scheduler) before after →
      PollReach tcp udp base before after)
    (tcpSpec : TcpEgressTurnSpec driver now tcp udp isIp
      (pollAddressedTransportApi tcp udp base) initial inv)
    (invIdle : TcpIdleInv tcp inv inv)
    (replayActive : TcpActiveReplayAtCursor driver now tcp udp
      (pollAddressedTransportApi tcp udp base) initial inv isIp dev0)
    (replayUdp : ∀ {dev0 : D}, UdpStepOutcomeAtCursor driver now tcp udp
      (pollAddressedTransportApi tcp udp base) initial inv isIp dev0)
    (cursor : EgressCursor driver now tcp udp (pollAddressedTransportApi tcp udp base)
      initial inv dev0 ready)
    (_eligibility : EgressEligibility tcp udp ready udpEmpty tcpIdle due waits)
    (active : (due || waits) = true)
    (returned : iface.egress.InterfaceOf.turn isIp driver tcp udp ready.ifaceState now
      ready.dev ready.sockets (due, waits) changed =
      ok (went, after.ifaceState, after.dev, after.sockets, marked)) :
    TurnHistoryOutcome driver now tcp udp (pollAddressedTransportApi tcp udp base)
      initial inv dev0 went after :=
  egress_turn_of_native_turns
    (fun cursor' step => tcp_turn_of_addressed_transports scheduleLift tcpSpec.rowsLaw tcpSpec.invRelated
      invIdle tcpSpec.wakeInv tcpSpec.doneInv (TcpActiveReplayAtCursor.activeOutcome replayActive) cursor' step)
    (fun cursor' step => udp_turn_with_addressed_replay
      (fun cursor'' ran => replayUdp cursor'' ran) cursor' step)
    cursor active returned

/-- Use the actual UDP step to preserve the socket facts alongside the
caller's layer invariant. -/
theorem UdpStepReplay.with_socket_live
    {Q A : Type} {api : Api Layers Q A} {extra : Point → Prop}
    {before : Point} {ready : State} {isIp due : Bool}
    (rows : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (live : ConcreteSocketsReady tcp udp ready)
    (activeReadable : ∀ {after : State} {went : iface.Went} {control joined ops},
      went ≠ .Nothing →
      TurnStepJoinedByRows driver tcp udp now before.concrete.ifaceState before.concrete.dev
        before.concrete.sockets before.control before.joined went ops
        after.ifaceState after.dev after.sockets control joined →
      ∃ count, udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count
        after.sockets.udp.udp.rows = ok count)
    (replay : UdpStepReplay (driver := driver) (now := now) (tcp := tcp) (udp := udp)
      api extra isIp due before ready) :
    UdpStepReplay (driver := driver) (now := now) (tcp := tcp) (udp := udp)
      api (fun p => LiveEgressPoint tcp (ConcreteSocketsReady tcp udp) p ∧ extra p)
      isIp due before ready := by
  intro after went selected returned
  obtain ⟨control, joined, ops, matched, reached, kept⟩ := replay selected returned
  have sockets : ConcreteSocketsReady tcp udp after := by
    by_cases quiet : went = .Nothing
    · subst went
      rcases after with ⟨s, dev, set⟩
      obtain ⟨rfl, rfl, _, prepared, rfl⟩ := udp_step_nothing_inv returned
      exact prefixSockets_of_udp_prepare_none rows live prepared
    · exact PrefixSockets.udp_step_active rows live (activeReadable quiet matched) quiet returned
  exact ⟨control, joined, ops, matched, reached, ⟨matched.post_related, sockets⟩, kept⟩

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

/-- A successful bare UDP step with UDP selected advances the transport
scheduler at the current tick and records the transmitted frame. -/
theorem bare_udp_sent_replay_of_layerStatesLive
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {point : Point} {after : State} (live : LayerStatesLive bundle point.joined)
    (related : point.related)
    (second : point.concrete.ifaceState.stack.turn = .Second)
    (medium : point.concrete.ifaceState.stack.link.medium = .Ip)
    (own : StackDriven.Own
      (⟨point.concrete.ifaceState.stack, ⟨point.concrete.sockets.tcp.host, point.concrete.sockets.udp.udp⟩⟩ :
        StackDriven.State R MB TM B G C O UM U P Rows Addr))
    (payloadFits : IpPayloadFitsMtu point.concrete.ifaceState.stack.ip)
    (deviceExact : DeviceTransmitExact driver point.concrete.dev now)
    (sent : iface.egress.InterfaceOf.udp_step true driver tcp udp point.concrete.ifaceState now
      point.concrete.dev point.concrete.sockets = ok (.Sent, after.toTuple)) :
    ∃ joined op,
      PollReach tcp udp (chainScheduleApi NetworkOps (TransportOps).LayerInst (chainApi (pairApi a₃ a₄)))
        point.joined joined ∧
      LayerStatesLive bundle joined ∧
      Related after.ifaceState after.sockets { point.control with transportPending := .Nothing } joined ∧
      TxDeviceTrace driver now point.concrete.dev [op] after.dev := by
  let s := point.concrete.ifaceState.stack
  let u := udp.fictionet_layer_udpmemoryMemoryInst
  obtain ⟨unit, header, total, written, grant, frame, _, offered, fast, size, lent, emitted, wire,
    stateWrite, socketsWrite⟩ := udp_ip_step_sent_operations driver tcp udp sent
  have totalLen : total.val = header.len.val + unit.len.val := by
    have added := UScalar.add_equiv header.len unit.len
    rw [size] at added
    exact added.2.1
  obtain ⟨carried, ipHeader⟩ := StackGlue.tx_ip_header_now_inv fast
  have least := (ip_ready_header_state ipHeader).2
  have enabled := ip_ready_next_hop_enabled carried ipHeader
  have fits := bare_ip_offer_fits_link_of_payload_bounds own medium payloadFits ipHeader
  obtain ⟨_, _, _, _, _, _, udpLog, _, _, _, ipLive, _, udpLive, _, _⟩ := live.unpacked
  rw [show point.joined = joinedView point.concrete.ifaceState point.concrete.sockets point.control from related]
    at ipLive udpLive
  obtain ⟨actual, udpOut, _, ranPrepare, _, _, gave⟩ :=
    bundle.m₄.lawful.prepare s.last_now trivial ⟨udpLog, udpLive⟩
  obtain ⟨offerEq, stateEq⟩ := Library.ok_pair_inj (ranPrepare.symm.trans offered)
  subst actual
  subst udpOut
  have sized := (gave unit rfl).2.1
  let plan : tx.IpPlan := ⟨header.len, total, unit.requested⟩
  let stagedState : State := { point.concrete with
    ifaceState := { point.concrete.ifaceState with stack := { s with turn := .Second } }
    sockets := { point.concrete.sockets with udp := { point.concrete.sockets.udp with udp := written } } }
  let control : Control := { point.control with transportPending := .Upper header.len unit.requested total }
  let staged : Point := ⟨stagedState, control, joinedView stagedState.ifaceState stagedState.sockets control⟩
  change DeviceTransmitExact driver staged.concrete.dev now at deviceExact
  cases transmit_receipt_of_lent lent with
  | granted transmit enough =>
    have exactGrant := deviceExact transmit enough
    have head : plan.hdr_len ≤ plan.total := by change header.len.val ≤ total.val; omega
    have wrapLength : ∀ {packet bytes : Slice U8} {ip}, packet.length = plan.total.val →
        (StackDriven.Prepare.ipLayer R MB).wrap s.ip s.last_now plan.request packet =
          ok (ip, bytes) → bytes.length = packet.length := by
      intro packet bytes ip packetLen wrapped
      change packet.length = total.val at packetLen
      exact ip_live_wrap_length (packet := packet) bundle.m₂ ipLive ipHeader (by omega)
        (by simpa only [packetLen, totalLen, Nat.add_sub_cancel_left] using sized) wrapped
    obtain ⟨joined, wrote, kept⟩ := udp_bare_emit_to_joined (staged := staged) (plan := plan)
      (header := header) rfl rfl rfl medium ipHeader enabled fits
      wrapLength head exactGrant emitted
    have outRelated : Related after.ifaceState after.sockets
        { point.control with transportPending := .Nothing } joined := by
      change joined = _ at kept ⊢
      rw [stateWrite, socketsWrite]
      exact kept
    let outer : layer.Header fictionet_interface_frames.Device := ⟨header.len, (), header.least⟩
    have ready : (NetworkOps).LayerInst.header point.joined.lower unit.requested =
        ok (.Now outer, staged.joined.lower) := by
      rw [show point.joined = joinedView point.concrete.ifaceState point.concrete.sockets point.control from related]
      exact StackGlue.bare_network_header s point.control.networkPending unit.requested header
        medium ipHeader enabled fits
    have prepared : (TransportOps).LayerInst.prepare point.joined.upper s.last_now =
        ok (some unit, staged.joined.upper) := by
      rw [show point.joined = joinedView point.concrete.ifaceState point.concrete.sockets point.control from related]
      have selected := pair_prepare_udp_ready Tcp u point.concrete.sockets.tcp.host
        point.concrete.sockets.tcp.host point.concrete.sockets.udp.udp written .Second point.control.holder
        s.last_now unit offered (by intro impossible; cases impossible)
      simp only [joinedView, second]
      exact selected
    have grantLength : grant.length = max total.val outer.least.val := by
      change grant.len.val = max total.val header.least.val
      rw [exactGrant, least]
      exact (max_eq_left (Nat.zero_le _)).symm
    have settled := congrArg (fun state : Layers => state.pending)
      (show joined = joinedView after.ifaceState after.sockets
        { point.control with transportPending := .Nothing } from outRelated)
    change joined.pending = .Nothing at settled
    obtain ⟨room, assembled, replay⟩ := scheduled_upper_send_of_live_emitter live prepared ready
      totalLen grantLength wrote settled
    have reached : PollReach tcp udp
        (chainScheduleApi NetworkOps (TransportOps).LayerInst (chainApi (pairApi a₃ a₄)))
        point.joined joined := scheduled_upper_send_reaches .start replay
    exact ⟨joined, _, reached, layerStatesLive_of_schedule_from live reached, outRelated,
      .sent transmit exactGrant wire (.nil _)⟩

/-- Replay an Ethernet send with UDP selected using the actual prepared
neighbour, granted buffer, and padded frame from the native step. -/
theorem ethernet_udp_sent_replay_of_layerStatesLive
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {point : Point} {after : State}
    (live : LayerStatesLive bundle point.joined)
    (related : point.related)
    (second : point.concrete.ifaceState.stack.turn = .Second)
    (medium : point.concrete.ifaceState.stack.link.medium = .Ethernet)
    (coherent : LinkLayerArp.LinkCoherent point.concrete.ifaceState.stack.link)
    (deviceExact : DeviceTransmitExact driver point.concrete.dev now)
    (sent : iface.egress.InterfaceOf.udp_step false driver tcp udp point.concrete.ifaceState now
      point.concrete.dev point.concrete.sockets = ok (.Sent, after.toTuple)) :
    ∃ joined op,
      PollReach tcp udp (chainScheduleApi NetworkOps (TransportOps).LayerInst (chainApi (pairApi a₃ a₄)))
        point.joined joined ∧
      LayerStatesLive bundle joined ∧
      Related after.ifaceState after.sockets { point.control with transportPending := .Nothing } joined ∧
      TxDeviceTrace driver now point.concrete.dev [op] after.dev := by
  let s := point.concrete.ifaceState.stack
  let u := udp.fictionet_layer_udpmemoryMemoryInst
  obtain ⟨unit, header, link, mac, offset, total, written, grant, frame, _, offered, ipHeader, sentTo,
    headerSize, packetSize, lent, emitted, wire, stateWrite, socketsWrite⟩ :=
      udp_eth_step_sent_operations driver tcp udp sent
  have offsetSize : HEADER.val + header.len.val < 2 ^ UScalarTy.Usize.numBits ∧
      offset.val = HEADER.val + header.len.val := by
    have added := UScalar.add_equiv HEADER header.len
    rw [headerSize] at added
    exact ⟨added.1, added.2.1⟩
  obtain ⟨offsetBound, offsetLen⟩ := offsetSize
  have totalLen : total.val = offset.val + unit.len.val := by
    have added := UScalar.add_equiv offset unit.len
    rw [packetSize] at added
    exact added.2.1
  have linkReady := LinkLayerArp.ethernet_send_to_prepared medium sentTo
  have firstHeader := (LinkEffect.send_to_header_now StackEffect.Tx.linkMem s.link link header.requested
    HEADER MIN_FRAME mac linkReady).2
  obtain ⟨linkHeader, chosen, stagedMedium⟩ := LinkLayerArp.ethernet_header_destination coherent medium linkReady
  obtain ⟨_, _, _, _, _, _, udpLog, _, _, _, ipLive, _, udpLive, _, _⟩ := live.unpacked
  rw [show point.joined = joinedView point.concrete.ifaceState point.concrete.sockets point.control from related]
    at ipLive udpLive
  obtain ⟨actual, udpOut, _, ranPrepare, _, _, gave⟩ :=
    bundle.m₄.lawful.prepare s.last_now trivial ⟨udpLog, udpLive⟩
  obtain ⟨offerEq, stateEq⟩ := Library.ok_pair_inj (ranPrepare.symm.trans offered)
  subst actual
  subst udpOut
  have sized := (gave unit rfl).2.1
  let frameLen := if total < MIN_FRAME then MIN_FRAME else total
  let plan : tx.EthPlan := ⟨offset, total, frameLen, mac, unit.requested, header.requested⟩
  let stagedState : State := { point.concrete with
    ifaceState := { point.concrete.ifaceState with stack := { s with turn := .Second, link } }
    sockets := { point.concrete.sockets with udp := { point.concrete.sockets.udp with udp := written } } }
  let control : Control := { point.control with transportPending := .Upper offset unit.requested total }
  let staged : Point := ⟨stagedState, control, joinedView stagedState.ifaceState stagedState.sockets control⟩
  cases transmit_receipt_of_lent lent with
  | granted transmit enough =>
    have exactGrant := deviceExact transmit enough
    have roomLink : HEADER ≤ plan.hdr_len := by change HEADER.val ≤ offset.val; omega
    have roomIp : plan.hdr_len ≤ plan.total := by change offset.val ≤ total.val; omega
    have frameFits : plan.total ≤ plan.frame_len := by
      change total ≤ frameLen
      unfold frameLen
      split
      · exact le_of_lt (by assumption)
      · exact le_rfl
    have wrapLength : ∀ {packet bytes : Slice U8} {ip},
        packet.length + HEADER.val = plan.total.val →
        (StackDriven.Prepare.ipLayer R MB).wrap s.ip s.last_now unit.requested packet =
          ok (ip, bytes) → bytes.length = packet.length := by
      intro packet bytes ip packetLen wrapped
      change packet.length + HEADER.val = total.val at packetLen
      have payloadLength : packet.length - header.len.val = unit.len.val := by omega
      exact ip_live_wrap_length (packet := packet) bundle.m₂ ipLive ipHeader (by omega)
        (payloadLength.symm ▸ sized) wrapped
    obtain ⟨joined, wrote, kept⟩ := udp_ethernet_emit_to_joined (staged := staged) (plan := plan)
      rfl rfl rfl stagedMedium ipHeader linkHeader chosen wrapLength roomLink roomIp frameFits exactGrant emitted
    have outRelated : Related after.ifaceState after.sockets
        { point.control with transportPending := .Nothing } joined := by
      change joined = _ at kept ⊢
      rw [stateWrite, socketsWrite]
      exact kept
    let outer : layer.Header fictionet_interface_frames.Device := ⟨offset, (), MIN_FRAME⟩
    have ipLeast : HEADER + header.least = ok HEADER := by
      rw [(ip_ready_header_state ipHeader).2]
      have zero : (0#usize : Usize).val = 0 := rfl
      obtain ⟨sum, added, len⟩ :=
        Library.ok_of_spec (Usize.add_spec (x := HEADER) (y := 0#usize)
          (by rw [Usize.max, Usize.numBits, zero, Nat.add_zero]; omega))
      rw [added, show sum = HEADER from UScalar.eq_of_val_eq (len.trans (Nat.add_zero _))]
    have ready : (NetworkOps).LayerInst.header point.joined.lower unit.requested =
        ok (.Now outer, staged.joined.lower) := by
      rw [show point.joined = joinedView point.concrete.ifaceState point.concrete.sockets point.control from related]
      have minFits : ¬ MIN_FRAME < HEADER := by rw [MIN_FRAME, HEADER]; decide
      exact ethernet_network_header s point.control.networkPending unit.requested header link s.ip offset
        ipHeader firstHeader minFits ipLeast headerSize
    have prepared : (TransportOps).LayerInst.prepare point.joined.upper s.last_now =
        ok (some unit, staged.joined.upper) := by
      rw [show point.joined = joinedView point.concrete.ifaceState point.concrete.sockets point.control from related]
      have selected := pair_prepare_udp_ready Tcp u point.concrete.sockets.tcp.host
        point.concrete.sockets.tcp.host point.concrete.sockets.udp.udp written .Second point.control.holder
        s.last_now unit offered (by intro impossible; cases impossible)
      simp only [joinedView, second]
      exact selected
    have grantLength : grant.length = max total.val outer.least.val := by
      change grant.len.val = max total.val MIN_FRAME.val
      rw [exactGrant]
      change frameLen.val = max total.val MIN_FRAME.val
      unfold frameLen
      split
      · rename_i short
        change total.val < MIN_FRAME.val at short
        exact (max_eq_right (le_of_lt short)).symm
      · rename_i enough
        change ¬ total.val < MIN_FRAME.val at enough
        exact (max_eq_left (le_of_not_gt enough)).symm
    have settled := congrArg (fun state : Layers => state.pending)
      (show joined = joinedView after.ifaceState after.sockets
        { point.control with transportPending := .Nothing } from outRelated)
    obtain ⟨room, assembled, replay⟩ := scheduled_upper_send_of_live_emitter live prepared ready
      totalLen grantLength wrote settled
    have reached : PollReach tcp udp
        (chainScheduleApi NetworkOps (TransportOps).LayerInst (chainApi (pairApi a₃ a₄)))
        point.joined joined := scheduled_upper_send_reaches .start replay
    exact ⟨joined, _, reached, layerStatesLive_of_schedule_from live reached, outRelated,
      .sent transmit exactGrant wire (.nil _)⟩

/-- A successful bare TCP step with TCP selected advances the transport
scheduler at the current tick and records the transmitted frame. -/
theorem bare_tcp_sent_replay_of_layerStatesLive
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {point : Point} {after : State} (live : LayerStatesLive bundle point.joined)
    (rows : RowsLawful TcpRows)
    (related : RelatedByRows TcpRows point.concrete.ifaceState point.concrete.sockets point.control point.joined)
    (first : point.concrete.ifaceState.stack.turn = .First)
    (medium : point.concrete.ifaceState.stack.link.medium = .Ip)
    (own : StackDriven.Own
      (⟨point.concrete.ifaceState.stack, ⟨point.concrete.sockets.tcp.host, point.concrete.sockets.udp.udp⟩⟩ :
        StackDriven.State R MB TM B G C O UM U P Rows Addr))
    (payloadFits : IpPayloadFitsMtu point.concrete.ifaceState.stack.ip)
    (deviceExact : DeviceTransmitExact driver point.concrete.dev now)
    (sent : iface.egress.InterfaceOf.tcp_step true driver tcp udp point.concrete.ifaceState now
      point.concrete.dev point.concrete.sockets = ok (.Sent, after.toTuple)) :
    ∃ joined op,
      PollReach tcp udp (chainScheduleApi NetworkOps (TransportOps).LayerInst (chainApi (pairApi a₃ a₄)))
        point.joined joined ∧
      LayerStatesLive bundle joined ∧
      RelatedByRows TcpRows after.ifaceState after.sockets
        { point.control with transportPending := .Nothing } joined ∧
      TxDeviceTrace driver now point.concrete.dev [op] after.dev := by
  let s := point.concrete.ifaceState.stack
  let u := udp.fictionet_layer_udpmemoryMemoryInst
  obtain ⟨unit, header, total, written, grant, frame, _, offered, fast, size, lent, emitted, wire,
    stateWrite, socketsWrite⟩ := tcp_ip_step_sent_operations driver tcp udp sent
  have totalLen : total.val = header.len.val + unit.len.val := by
    have added := UScalar.add_equiv header.len unit.len
    rw [size] at added
    exact added.2.1
  obtain ⟨carried, ipHeader⟩ := StackGlue.tx_ip_header_now_inv fast
  have least := (ip_ready_header_state ipHeader).2
  have enabled := ip_ready_next_hop_enabled carried ipHeader
  have fits := bare_ip_offer_fits_link_of_payload_bounds own medium payloadFits ipHeader
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ipLive, _, _, _, _⟩ := live.unpacked
  rw [related.2] at ipLive
  let plan : tx.IpPlan := ⟨header.len, total, unit.requested⟩
  let stagedState : State := { point.concrete with
    ifaceState := { point.concrete.ifaceState with stack := { s with turn := .First } }
    sockets := { point.concrete.sockets with tcp := { point.concrete.sockets.tcp with host := written } } }
  let control : Control := { point.control with transportPending := .Upper header.len unit.requested total }
  let staged : Point := ⟨stagedState, control, joinedView stagedState.ifaceState stagedState.sockets control⟩
  let view := joinedView point.concrete.ifaceState point.concrete.sockets point.control
  have nativePrepared : (TransportOps).LayerInst.prepare view.upper s.last_now =
      ok (some unit, staged.joined.upper) := by
    have selected := pair_prepare_tcp_ready Tcp u point.concrete.sockets.tcp.host written
      point.concrete.sockets.udp.udp point.concrete.sockets.udp.udp .First point.control.holder
      s.last_now unit offered (by intro impossible; cases impossible)
    simp only [view, joinedView, first]
    exact selected
  obtain ⟨_, prepared, agreesPrepared⟩ := transport_prepare_rows rows related.1 nativePrepared
  rw [show withTcpRows view point.joined.upper.first.rows = point.joined from related.2.symm] at prepared
  have sized := scheduled_transport_offer_sized_of_live live prepared
  change DeviceTransmitExact driver staged.concrete.dev now at deviceExact
  cases transmit_receipt_of_lent lent with
  | granted transmit enough =>
    have exactGrant := deviceExact transmit enough
    have head : plan.hdr_len ≤ plan.total := by change header.len.val ≤ total.val; omega
    have wrapLength : ∀ {packet bytes : Slice U8} {ip}, packet.length = plan.total.val →
        (StackDriven.Prepare.ipLayer R MB).wrap s.ip s.last_now plan.request packet =
          ok (ip, bytes) → bytes.length = packet.length := by
      intro packet bytes ip packetLen wrapped
      change packet.length = total.val at packetLen
      exact ip_live_wrap_length (packet := packet) bundle.m₂ ipLive ipHeader (by omega)
        (by simpa only [packetLen, totalLen, Nat.add_sub_cancel_left] using sized) wrapped
    obtain ⟨joined, wrote, kept⟩ := tcp_bare_emit_to_joined (staged := staged) (plan := plan)
      (header := header) rfl rfl rfl medium ipHeader enabled fits
      wrapLength head exactGrant emitted
    have outRelated : Related after.ifaceState after.sockets
        { point.control with transportPending := .Nothing } joined := by
      change joined = _ at kept ⊢
      rw [stateWrite, socketsWrite]
      exact kept
    let outer : layer.Header fictionet_interface_frames.Device := ⟨header.len, (), header.least⟩
    have ready : (NetworkOps).LayerInst.header point.joined.lower unit.requested =
        ok (.Now outer, staged.joined.lower) := by
      rw [related.2]
      exact StackGlue.bare_network_header s point.control.networkPending unit.requested header
        medium ipHeader enabled fits
    have grantLength : grant.length = max total.val outer.least.val := by
      change grant.len.val = max total.val header.least.val
      rw [exactGrant, least]
      exact (max_eq_left (Nat.zero_le _)).symm
    have settled := congrArg (fun state : Layers => state.pending)
      (show joined = joinedView after.ifaceState after.sockets
        { point.control with transportPending := .Nothing } from outRelated)
    change joined.pending = .Nothing at settled
    obtain ⟨writtenRows, wroteRows, agreesWritten⟩ := iface_emit_rows rows agreesPrepared wrote
    obtain ⟨room, assembled, replay⟩ := scheduled_upper_send_of_live_emitter live prepared ready
      totalLen grantLength wroteRows settled
    have reached : PollReach tcp udp
        (chainScheduleApi NetworkOps (TransportOps).LayerInst (chainApi (pairApi a₃ a₄)))
        point.joined (withTcpRows joined writtenRows) := scheduled_upper_send_reaches .start replay
    exact ⟨_, _, reached, layerStatesLive_of_schedule_from live reached, outRelated.byRows.writeTcpRows agreesWritten,
      .sent transmit exactGrant wire (.nil _)⟩

/-- Replay an Ethernet send with TCP selected using the actual prepared
neighbour, granted buffer, and padded frame from the native step. -/
theorem ethernet_tcp_sent_replay_of_layerStatesLive
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {point : Point} {after : State}
    (live : LayerStatesLive bundle point.joined)
    (rows : RowsLawful TcpRows)
    (related : RelatedByRows TcpRows point.concrete.ifaceState point.concrete.sockets point.control point.joined)
    (first : point.concrete.ifaceState.stack.turn = .First)
    (medium : point.concrete.ifaceState.stack.link.medium = .Ethernet)
    (coherent : LinkLayerArp.LinkCoherent point.concrete.ifaceState.stack.link)
    (deviceExact : DeviceTransmitExact driver point.concrete.dev now)
    (sent : iface.egress.InterfaceOf.tcp_step false driver tcp udp point.concrete.ifaceState now
      point.concrete.dev point.concrete.sockets = ok (.Sent, after.toTuple)) :
    ∃ joined op,
      PollReach tcp udp (chainScheduleApi NetworkOps (TransportOps).LayerInst (chainApi (pairApi a₃ a₄)))
        point.joined joined ∧
      LayerStatesLive bundle joined ∧
      RelatedByRows TcpRows after.ifaceState after.sockets
        { point.control with transportPending := .Nothing } joined ∧
      TxDeviceTrace driver now point.concrete.dev [op] after.dev := by
  let s := point.concrete.ifaceState.stack
  let u := udp.fictionet_layer_udpmemoryMemoryInst
  obtain ⟨unit, header, link, mac, offset, total, written, grant, frame, _, offered, fastHeader, sentTo,
    headerSize, packetSize, lent, emitted, wire, stateWrite, socketsWrite⟩ :=
      tcp_eth_step_sent_operations driver tcp udp sent
  have offsetSize : HEADER.val + header.len.val < 2 ^ UScalarTy.Usize.numBits ∧
      offset.val = HEADER.val + header.len.val := by
    have added := UScalar.add_equiv HEADER header.len
    rw [headerSize] at added
    exact ⟨added.1, added.2.1⟩
  obtain ⟨offsetBound, offsetLen⟩ := offsetSize
  have totalLen : total.val = offset.val + unit.len.val := by
    have added := UScalar.add_equiv offset unit.len
    rw [packetSize] at added
    exact added.2.1
  obtain ⟨_, ipHeader⟩ := StackGlue.tx_ip_header_now_inv fastHeader
  have linkReady := LinkLayerArp.ethernet_send_to_prepared medium sentTo
  have firstHeader := (LinkEffect.send_to_header_now StackEffect.Tx.linkMem s.link link header.requested
    HEADER MIN_FRAME mac linkReady).2
  obtain ⟨linkHeader, chosen, stagedMedium⟩ := LinkLayerArp.ethernet_header_destination coherent medium linkReady
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ipLive, _, _, _, _⟩ := live.unpacked
  rw [related.2] at ipLive
  let frameLen := if total < MIN_FRAME then MIN_FRAME else total
  let plan : tx.EthPlan := ⟨offset, total, frameLen, mac, unit.requested, header.requested⟩
  let stagedState : State := { point.concrete with
    ifaceState := { point.concrete.ifaceState with stack := { s with turn := .First, link } }
    sockets := { point.concrete.sockets with tcp := { point.concrete.sockets.tcp with host := written } } }
  let control : Control := { point.control with transportPending := .Upper offset unit.requested total }
  let staged : Point := ⟨stagedState, control, joinedView stagedState.ifaceState stagedState.sockets control⟩
  let view := joinedView point.concrete.ifaceState point.concrete.sockets point.control
  have nativePrepared : (TransportOps).LayerInst.prepare view.upper s.last_now =
      ok (some unit, staged.joined.upper) := by
    have selected := pair_prepare_tcp_ready Tcp u point.concrete.sockets.tcp.host written
      point.concrete.sockets.udp.udp point.concrete.sockets.udp.udp .First point.control.holder
      s.last_now unit offered (by intro impossible; cases impossible)
    simp only [view, joinedView, first]
    exact selected
  obtain ⟨_, prepared, agreesPrepared⟩ := transport_prepare_rows rows related.1 nativePrepared
  rw [show withTcpRows view point.joined.upper.first.rows = point.joined from related.2.symm] at prepared
  have sized := scheduled_transport_offer_sized_of_live live prepared
  cases transmit_receipt_of_lent lent with
  | granted transmit enough =>
    have exactGrant := deviceExact transmit enough
    have roomLink : HEADER ≤ plan.hdr_len := by change HEADER.val ≤ offset.val; omega
    have roomIp : plan.hdr_len ≤ plan.total := by change offset.val ≤ total.val; omega
    have frameFits : plan.total ≤ plan.frame_len := by
      change total ≤ frameLen
      unfold frameLen
      split
      · exact le_of_lt (by assumption)
      · exact le_rfl
    have wrapLength : ∀ {packet bytes : Slice U8} {ip},
        packet.length + HEADER.val = plan.total.val →
        (StackDriven.Prepare.ipLayer R MB).wrap s.ip s.last_now unit.requested packet =
          ok (ip, bytes) → bytes.length = packet.length := by
      intro packet bytes ip packetLen wrapped
      change packet.length + HEADER.val = total.val at packetLen
      have payloadLength : packet.length - header.len.val = unit.len.val := by omega
      exact ip_live_wrap_length (packet := packet) bundle.m₂ ipLive ipHeader (by omega)
        (payloadLength.symm ▸ sized) wrapped
    obtain ⟨joined, wrote, kept⟩ := tcp_ethernet_emit_to_joined (staged := staged) (plan := plan)
      rfl rfl rfl stagedMedium ipHeader linkHeader chosen wrapLength roomLink roomIp frameFits exactGrant emitted
    have outRelated : Related after.ifaceState after.sockets
        { point.control with transportPending := .Nothing } joined := by
      change joined = _ at kept ⊢
      rw [stateWrite, socketsWrite]
      exact kept
    let outer : layer.Header fictionet_interface_frames.Device := ⟨offset, (), MIN_FRAME⟩
    have ipLeast : HEADER + header.least = ok HEADER := by
      rw [(ip_ready_header_state ipHeader).2]
      have zero : (0#usize : Usize).val = 0 := rfl
      obtain ⟨sum, added, len⟩ :=
        Library.ok_of_spec (Usize.add_spec (x := HEADER) (y := 0#usize)
          (by rw [Usize.max, Usize.numBits, zero, Nat.add_zero]; omega))
      rw [added, show sum = HEADER from UScalar.eq_of_val_eq (len.trans (Nat.add_zero _))]
    have ready : (NetworkOps).LayerInst.header point.joined.lower unit.requested =
        ok (.Now outer, staged.joined.lower) := by
      rw [related.2]
      have minFits : ¬ MIN_FRAME < HEADER := by rw [MIN_FRAME, HEADER]; decide
      exact ethernet_network_header s point.control.networkPending unit.requested header link s.ip offset
        ipHeader firstHeader minFits ipLeast headerSize
    have grantLength : grant.length = max total.val outer.least.val := by
      change grant.len.val = max total.val MIN_FRAME.val
      rw [exactGrant]
      change frameLen.val = max total.val MIN_FRAME.val
      unfold frameLen
      split
      · rename_i short
        change total.val < MIN_FRAME.val at short
        exact (max_eq_right (le_of_lt short)).symm
      · rename_i enough
        change ¬ total.val < MIN_FRAME.val at enough
        exact (max_eq_left (le_of_not_gt enough)).symm
    have settled := congrArg (fun state : Layers => state.pending)
      (show joined = joinedView after.ifaceState after.sockets
        { point.control with transportPending := .Nothing } from outRelated)
    obtain ⟨writtenRows, wroteRows, agreesWritten⟩ := iface_emit_rows rows agreesPrepared wrote
    obtain ⟨room, assembled, replay⟩ := scheduled_upper_send_of_live_emitter live prepared ready
      totalLen grantLength wroteRows settled
    have reached : PollReach tcp udp
        (chainScheduleApi NetworkOps (TransportOps).LayerInst (chainApi (pairApi a₃ a₄)))
        point.joined (withTcpRows joined writtenRows) := scheduled_upper_send_reaches .start replay
    exact ⟨_, _, reached, layerStatesLive_of_schedule_from live reached, outRelated.byRows.writeTcpRows agreesWritten,
      .sent transmit exactGrant wire (.nil _)⟩

/-- A native UDP send preserves the caller's TCP table and the joined
table's observation relation while advancing the complete scheduler. -/
theorem udp_sent_replay_by_rows
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {isIp : Bool} {point : Point} {after : State} (live : LayerStatesLive bundle point.joined)
    (related : RelatedByRows TcpRows point.concrete.ifaceState point.concrete.sockets point.control point.joined)
    (second : point.concrete.ifaceState.stack.turn = .Second)
    (medium : point.concrete.ifaceState.stack.link.medium = if isIp then .Ip else .Ethernet)
    (own : isIp = true → StackDriven.Own
      (⟨point.concrete.ifaceState.stack, ⟨point.concrete.sockets.tcp.host, point.concrete.sockets.udp.udp⟩⟩ :
        StackDriven.State R MB TM B G C O UM U P Rows Addr))
    (payloadFits : isIp = true →
      IpPayloadFitsMtu point.concrete.ifaceState.stack.ip)
    (coherent : isIp = false → LinkLayerArp.LinkCoherent point.concrete.ifaceState.stack.link)
    (deviceExact : DeviceTransmitExact driver point.concrete.dev now)
    (sent : iface.egress.InterfaceOf.udp_step isIp driver tcp udp point.concrete.ifaceState now
      point.concrete.dev point.concrete.sockets = ok (.Sent, after.toTuple)) :
    ∃ joined op,
      PollReach tcp udp (chainScheduleApi NetworkOps (TransportOps).LayerInst (chainApi (pairApi a₃ a₄)))
        point.joined joined ∧
      LayerStatesLive bundle joined ∧
      RelatedByRows TcpRows after.ifaceState after.sockets
        { point.control with transportPending := .Nothing } joined ∧
      TxDeviceTrace driver now point.concrete.dev [op] after.dev := by
  let replacement : sockets.tcp.TcpSockets TM TE B G C O := { point.concrete.sockets.tcp with
    host := { point.concrete.sockets.tcp.host with rows := point.joined.upper.first.rows } }
  let view : Point := { point with concrete := { point.concrete with
    sockets := { point.concrete.sockets with tcp := replacement } } }
  let out : State := { after with sockets := { after.sockets with tcp := replacement } }
  have matchView : view.related := related.2
  have framed : iface.egress.InterfaceOf.udp_step isIp driver tcp udp view.concrete.ifaceState now
      view.concrete.dev view.concrete.sockets = ok (.Sent, out.toTuple) :=
    udp_step_with_tcp isIp sent replacement
  have ran : ∃ joined op,
      PollReach tcp udp (chainScheduleApi NetworkOps (TransportOps).LayerInst (chainApi (pairApi a₃ a₄)))
        point.joined joined ∧ LayerStatesLive bundle joined ∧
      Related out.ifaceState out.sockets { point.control with transportPending := .Nothing } joined ∧
      TxDeviceTrace driver now point.concrete.dev [op] after.dev := by
    cases isIp with
    | false =>
      exact ethernet_udp_sent_replay_of_layerStatesLive (point := view)
        live matchView second medium (coherent rfl) deviceExact framed
    | true =>
      refine bare_udp_sent_replay_of_layerStatesLive (point := view)
        live matchView second medium ?_ (payloadFits rfl) deviceExact framed
      have invariants := own rfl
      exact ⟨invariants.link_due, invariants.link_clock, invariants.ip_fits_link, invariants.ip_clock⟩
  obtain ⟨joined, op, reached, kept, written, trace⟩ := ran
  have writtenView : joined = joinedView out.ifaceState out.sockets
      { point.control with transportPending := .Nothing } := written
  have postRows : joined.upper.first.rows = point.joined.upper.first.rows := by
    rw [writtenView]
    rfl
  refine ⟨joined, op, reached, kept, ⟨?_, ?_⟩, trace⟩
  · rw [postRows, udp_step_tcp_eq isIp sent]
    exact related.1
  · rw [postRows, writtenView]
    simp only [joinedView, withTcpRows]
    rw [udp_step_tcp_eq isIp sent]

/-- Replay a native lower step from the two network histories and the stack's
clock and cached-deadline facts. -/
theorem lower_step_replay_of_network_live
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {point : Point} {answer : iface.Went} {stack : Stack R MB} {dev : D}
    (linkLive : ∃ log history, Rel₁ point.joined.lower.lower log history)
    (ipLive : ∃ log history, Rel₂ point.joined.lower.upper log history)
    (related : RelatedByRows TcpRows point.concrete.ifaceState point.concrete.sockets
      point.control point.joined)
    (ready : LowerStackReady point.concrete.ifaceState.stack)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (deviceExact : DeviceTransmitExact driver point.concrete.dev now)
    (step : iface.egress.InterfaceOf.lower_step driver point.concrete.ifaceState.stack now
      point.concrete.dev = ok (answer, stack, dev)) :
    ∃ control joined output,
      let next : Point := ⟨{ point.concrete with
        ifaceState := { point.concrete.ifaceState with stack }, dev }, control, joined⟩
      LowerCall driver now Tcp udp.fictionet_layer_udpmemoryMemoryInst point answer output next ∧
      RelatedByRows TcpRows next.concrete.ifaceState next.concrete.sockets next.control next.joined := by
  obtain ⟨_, _, linkLive⟩ := linkLive
  obtain ⟨_, _, ipLive⟩ := ipLive
  rw [congrArg (fun state : Layers => state.lower.lower) related.2] at linkLive
  rw [congrArg (fun state : Layers => state.lower.upper) related.2] at ipLive
  exact lower_step_replay_by_rows bundle.m₁ bundle.m₂ bundle.insideRetry linkLive ipLive related
    ready sizeBound deviceExact step

/-- Replay a native lower step and carry the connected Link/IP history to
its exact output. This works while the transport retry's prepare is pending. -/
theorem lower_step_replay_of_network_history
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {point : Point} {answer : iface.Went} {stack : Stack R MB} {dev : D} {history : _}
    (network : ChainInv StackDriven.Prepare.linkTakes (StackDriven.Prepare.ipTakes R MB)
      (fun s h => ∃ log, Rel₁ s log h) (fun s h => ∃ log, Rel₂ s log h) point.joined.lower history)
    (related : RelatedByRows TcpRows point.concrete.ifaceState point.concrete.sockets
      point.control point.joined)
    (ready : LowerStackReady point.concrete.ifaceState.stack)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (deviceExact : DeviceTransmitExact driver point.concrete.dev now)
    (step : iface.egress.InterfaceOf.lower_step driver point.concrete.ifaceState.stack now
      point.concrete.dev = ok (answer, stack, dev)) :
    ∃ control joined output,
      let next : Point := ⟨{ point.concrete with
        ifaceState := { point.concrete.ifaceState with stack }, dev }, control, joined⟩
      LowerCall driver now Tcp udp.fictionet_layer_udpmemoryMemoryInst point answer output next ∧
      RelatedByRows TcpRows next.concrete.ifaceState next.concrete.sockets next.control next.joined ∧
      ∃ history', ChainInv StackDriven.Prepare.linkTakes (StackDriven.Prepare.ipTakes R MB)
        (fun s h => ∃ log, Rel₁ s log h) (fun s h => ∃ log, Rel₂ s log h) next.joined.lower history' := by
  have ⟨h₁, h₂, ⟨g₁, linkLive⟩, ⟨g₂, ipLive⟩, _⟩ := network
  obtain ⟨control, joined, output, call, kept⟩ :=
    lower_step_replay_of_network_live (bundle := bundle) ⟨g₁, h₁, linkLive⟩ ⟨g₂, h₂, ipLive⟩
      related ready sizeBound deviceExact step
  have networkLaws := chain_lawful bundle.joini.toHeldLessons bundle.insideRetry bundle.resi
    bundle.m₁.lawful bundle.m₁.answers bundle.m₂.lawful bundle.p₂.ofRel
    (Nat.le_trans (Nat.le_add_right _ _) bundle.hb) bundle.hand₁
  exact ⟨control, joined, output, call, kept, call.keeps_network_history networkLaws network⟩

/-- Replay a native lower step using the Link and IP histories of the joined state. -/
theorem lower_step_replay_of_layerStatesLive
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {point : Point} {answer : iface.Went} {stack : Stack R MB} {dev : D}
    (live : LayerStatesLive bundle point.joined)
    (related : RelatedByRows TcpRows point.concrete.ifaceState point.concrete.sockets
      point.control point.joined)
    (own : StackDriven.Own
      (⟨point.concrete.ifaceState.stack, ⟨point.concrete.sockets.tcp.host, point.concrete.sockets.udp.udp⟩⟩ :
        StackDriven.State R MB TM B G C O UM U P Rows Addr))
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (deviceExact : DeviceTransmitExact driver point.concrete.dev now)
    (step : iface.egress.InterfaceOf.lower_step driver point.concrete.ifaceState.stack now
      point.concrete.dev = ok (answer, stack, dev)) :
    ∃ control joined output,
      let next : Point := ⟨{ point.concrete with
        ifaceState := { point.concrete.ifaceState with stack }, dev }, control, joined⟩
      LowerCall driver now Tcp udp.fictionet_layer_udpmemoryMemoryInst point answer output next ∧
      RelatedByRows TcpRows next.concrete.ifaceState next.concrete.sockets next.control next.joined := by
  obtain ⟨g₁, h₁, g₂, h₂, _, _, _, _, _, linkLive, ipLive, _, _, _, _⟩ := live.unpacked
  exact lower_step_replay_of_network_live (bundle := bundle) ⟨g₁, h₁, linkLive⟩ ⟨g₂, h₂, ipLive⟩
    related ⟨own.link_due, own.link_clock.trans (Nat.min_le_left _ _), own.ip_clock⟩
    sizeBound deviceExact step

/-- A lower call from a settled point preserves the layer histories. An idle
prepare stays pending in the egress cursor, while an attempted send commits
the corresponding joined reach. -/
theorem lower_step_replay_of_reached
    {Q A : Type} {api : Api Layers Q A}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {point : Point} {answer : iface.Went} {stack : Stack R MB} {dev : D}
    (extract : ∀ {s}, PollReach tcp udp api initial s → LayerStatesLive bundle s)
    (reach : PollReach tcp udp api initial point.joined)
    (related : RelatedByRows TcpRows point.concrete.ifaceState point.concrete.sockets
      point.control point.joined)
    (ready : LowerStackReady point.concrete.ifaceState.stack)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (deviceExact : DeviceTransmitExact driver point.concrete.dev now)
    (step : iface.egress.InterfaceOf.lower_step driver point.concrete.ifaceState.stack now
      point.concrete.dev = ok (answer, stack, dev)) :
    ∃ control joined output,
      let next : Point := ⟨{ point.concrete with
        ifaceState := { point.concrete.ifaceState with stack }, dev }, control, joined⟩
      LowerCall driver now Tcp udp.fictionet_layer_udpmemoryMemoryInst point answer output next ∧
      RelatedByRows TcpRows next.concrete.ifaceState next.concrete.sockets next.control next.joined ∧
      LayerStatesLive bundle next.joined ∧
      (answer ≠ .Nothing → PollReach tcp udp api initial next.joined) := by
  obtain ⟨g₁, h₁, g₂, h₂, _, _, _, _, _, linkLive, ipLive, _, _, _, _⟩ :=
    (extract reach).unpacked
  obtain ⟨control, joined, output, call, kept⟩ :=
    lower_step_replay_of_network_live (bundle := bundle) ⟨g₁, h₁, linkLive⟩ ⟨g₂, h₂, ipLive⟩
      related ready sizeBound deviceExact step
  have commit (attempted : answer ≠ .Nothing) := lower_transmit_reaches reach call attempted
  refine ⟨control, joined, output, call, kept, ?_, commit⟩
  by_cases idle : answer = .Nothing
  · subst answer
    cases call with
    | idle ran prepare upper pending devEq =>
      exact (layerStatesLive_of_lowerCall_idle_arbitrary_api extract reach
        (.idle ran prepare upper pending devEq)).2.2
  · exact extract (commit idle)

/-- Replay the actual lower continuation of a transport retry. The Link and IP
relations follow the observed network write, and reach advances through the same
prepare when the lower step returns. -/
theorem lower_step_replay_after_transport_retry
    {Q A : Type} {api : Api Layers Q A}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {ready preRetry mid : Point} {isIp : Bool} {answer : iface.Went} {stack : Stack R MB} {dev : D}
    (extract : ∀ {s}, PollReach tcp udp api initial s → LayerStatesLive bundle s)
    (live : LayerStatesLive bundle ready.joined)
    (related : RelatedByRows TcpRows ready.concrete.ifaceState ready.concrete.sockets
      ready.control ready.joined)
    (midRelated : RelatedByRows TcpRows mid.concrete.ifaceState mid.concrete.sockets
      mid.control mid.joined)
    (reach : PollReach tcp udp api initial preRetry.joined)
    (handoff : RetryHandoff driver now tcp udp api initial preRetry mid)
    (retry :
      iface.egress.InterfaceOf.tcp_step isIp driver tcp udp ready.concrete.ifaceState now
        ready.concrete.dev ready.concrete.sockets = ok (.Retry, mid.concrete.toTuple) ∨
      iface.egress.InterfaceOf.udp_step isIp driver tcp udp ready.concrete.ifaceState now
        ready.concrete.dev ready.concrete.sockets = ok (.Retry, mid.concrete.toTuple))
    (midReady : LowerStackReady mid.concrete.ifaceState.stack)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (deviceExact : DeviceTransmitExact driver mid.concrete.dev now)
    (lower : iface.egress.InterfaceOf.lower_step driver mid.concrete.ifaceState.stack now
      mid.concrete.dev = ok (answer, stack, dev)) :
    ∃ control joined output ops,
      let next : Point := ⟨{ mid.concrete with
        ifaceState := { mid.concrete.ifaceState with stack }, dev }, control, joined⟩
      LowerCall driver now Tcp udp.fictionet_layer_udpmemoryMemoryInst mid answer output next ∧
      RelatedByRows TcpRows next.concrete.ifaceState next.concrete.sockets next.control next.joined ∧
      PollReach tcp udp api initial next.joined ∧ LayerStatesLive bundle next.joined ∧
      TxDeviceTrace driver now mid.concrete.dev ops next.concrete.dev ∧ ops.map FrameOp.bytes = output.toList := by
  obtain ⟨_, _, _, ⟨_, network, _⟩, _, _⟩ := live.outerInv
  have readyLower : ready.joined.lower = ⟨ready.concrete.ifaceState.stack.link,
      ready.concrete.ifaceState.stack.ip, ready.control.networkPending⟩ :=
    congrArg (fun s : Layers => s.lower) related.2
  have midLower : mid.joined.lower = ⟨mid.concrete.ifaceState.stack.link,
      mid.concrete.ifaceState.stack.ip, mid.control.networkPending⟩ :=
    congrArg (fun s : Layers => s.lower) midRelated.2
  rw [readyLower] at network
  have write := retry.elim tcp_step_retry_network_write udp_step_retry_network_write
  have network := write.keeps_network_history (pendingAfter := mid.control.networkPending)
    bundle.m₁.lawful bundle.m₂.lawful network
  rw [← midLower] at network
  obtain ⟨control, joined, output, call, kept, _⟩ :=
    lower_step_replay_of_network_history (bundle := bundle) network
      midRelated midReady sizeBound deviceExact lower
  obtain ⟨ops, reached, trace, bytes⟩ := handoff reach call
  exact ⟨control, joined, output, ops, call, kept, reached, extract reached, trace, bytes⟩

/-- Replay the actual lower continuation of a UDP retry. The Link and IP
relations follow the observed UDP write, and reach advances through the same
prepare when the lower step returns. -/
theorem lower_step_replay_after_udp_retry
    {Q A : Type} {api : Api Layers Q A}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {ready preRetry mid : Point} {isIp : Bool} {answer : iface.Went} {stack : Stack R MB} {dev : D}
    (extract : ∀ {s}, PollReach tcp udp api initial s → LayerStatesLive bundle s)
    (live : LayerStatesLive bundle ready.joined)
    (related : RelatedByRows TcpRows ready.concrete.ifaceState ready.concrete.sockets
      ready.control ready.joined)
    (midRelated : RelatedByRows TcpRows mid.concrete.ifaceState mid.concrete.sockets
      mid.control mid.joined)
    (reach : PollReach tcp udp api initial preRetry.joined)
    (handoff : RetryHandoff driver now tcp udp api initial preRetry mid)
    (retry : iface.egress.InterfaceOf.udp_step isIp driver tcp udp ready.concrete.ifaceState now
      ready.concrete.dev ready.concrete.sockets = ok (.Retry, mid.concrete.toTuple))
    (midReady : LowerStackReady mid.concrete.ifaceState.stack)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (deviceExact : DeviceTransmitExact driver mid.concrete.dev now)
    (lower : iface.egress.InterfaceOf.lower_step driver mid.concrete.ifaceState.stack now
      mid.concrete.dev = ok (answer, stack, dev)) :
    ∃ control joined output ops,
      let next : Point := ⟨{ mid.concrete with
        ifaceState := { mid.concrete.ifaceState with stack }, dev }, control, joined⟩
      LowerCall driver now Tcp udp.fictionet_layer_udpmemoryMemoryInst mid answer output next ∧
      RelatedByRows TcpRows next.concrete.ifaceState next.concrete.sockets next.control next.joined ∧
      PollReach tcp udp api initial next.joined ∧ LayerStatesLive bundle next.joined ∧
      TxDeviceTrace driver now mid.concrete.dev ops next.concrete.dev ∧ ops.map FrameOp.bytes = output.toList :=
  lower_step_replay_after_transport_retry extract live related midRelated reach handoff
    (.inr retry) midReady sizeBound deviceExact lower

/-- The joined layer bundle supplies the ordinary active TCP dispatch laws. -/
theorem tcpStepSpecs_of_joined_bundle
    {isIp : Bool}
    (bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun rq n => n = rq.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial)
    (rows : RowsLawful TcpRows)
    (linkBound : fictionet_layer_link.HEADER.val ≤ b₁)
    (tcpMaxPayload : b₃ ≤ 65535)
    (ipHeaderBound : b₂ ≤ U32.max) :
    TcpStepSpecs tcp isIp a₃ r₃
      (tcpReading := rd₃) (tcpBound := b₃) (tcpBack := bk₂) (tcpBackUp := fun _ _ => True)
      (tcpRel := Rel₃) (tcpSized := fun _ _ => True)
      (tcpSizedDown := fun rq n => n = rq.payload.val) (tcpWait := al₃) (tcpArrival := ev₃)
      (StackIpLessons.ipApi (ipMem R MB)) r₂
      (ipReading := rd₂) (ipBound := b₂) (ipBack := bk₁) (ipBackUp := pairBack bk₂)
      (ipRel := Rel₂) (ipSizedDown := sz₁) (ipWait := al₂) (ipArrival := ev₂)
      StackHeadlineJoin.linkApi r₁
      (linkReading := rd₁) (linkBound := b₁) (linkBack := fun _ _ => True) (linkBackUp := bk₁)
      (linkRel := Rel₁) (linkSized := sz₁) (linkSizedDown := sz₁d) := by
  refine ⟨rows, bundle.m₃, bundle.m₂, bundle.m₁, bundle.insideRetry, ?_, tcpMaxPayload, ipHeaderBound⟩
  have bound := bundle.hb
  have tcpBound : b₃ ≤ max b₃ b₄ := Nat.le_max_left _ _
  cases isIp with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  | true =>
    simp only [↓reduceIte]
    constructor <;> omega

/-- Addressed prepares and selections preserve the live histories of the base API. -/
theorem layerStatesLive_of_reach_addressed_transport_of
    {Q A : Type} {base : Api Layers Q A}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {pre s : Joined R MB TM UM B G C O U P Rows Addr}
    (baseStep : ∀ {before after}, PollReach tcp udp base before after →
      OuterChainInv bundle before → OuterChainInv bundle after)
    (run : PollReach tcp udp (pollAddressedTransportApi tcp udp base) pre s)
    (seed : OuterChainInv bundle pre := by exact (layerStatesLive_start (bundle := bundle)).outerInv) :
    LayerStatesLive bundle s :=
  layerStatesLive_of_reach_transport_idle_of
    (fun ran outer => poll_transport_choice_invariant ran outer baseStep
      (fun _ turn live =>
        (layerStatesLive_choose_transport (layerStatesLive_of_outerChainInv live) turn).outerInv)) run seed

/-- Preserve acquisition and addressed transport operations in the joined component histories. -/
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
  layerStatesLive_of_reach_addressed_transport_of
    (fun ran outer => (layerStatesLive_of_acquire_from acquire
      (layerStatesLive_of_outerChainInv outer) ran).outerInv) run

/-- Transport configuration transitions preserve the outer history when their
member relations admit the concrete socket writes. -/
theorem outerChainInv_of_socket_sync_from
    {Q A : Type} {base : Api Layers Q A}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {pre s : Joined R MB TM UM B G C O U P Rows Addr}
    (baseStep : ∀ {before after}, PollReach tcp udp base before after →
      OuterChainInv bundle before → OuterChainInv bundle after)
    (tcpSync : TcpSyncStep tcp.fictionet_layer_tcpmemoryMemoryInst
      (fun state history => ∃ log, Rel₃ state log history))
    (udpSync : UdpSyncStep udp.fictionet_layer_udpmemoryMemoryInst
      (fun state history => ∃ log, Rel₄ state log history))
    (live : OuterChainInv bundle pre)
    (run : PollReach tcp udp (chainSocketSyncApi tcp udp base) pre s) :
    OuterChainInv bundle s := by
  obtain ⟨_, outer⟩ := live
  exact chain_socket_sync_reach_of (fun ran _ before => baseStep ran ⟨_, before⟩)
    tcpSync udpSync run.socketSync_to_pairSync outer

/-- Follow the sync history, using the TCP law only when TCP configuration
requests are admitted. -/
theorem outerChainInv_of_admitted_socket_sync_from
    {Q A : Type} {base : Api Layers Q A} {allowTcp : Bool}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {pre s : Layers}
    (baseStep : ∀ {before after}, PollReach tcp udp base before after →
      OuterChainInv bundle before → OuterChainInv bundle after)
    (tcpSync : allowTcp = true → TcpSyncStep tcp.fictionet_layer_tcpmemoryMemoryInst
      (fun state history => ∃ log, Rel₃ state log history))
    (udpSync : UdpSyncStep udp.fictionet_layer_udpmemoryMemoryInst
      (fun state history => ∃ log, Rel₄ state log history))
    (live : OuterChainInv bundle pre)
    (run : PollReach tcp udp (chainSocketSyncApi tcp udp base allowTcp) pre s) :
    OuterChainInv bundle s := by
  cases allowTcp
  · obtain ⟨_, outer⟩ := live
    exact chain_socket_sync_reach_of (fun reached _ inv => baseStep reached ⟨_, inv⟩)
      (fun inv returned => (Library.ok_inj returned) ▸ inv) udpSync
      (run.socketSyncWithoutTcp_to_pairSync (fun state (_ : Unit) => ok state)) outer
  · exact outerChainInv_of_socket_sync_from baseStep (tcpSync rfl) udpSync live run

/-- Native socket sync at a matching TCP MTU preserves the outer history
using ordinary poll steps and the UDP sync law. -/
theorem outerChainInv_of_native_socket_sync_same_mtu
    {Q A : Type} {base : Api Layers Q A} {deviceMtu : U32}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {s : iface.InterfaceOf R MB} {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {control : Control} {before : Layers}
    (rows : RowsLawful TcpRows)
    (embed : ∀ {pre post}, PollReach tcp udp (openPollApi tcp udp deviceMtu) pre post →
      PollReach tcp udp base pre post)
    (baseStep : ∀ {pre post}, PollReach tcp udp base pre post →
      OuterChainInv bundle pre → OuterChainInv bundle post)
    (udpSync : UdpSyncStep udp.fictionet_layer_udpmemoryMemoryInst
      (fun state history => ∃ log, Rel₄ state log history))
    (live : OuterChainInv bundle before)
    (related : RelatedByRows TcpRows s ss control before)
    (same : s.cx.device_ip_mtu = ss.tcp.host.device_mtu)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    ∃ after, RelatedByRows TcpRows s ss' control after ∧ OuterChainInv bundle after := by
  obtain ⟨after, replay, matched⟩ :=
    sync_sockets_slow_reaches_by_rows_of_lift (allowTcp := false) rows embed .start related run (.inr same)
  exact ⟨after, matched, outerChainInv_of_admitted_socket_sync_from baseStep
    (fun impossible => False.elim (Bool.false_ne_true impossible)) udpSync live replay⟩

/-- Direct route commands preserve the outer history when the component
relations admit their native state changes. -/
theorem outerChainInv_of_routes_from
    {Q A : Type} {base : Api Layers Q A}
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {pre s : Layers} {callOf : IpRoutesCall → Option RfcFormIpReading.IpCall}
    (baseStep : ∀ {before after}, PollReach tcp udp base before after →
      OuterChainInv bundle before → OuterChainInv bundle after)
    (linkStep : LinkRoutesStep applyLinkRoutesCall Rel₁)
    (ipStep : IpRoutesStep applyIpRoutesCall callOf Rel₂)
    (internalCall : ∀ ic q, callOf ic = some q → ipLessonCall q = true)
    (live : OuterChainInv bundle pre)
    (run : PollReach tcp udp (chainRoutesApi base) pre s) :
    OuterChainInv bundle s := by
  obtain ⟨_, outer⟩ := live
  refine chain_routes_reach_of (fun ran _ before => baseStep ran ⟨_, before⟩)
    internalCall ?_ ?_ run outer
  · rintro link history call ⟨log, kept⟩
    obtain ⟨next, _, wrote, related⟩ := linkStep link log history call kept
    exact ⟨next, wrote, _, related⟩
  · rintro ip history call ⟨log, kept⟩
    obtain ⟨next, _, wrote, related⟩ := ipStep ip log history call kept
    exact ⟨next, wrote, _, related⟩

/-- Compose the acquisition, socket configuration, and addressed transport schedules. -/
theorem layerStatesLive_of_reach_addressed_transport_with_sync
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
    (tcpSync : TcpSyncStep tcp.fictionet_layer_tcpmemoryMemoryInst
      (fun state history => ∃ log, Rel₃ state log history))
    (udpSync : UdpSyncStep udp.fictionet_layer_udpmemoryMemoryInst
      (fun state history => ∃ log, Rel₄ state log history))
    (run : PollReach tcp udp
      (pollAddressedTransportApi tcp udp
        (chainSocketSyncApi tcp udp
          (chainAcquireApi (chainScheduleApi NetworkOps (TransportOps).LayerInst (chainApi (pairApi a₃ a₄))))))
      initial s) :
    LayerStatesLive bundle s :=
  layerStatesLive_of_reach_addressed_transport_of
    (fun ran outer => outerChainInv_of_socket_sync_from
      (fun baseRan baseOuter => (layerStatesLive_of_acquire_from acquire
        (layerStatesLive_of_outerChainInv baseOuter) baseRan).outerInv)
      tcpSync udpSync outer ran) run

/-- Follow the four layer histories across configuration and addressed transport steps. -/
theorem layerStatesLive_of_reach_configured_transport_with_sync_admission
    {bundle : ParametricJoinedBundle R MB tcp udp a₃ a₄
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ initial}
    {pre s : Joined R MB TM UM B G C O U P Rows Addr}
    {event : Bool → E₂} {allowTcp : Bool}
    (acquire : IpAcquireStep
      (fun (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB) (active : Bool) =>
        fictionet_layer_ip.Ip.set_acquiring4 (ipMem R MB) ip (acquiringEnabled link.medium active))
      (fun (link : StackDriven.LinkState) (active : Bool) => acquiringEnabled link.medium active)
      event RfcFormIpReading.IpCall.acquiring Rel₂)
    (tcpSync : allowTcp = true → TcpSyncStep tcp.fictionet_layer_tcpmemoryMemoryInst
      (fun state history => ∃ log, Rel₃ state log history))
    (udpSync : UdpSyncStep udp.fictionet_layer_udpmemoryMemoryInst
      (fun state history => ∃ log, Rel₄ state log history))
    {callOf : IpRoutesCall → Option RfcFormIpReading.IpCall}
    (linkStep : LinkRoutesStep applyLinkRoutesCall Rel₁)
    (ipStep : IpRoutesStep applyIpRoutesCall callOf Rel₂)
    (internalCall : ∀ ic q, callOf ic = some q → ipLessonCall q = true)
    (run : PollReach tcp udp
      (pollAddressedTransportApi tcp udp
        (chainRoutesApi (chainSocketSyncApi tcp udp
          (chainAcquireApi (chainScheduleApi NetworkOps (TransportOps).LayerInst (chainApi (pairApi a₃ a₄)))) allowTcp)))
      pre s)
    (seed : OuterChainInv bundle pre := by exact (layerStatesLive_start (bundle := bundle)).outerInv) :
    LayerStatesLive bundle s :=
  layerStatesLive_of_reach_addressed_transport_of
    (fun ran outer => outerChainInv_of_routes_from
      (fun syncRun beforeSync => outerChainInv_of_admitted_socket_sync_from
        (fun acquireRun beforeAcquire => (layerStatesLive_of_acquire_from acquire
          (layerStatesLive_of_outerChainInv beforeAcquire) acquireRun).outerInv)
        tcpSync udpSync beforeSync syncRun)
      linkStep ipStep internalCall outer ran) run seed

/-- Follow the four layer histories across configuration and addressed transport steps. -/
theorem layerStatesLive_of_reach_configured_transport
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
    (tcpSync : TcpSyncStep tcp.fictionet_layer_tcpmemoryMemoryInst
      (fun state history => ∃ log, Rel₃ state log history))
    (udpSync : UdpSyncStep udp.fictionet_layer_udpmemoryMemoryInst
      (fun state history => ∃ log, Rel₄ state log history))
    {callOf : IpRoutesCall → Option RfcFormIpReading.IpCall}
    (linkStep : LinkRoutesStep applyLinkRoutesCall Rel₁)
    (ipStep : IpRoutesStep applyIpRoutesCall callOf Rel₂)
    (internalCall : ∀ ic q, callOf ic = some q → ipLessonCall q = true)
    (run : PollReach tcp udp
      (pollAddressedTransportApi tcp udp
        (chainRoutesApi (chainSocketSyncApi tcp udp
          (chainAcquireApi (chainScheduleApi NetworkOps (TransportOps).LayerInst (chainApi (pairApi a₃ a₄)))))))
      initial s) :
    LayerStatesLive bundle s :=
  layerStatesLive_of_reach_configured_transport_with_sync_admission
    acquire (fun _ => tcpSync) udpSync linkStep ipStep internalCall run

end LiveHistory

#print axioms with_addressed_transport_api
#print axioms choose_tcp_reaches_of_addressed_transport_api
#print axioms terminal_tcp_idle_of_addressed_transport_api
#print axioms tcp_turn_of_addressed_transports
#print axioms udp_step_of_addressed_transports
#print axioms udp_fallback_after_addressed_tcp
#print axioms egress_turn_of_addressed_transports
#print axioms UdpStepReplay.with_socket_live
#print axioms lower_step_replay_of_network_live
#print axioms bare_udp_sent_replay_of_layerStatesLive
#print axioms ethernet_udp_sent_replay_of_layerStatesLive
#print axioms bare_tcp_sent_replay_of_layerStatesLive
#print axioms ethernet_tcp_sent_replay_of_layerStatesLive
#print axioms udp_sent_replay_by_rows
#print axioms lower_step_replay_of_network_history
#print axioms lower_step_replay_of_layerStatesLive
#print axioms lower_step_replay_of_reached
#print axioms lower_step_replay_after_transport_retry
#print axioms lower_step_replay_after_udp_retry
#print axioms tcpStepSpecs_of_joined_bundle
#print axioms layerStatesLive_of_reach_addressed_transport_of
#print axioms layerStatesLive_of_reach_addressed_transport
#print axioms outerChainInv_of_socket_sync_from
#print axioms outerChainInv_of_routes_from
#print axioms layerStatesLive_of_reach_addressed_transport_with_sync
#print axioms layerStatesLive_of_reach_configured_transport

#print axioms layerStatesLive_of_reach_configured_transport_with_sync_admission
#print axioms outerChainInv_of_native_socket_sync_same_mtu

end StackGlue.Poll
