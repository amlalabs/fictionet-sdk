import StackProofs.Top.Glue.TcpUnitRequest
import StackProofs.Top.Glue.PollNativeTransportSentEmission
import StackProofs.Top.Glue.PollDeviceGrantEmit

/-! # A transport turn that sends, from the native state itself

As `PollNativeTransportSentEmission`, for a joined state that is the native one and not
only reads the same TCP rows. Then the joined state after it is the native one too. And
the octets that the joined layers wrote are all that the device was given. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines Machines.Calls Machines.Storage
open StackEffect.Tx (ipMem)
open StackGlue (tcpLayer)
open StackIpTold (ipLessonCall)
open fictionet_layer_link (HEADER MIN_FRAME)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : fictionet_core.Time}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState lm im D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint lm im D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined lm im TM UM B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "TcpRows" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "NetworkOps" => StackDriven.Prepare.networkTakes lm im
local notation "TransportOps" => StackDriven.Prepare.transportsTakes
  tcp.fictionet_layer_tcpmemoryMemoryInst udp.fictionet_layer_udpmemoryMemoryInst

theorem bare_udp_sent_exact
    {point : Point} {after : State}
    (related : point.related)
    (second : point.control.turn = .Second) (picked : point.control.chosen = .Second)
    (medium : point.concrete.ifaceState.stack.link.medium = .Ip)
    (own : StackDriven.Own
      (⟨point.concrete.ifaceState.stack, ⟨point.concrete.sockets.tcp.host, point.concrete.sockets.udp.udp⟩⟩ :
        StackDriven.State lm im TM B G C O UM U P Rows Addr))
    (payloadFits : IpPayloadFitsMtu point.concrete.ifaceState.stack.ip)
    (deviceExact : DeviceTransmitExact driver point.concrete.dev now)
    (sent : iface.egress.InterfaceOf.udp_step true lm.mem im.mem driver tcp udp point.concrete.ifaceState now
      point.concrete.dev point.concrete.sockets = ok (.Sent, after.toTuple)) :
    StackEffect.Iface.UdpStayed tcp udp point.concrete.ifaceState point.concrete.sockets .Sent after.ifaceState
        after.sockets ∧ after.dev = point.concrete.dev ∨
    ∃ joined op frame,
      NativeTransportEmission (tcp := tcp) (udp := udp) point.joined joined
        point.concrete.ifaceState.stack.last_now frame ∧
      Related after.ifaceState after.sockets
        { point.control with turn := .First, transportPending := .Nothing } joined ∧
      TxDeviceTrace driver now point.concrete.dev [op] after.dev ∧ op.bytes = frame ∧ op.bytes.len = op.len := by
  let s := point.concrete.ifaceState.stack
  let u := udp.fictionet_layer_udpmemoryMemoryInst
  rcases udp_ip_step_sent_operations driver tcp udp sent with stays |
    ⟨unit, header, total, written, room, frame, _, ready_, fast, size, lent, ⟨_, emitted, left⟩, wire,
    stateWrite, socketsWrite⟩
  · exact .inl stays
  refine .inr ?_
  have totalLen : total.val = header.len.val + unit.len.val := by
    have added := UScalar.add_equiv header.len unit.len
    rw [size] at added
    exact added.2.1
  obtain ⟨carried, ipHeader⟩ := StackGlue.tx_ip_header_now_inv fast
  have least := (ip_ready_header_state ipHeader).2
  have enabled := ip_ready_next_hop_enabled carried ipHeader
  have fits := bare_ip_offer_fits_link_of_payload_bounds own medium payloadFits ipHeader
  let plan : tx.IpPlan := ⟨header.len, total, unit.requested⟩
  let stagedState : State := { point.concrete with
    sockets := { point.concrete.sockets with udp := { point.concrete.sockets.udp with udp := written } } }
  let control : Control := { point.control with transportPending := .Upper header.len unit.requested total }
  let staged : Point := ⟨stagedState, control, joinedView stagedState.ifaceState stagedState.sockets control⟩
  change DeviceTransmitExact driver staged.concrete.dev now at deviceExact
  have prepared : (TransportOps).LayerInst.prepare point.joined.upper s.last_now =
      ok (some unit, staged.joined.upper) := by
    rw [show point.joined = joinedView point.concrete.ifaceState point.concrete.sockets point.control from related]
    have selected := pair_prepare_udp_ready Tcp u point.concrete.sockets.tcp.host
      point.concrete.sockets.tcp.host point.concrete.sockets.udp.udp written .Second .Second point.control.holder
      s.last_now unit ready_ (by intro impossible; cases impossible)
    simp only [staged, stagedState, control, joinedView, second, picked]
    exact selected
  cases transmit_receipt_of_lent lent with
  | granted transmit enough =>
    have exactRoom := deviceExact transmit enough
    have whole : frame.len = plan.total := by
      obtain ⟨_, length, _, wrote⟩ := emit_udp_ip_prefix_local (plan := plan) enough emitted
      rw [wrote, grantWriteback_eq_self (congrArg UScalar.val (length.trans exactRoom.symm))]
      exact length
    have head : plan.hdr_len ≤ plan.total := by change header.len.val ≤ total.val; omega
    obtain ⟨joined, wrote, kept⟩ := udp_bare_emit_to_joined (staged := staged) (plan := plan)
      (header := header) rfl rfl picked medium ipHeader enabled fits
      (fun _ wrapped => IpLayerTop.wrap_length wrapped) head exactRoom emitted
    have outRelated : Related after.ifaceState after.sockets
        { point.control with turn := .First, transportPending := .Nothing } joined := by
      change joined = _ at kept ⊢
      rw [stateWrite, left, socketsWrite]
      exact kept
    let outer : layer.Header fictionet_interface_frames.Device := ⟨header.len, (), header.least⟩
    have ready : (NetworkOps).LayerInst.header point.joined.lower unit.requested =
        ok (.Now outer, staged.joined.lower) := by
      rw [show point.joined = joinedView point.concrete.ifaceState point.concrete.sockets point.control from related]
      exact StackGlue.bare_network_header s point.control.networkPending unit.requested header
        medium ipHeader enabled fits
    have roomLength : room.length = max total.val outer.least.val := by
      change room.len.val = max total.val header.least.val
      rw [exactRoom, least]
      exact (max_eq_left (Nat.zero_le _)).symm
    have settled := congrArg (fun state : Layers => state.pending)
      (show joined = joinedView after.ifaceState after.sockets
        { point.control with turn := .First, transportPending := .Nothing } from outRelated)
    change joined.pending = .Nothing at settled
    exact ⟨joined, _, frame, ⟨_, _, unit, outer, total, room, prepared, ready,
      totalLen, roomLength, wrote, settled⟩, outRelated, .sent transmit exactRoom wire (.nil _), rfl, whole⟩

theorem ethernet_udp_sent_exact
    {point : Point} {after : State}
    (related : point.related)
    (second : point.control.turn = .Second) (picked : point.control.chosen = .Second)
    (medium : point.concrete.ifaceState.stack.link.medium = .Ethernet)
    (coherent : LinkLayerArp.LinkCoherent point.concrete.ifaceState.stack.link)
    (deviceExact : DeviceTransmitExact driver point.concrete.dev now)
    (sent : iface.egress.InterfaceOf.udp_step false lm.mem im.mem driver tcp udp point.concrete.ifaceState now
      point.concrete.dev point.concrete.sockets = ok (.Sent, after.toTuple)) :
    StackEffect.Iface.UdpStayed tcp udp point.concrete.ifaceState point.concrete.sockets .Sent after.ifaceState
        after.sockets ∧ after.dev = point.concrete.dev ∨
    ∃ joined op frame,
      NativeTransportEmission (tcp := tcp) (udp := udp) point.joined joined
        point.concrete.ifaceState.stack.last_now frame ∧
      Related after.ifaceState after.sockets
        { point.control with turn := .First, transportPending := .Nothing } joined ∧
      TxDeviceTrace driver now point.concrete.dev [op] after.dev ∧ op.bytes = frame ∧ op.bytes.len = op.len := by
  let s := point.concrete.ifaceState.stack
  let u := udp.fictionet_layer_udpmemoryMemoryInst
  rcases udp_eth_step_sent_operations driver tcp udp sent with stays |
    ⟨unit, header, link, mac, offset, total, written, room, frame, _, ready_, ipHeader, sentTo,
    headerSize, packetSize, lent, ⟨_, emitted, left⟩, wire, stateWrite, socketsWrite⟩
  · exact .inl stays
  refine .inr ?_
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
  have firstHeader := (LinkEffect.send_to_header_now lm.mem s.link link header.requested
    HEADER MIN_FRAME mac linkReady).2
  obtain ⟨linkHeader, chosen, stagedMedium⟩ := LinkLayerArp.ethernet_header_destination coherent medium linkReady
  let frameLen := if total < MIN_FRAME then MIN_FRAME else total
  let plan : tx.EthPlan := ⟨offset, total, frameLen, mac, unit.requested, header.requested⟩
  let stagedState : State := { point.concrete with
    ifaceState := { point.concrete.ifaceState with stack := { s with link } }
    sockets := { point.concrete.sockets with udp := { point.concrete.sockets.udp with udp := written } } }
  let control : Control := { point.control with transportPending := .Upper offset unit.requested total }
  let staged : Point := ⟨stagedState, control, joinedView stagedState.ifaceState stagedState.sockets control⟩
  have prepared : (TransportOps).LayerInst.prepare point.joined.upper s.last_now =
      ok (some unit, staged.joined.upper) := by
    rw [show point.joined = joinedView point.concrete.ifaceState point.concrete.sockets point.control from related]
    have selected := pair_prepare_udp_ready Tcp u point.concrete.sockets.tcp.host
      point.concrete.sockets.tcp.host point.concrete.sockets.udp.udp written .Second .Second point.control.holder
      s.last_now unit ready_ (by intro impossible; cases impossible)
    simp only [staged, stagedState, control, joinedView, second, picked]
    exact selected
  cases transmit_receipt_of_lent lent with
  | granted transmit enough =>
    have exactRoom := deviceExact transmit enough
    have whole : frame.len = plan.frame_len := by
      obtain ⟨_, length, _, wrote⟩ := emit_udp_eth_prefix_local (plan := plan) enough emitted
      rw [wrote, grantWriteback_eq_self (congrArg UScalar.val (length.trans exactRoom.symm))]
      exact length
    have roomLink : HEADER ≤ plan.hdr_len := by change HEADER.val ≤ offset.val; omega
    have roomIp : plan.hdr_len ≤ plan.total := by change offset.val ≤ total.val; omega
    have frameFits : plan.total ≤ plan.frame_len := by
      change total ≤ frameLen
      unfold frameLen
      split
      · exact le_of_lt (by assumption)
      · exact le_rfl
    obtain ⟨joined, wrote, kept⟩ := udp_ethernet_emit_to_joined (staged := staged) (plan := plan)
      rfl rfl picked stagedMedium ipHeader linkHeader chosen (fun _ wrapped => IpLayerTop.wrap_length wrapped) roomLink roomIp frameFits exactRoom emitted
    have outRelated : Related after.ifaceState after.sockets
        { point.control with turn := .First, transportPending := .Nothing } joined := by
      change joined = _ at kept ⊢
      rw [stateWrite, left, socketsWrite]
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
    have roomLength : room.length = max total.val outer.least.val := by
      change room.len.val = max total.val MIN_FRAME.val
      rw [exactRoom]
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
        { point.control with turn := .First, transportPending := .Nothing } from outRelated)
    exact ⟨joined, _, frame, ⟨_, _, unit, outer, total, room, prepared, ready,
      totalLen, roomLength, wrote, settled⟩, outRelated, .sent transmit exactRoom wire (.nil _), rfl, whole⟩

theorem bare_tcp_sent_exact
    {point : Point} {after : State}
    (related : point.related)
    (first : point.control.turn = .First) (picked : point.control.chosen = .First)
    (medium : point.concrete.ifaceState.stack.link.medium = .Ip)
    (own : StackDriven.Own
      (⟨point.concrete.ifaceState.stack, ⟨point.concrete.sockets.tcp.host, point.concrete.sockets.udp.udp⟩⟩ :
        StackDriven.State lm im TM B G C O UM U P Rows Addr))
    (payloadFits : IpPayloadFitsMtu point.concrete.ifaceState.stack.ip)
    (deviceExact : DeviceTransmitExact driver point.concrete.dev now)
    (sent : iface.egress.InterfaceOf.tcp_step true lm.mem im.mem driver tcp udp point.concrete.ifaceState now
      point.concrete.dev point.concrete.sockets = ok (.Sent, after.toTuple)) :
    StackEffect.Iface.TcpStayed tcp udp point.concrete.ifaceState point.concrete.sockets .Sent after.ifaceState
        after.sockets ∧ after.dev = point.concrete.dev ∨
    ∃ joined op frame,
      NativeTransportEmission (tcp := tcp) (udp := udp) point.joined joined
        point.concrete.ifaceState.stack.last_now frame ∧
      Related after.ifaceState after.sockets
        { point.control with turn := .Second, transportPending := .Nothing } joined ∧
      TxDeviceTrace driver now point.concrete.dev [op] after.dev ∧ op.bytes = frame ∧ op.bytes.len = op.len := by
  let s := point.concrete.ifaceState.stack
  let u := udp.fictionet_layer_udpmemoryMemoryInst
  rcases tcp_ip_step_sent_operations driver tcp udp sent with stays |
    ⟨unit, header, total, written, room, frame, _, ready_, fast, size, lent, ⟨_, emitted, left⟩, wire,
    stateWrite, socketsWrite⟩
  · exact .inl stays
  refine .inr ?_
  have totalLen : total.val = header.len.val + unit.len.val := by
    have added := UScalar.add_equiv header.len unit.len
    rw [size] at added
    exact added.2.1
  obtain ⟨carried, ipHeader⟩ := StackGlue.tx_ip_header_now_inv fast
  have least := (ip_ready_header_state ipHeader).2
  have enabled := ip_ready_next_hop_enabled carried ipHeader
  have fits := bare_ip_offer_fits_link_of_payload_bounds own medium payloadFits ipHeader
  let plan : tx.IpPlan := ⟨header.len, total, unit.requested⟩
  let stagedState : State := { point.concrete with
    sockets := { point.concrete.sockets with tcp := { point.concrete.sockets.tcp with host := written } } }
  let control : Control := { point.control with transportPending := .Upper header.len unit.requested total }
  let staged : Point := ⟨stagedState, control, joinedView stagedState.ifaceState stagedState.sockets control⟩
  let view := joinedView point.concrete.ifaceState point.concrete.sockets point.control
  have nativePrepared : (TransportOps).LayerInst.prepare view.upper s.last_now =
      ok (some unit, staged.joined.upper) := by
    have selected := pair_prepare_tcp_ready Tcp u point.concrete.sockets.tcp.host written
      point.concrete.sockets.udp.udp point.concrete.sockets.udp.udp .First .First point.control.holder
      s.last_now unit ready_ (by intro impossible; cases impossible)
    simp only [staged, stagedState, control, view, joinedView, first, picked]
    exact selected
  have prepared : (TransportOps).LayerInst.prepare point.joined.upper s.last_now =
      ok (some unit, staged.joined.upper) := by rw [show point.joined = view from related]; exact nativePrepared
  change DeviceTransmitExact driver staged.concrete.dev now at deviceExact
  cases transmit_receipt_of_lent lent with
  | granted transmit enough =>
    have exactRoom := deviceExact transmit enough
    have whole : frame.len = plan.total := by
      obtain ⟨_, length, _, wrote⟩ := emit_tcp_ip_prefix_local (plan := plan) enough emitted
      rw [wrote, grantWriteback_eq_self (congrArg UScalar.val (length.trans exactRoom.symm))]
      exact length
    have head : plan.hdr_len ≤ plan.total := by change header.len.val ≤ total.val; omega
    obtain ⟨joined, wrote, kept⟩ := tcp_bare_emit_to_joined (staged := staged) (plan := plan)
      (header := header) rfl (tcp_unit_request ready_).2.2 rfl picked medium ipHeader enabled fits
      (fun _ wrapped => IpLayerTop.wrap_length wrapped) head exactRoom emitted
    have outRelated : Related after.ifaceState after.sockets
        { point.control with turn := .Second, transportPending := .Nothing } joined := by
      change joined = _ at kept ⊢
      rw [stateWrite, left, socketsWrite]
      exact kept
    let outer : layer.Header fictionet_interface_frames.Device := ⟨header.len, (), header.least⟩
    have ready : (NetworkOps).LayerInst.header point.joined.lower unit.requested =
        ok (.Now outer, staged.joined.lower) := by
      rw [show point.joined = view from related]
      exact StackGlue.bare_network_header s point.control.networkPending unit.requested header
        medium ipHeader enabled fits
    have roomLength : room.length = max total.val outer.least.val := by
      change room.len.val = max total.val header.least.val
      rw [exactRoom, least]
      exact (max_eq_left (Nat.zero_le _)).symm
    have settled := congrArg (fun state : Layers => state.pending)
      (show joined = joinedView after.ifaceState after.sockets
        { point.control with turn := .Second, transportPending := .Nothing } from outRelated)
    change joined.pending = .Nothing at settled
    exact ⟨joined, _, frame, ⟨_, _, unit, outer, total, room, prepared, ready,
      totalLen, roomLength, wrote, settled⟩, outRelated,
      .sent transmit exactRoom wire (.nil _), rfl, whole⟩

theorem ethernet_tcp_sent_exact
    {point : Point} {after : State}
    (related : point.related)
    (first : point.control.turn = .First) (picked : point.control.chosen = .First)
    (medium : point.concrete.ifaceState.stack.link.medium = .Ethernet)
    (coherent : LinkLayerArp.LinkCoherent point.concrete.ifaceState.stack.link)
    (deviceExact : DeviceTransmitExact driver point.concrete.dev now)
    (sent : iface.egress.InterfaceOf.tcp_step false lm.mem im.mem driver tcp udp point.concrete.ifaceState now
      point.concrete.dev point.concrete.sockets = ok (.Sent, after.toTuple)) :
    StackEffect.Iface.TcpStayed tcp udp point.concrete.ifaceState point.concrete.sockets .Sent after.ifaceState
        after.sockets ∧ after.dev = point.concrete.dev ∨
    ∃ joined op frame,
      NativeTransportEmission (tcp := tcp) (udp := udp) point.joined joined
        point.concrete.ifaceState.stack.last_now frame ∧
      Related after.ifaceState after.sockets
        { point.control with turn := .Second, transportPending := .Nothing } joined ∧
      TxDeviceTrace driver now point.concrete.dev [op] after.dev ∧ op.bytes = frame ∧ op.bytes.len = op.len := by
  let s := point.concrete.ifaceState.stack
  let u := udp.fictionet_layer_udpmemoryMemoryInst
  rcases tcp_eth_step_sent_operations driver tcp udp sent with stays |
    ⟨unit, header, link, mac, offset, total, written, room, frame, _, ready_, fastHeader, sentTo,
    headerSize, packetSize, lent, ⟨_, emitted, left⟩, wire, stateWrite, socketsWrite⟩
  · exact .inl stays
  refine .inr ?_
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
  have firstHeader := (LinkEffect.send_to_header_now lm.mem s.link link header.requested
    HEADER MIN_FRAME mac linkReady).2
  obtain ⟨linkHeader, chosen, stagedMedium⟩ := LinkLayerArp.ethernet_header_destination coherent medium linkReady
  let frameLen := if total < MIN_FRAME then MIN_FRAME else total
  let plan : tx.EthPlan := ⟨offset, total, frameLen, mac, unit.requested, header.requested⟩
  let stagedState : State := { point.concrete with
    ifaceState := { point.concrete.ifaceState with stack := { s with link } }
    sockets := { point.concrete.sockets with tcp := { point.concrete.sockets.tcp with host := written } } }
  let control : Control := { point.control with transportPending := .Upper offset unit.requested total }
  let staged : Point := ⟨stagedState, control, joinedView stagedState.ifaceState stagedState.sockets control⟩
  let view := joinedView point.concrete.ifaceState point.concrete.sockets point.control
  have nativePrepared : (TransportOps).LayerInst.prepare view.upper s.last_now =
      ok (some unit, staged.joined.upper) := by
    have selected := pair_prepare_tcp_ready Tcp u point.concrete.sockets.tcp.host written
      point.concrete.sockets.udp.udp point.concrete.sockets.udp.udp .First .First point.control.holder
      s.last_now unit ready_ (by intro impossible; cases impossible)
    simp only [staged, stagedState, control, view, joinedView, first, picked]
    exact selected
  have prepared : (TransportOps).LayerInst.prepare point.joined.upper s.last_now =
      ok (some unit, staged.joined.upper) := by rw [show point.joined = view from related]; exact nativePrepared
  cases transmit_receipt_of_lent lent with
  | granted transmit enough =>
    have exactRoom := deviceExact transmit enough
    have whole : frame.len = plan.frame_len := by
      obtain ⟨_, length, _, wrote⟩ := emit_tcp_eth_prefix_local (plan := plan) enough emitted
      rw [wrote, grantWriteback_eq_self (congrArg UScalar.val (length.trans exactRoom.symm))]
      exact length
    have roomLink : HEADER ≤ plan.hdr_len := by change HEADER.val ≤ offset.val; omega
    have roomIp : plan.hdr_len ≤ plan.total := by change offset.val ≤ total.val; omega
    have frameFits : plan.total ≤ plan.frame_len := by
      change total ≤ frameLen
      unfold frameLen
      split
      · exact le_of_lt (by assumption)
      · exact le_rfl
    obtain ⟨joined, wrote, kept⟩ := tcp_ethernet_emit_to_joined (staged := staged) (plan := plan)
      rfl (tcp_unit_request ready_).2.2 rfl picked stagedMedium ipHeader linkHeader chosen (fun _ wrapped => IpLayerTop.wrap_length wrapped) roomLink roomIp frameFits exactRoom emitted
    have outRelated : Related after.ifaceState after.sockets
        { point.control with turn := .Second, transportPending := .Nothing } joined := by
      change joined = _ at kept ⊢
      rw [stateWrite, left, socketsWrite]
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
      rw [show point.joined = view from related]
      have minFits : ¬ MIN_FRAME < HEADER := by rw [MIN_FRAME, HEADER]; decide
      exact ethernet_network_header s point.control.networkPending unit.requested header link s.ip offset
        ipHeader firstHeader minFits ipLeast headerSize
    have roomLength : room.length = max total.val outer.least.val := by
      change room.len.val = max total.val MIN_FRAME.val
      rw [exactRoom]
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
        { point.control with turn := .Second, transportPending := .Nothing } from outRelated)
    exact ⟨joined, _, frame, ⟨_, _, unit, outer, total, room, prepared, ready,
      totalLen, roomLength, wrote, settled⟩, outRelated,
      .sent transmit exactRoom wire (.nil _), rfl, whole⟩

#print axioms bare_udp_sent_exact
#print axioms ethernet_udp_sent_exact
#print axioms bare_tcp_sent_exact
#print axioms ethernet_tcp_sent_exact

end StackGlue.Poll
