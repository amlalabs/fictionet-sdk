import StackProofs.Top.Glue.PollTcpTransportChoice
import StackProofs.Top.Glue.PollTransportIdleReplay
import StackProofs.Top.Glue.PollEntrySocketSyncRows
import StackProofs.Top.Glue.PollEntryRoutesSpec
import StackProofs.Top.Glue.PollUdpTransportChoice
import StackProofs.Top.Glue.PollLowerStepReplay
import StackProofs.Top.Glue.PollEgressNetworkHistory
import StackProofs.Top.Glue.PollUdpSentOperationLeaves

/-! Exact transport emitters and device traces from a successful native member step. -/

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

/-- The actual native prepared transport, network header, and emit return
at the selected transport's poll tick. -/
abbrev NativeTransportEmission (before after : Layers) (tick : U64) (frame : Slice U8) : Prop :=
  ∃ (upper : TransportPair TM UM B G C O U P Rows Addr) (lower : Network R MB)
    (unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (outer : layer.Header fictionet_interface_frames.Device) (total : Usize) (input : Slice U8),
    (TransportOps).LayerInst.prepare before.upper tick =
      ok (some unit, upper) ∧
    (NetworkOps).LayerInst.header before.lower unit.requested = ok (.Now outer, lower) ∧
    total.val = outer.len.val + unit.len.val ∧
    input.length = max total.val outer.least.val ∧
    StackDriven.Prepare.ifaceEmit Tcp udp.fictionet_layer_udpmemoryMemoryInst R MB
        ⟨lower, upper, .Upper outer.len unit.requested total⟩ tick input = ok (after, frame) ∧
    after.pending = .Nothing

/-- A transport offer and the matching IP header suffice to prove that
the native IP wrap preserves the length of its actual input slice. -/
abbrev TransportIpWrapLength (point : Point) : Prop :=
  ∀ {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)} {upper}
    {header : layer.Header (fictionet_interface_packets.Frame U32)} {packet bytes : Slice U8} {ip},
    (TransportOps).LayerInst.prepare point.joined.upper point.concrete.ifaceState.stack.last_now =
      ok (some unit, upper) →
    (StackDriven.Prepare.ipLayer R MB).header point.concrete.ifaceState.stack.ip unit.requested =
      ok (.Now header, point.concrete.ifaceState.stack.ip) →
    header.len.val ≤ packet.length → packet.length - header.len.val = unit.len.val →
    (StackDriven.Prepare.ipLayer R MB).wrap point.concrete.ifaceState.stack.ip
      point.concrete.ifaceState.stack.last_now unit.requested packet = ok (ip, bytes) →
    bytes.length = packet.length


theorem bare_udp_sent_emission
    {point : Point} {after : State}
    (related : point.related)
    (second : point.concrete.ifaceState.stack.turn = .Second)
    (medium : point.concrete.ifaceState.stack.link.medium = .Ip)
    (own : StackDriven.Own
      (⟨point.concrete.ifaceState.stack, ⟨point.concrete.sockets.tcp.host, point.concrete.sockets.udp.udp⟩⟩ :
        StackDriven.State R MB TM B G C O UM U P Rows Addr))
    (payloadFits : IpPayloadFitsMtu point.concrete.ifaceState.stack.ip)
    (ipWrap : TransportIpWrapLength (tcp := tcp) (udp := udp) point)
    (deviceExact : DeviceTransmitExact driver point.concrete.dev now)
    (sent : iface.egress.InterfaceOf.udp_step true driver tcp udp point.concrete.ifaceState now
      point.concrete.dev point.concrete.sockets = ok (.Sent, after.toTuple)) :
    ∃ joined op frame,
      NativeTransportEmission (tcp := tcp) (udp := udp) point.joined joined
        point.concrete.ifaceState.stack.last_now frame ∧
      Related after.ifaceState after.sockets
        { point.control with transportPending := .Nothing } joined ∧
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
  let plan : tx.IpPlan := ⟨header.len, total, unit.requested⟩
  let stagedState : State := { point.concrete with
    ifaceState := { point.concrete.ifaceState with stack := { s with turn := .Second } }
    sockets := { point.concrete.sockets with udp := { point.concrete.sockets.udp with udp := written } } }
  let control : Control := { point.control with transportPending := .Upper header.len unit.requested total }
  let staged : Point := ⟨stagedState, control, joinedView stagedState.ifaceState stagedState.sockets control⟩
  change DeviceTransmitExact driver staged.concrete.dev now at deviceExact
  have prepared : (TransportOps).LayerInst.prepare point.joined.upper s.last_now =
      ok (some unit, staged.joined.upper) := by
    rw [show point.joined = joinedView point.concrete.ifaceState point.concrete.sockets point.control from related]
    have selected := pair_prepare_udp_ready Tcp u point.concrete.sockets.tcp.host
      point.concrete.sockets.tcp.host point.concrete.sockets.udp.udp written .Second point.control.holder
      s.last_now unit offered (by intro impossible; cases impossible)
    simp only [joinedView, second]
    exact selected
  cases transmit_receipt_of_lent lent with
  | granted transmit enough =>
    have exactGrant := deviceExact transmit enough
    have head : plan.hdr_len ≤ plan.total := by change header.len.val ≤ total.val; omega
    have wrapLength : ∀ {packet bytes : Slice U8} {ip}, packet.length = plan.total.val →
        (StackDriven.Prepare.ipLayer R MB).wrap s.ip s.last_now plan.request packet =
          ok (ip, bytes) → bytes.length = packet.length := by
      intro packet bytes ip packetLen wrapped
      change packet.length = total.val at packetLen
      exact ipWrap prepared ipHeader (by omega) (by omega) wrapped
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
    have grantLength : grant.length = max total.val outer.least.val := by
      change grant.len.val = max total.val header.least.val
      rw [exactGrant, least]
      exact (max_eq_left (Nat.zero_le _)).symm
    have settled := congrArg (fun state : Layers => state.pending)
      (show joined = joinedView after.ifaceState after.sockets
        { point.control with transportPending := .Nothing } from outRelated)
    change joined.pending = .Nothing at settled
    exact ⟨joined, _, frame, ⟨_, _, unit, outer, total, grant, prepared, ready,
      totalLen, grantLength, wrote, settled⟩, outRelated, .sent transmit exactGrant wire (.nil _)⟩

theorem ethernet_udp_sent_emission
    {point : Point} {after : State}

    (related : point.related)
    (second : point.concrete.ifaceState.stack.turn = .Second)
    (medium : point.concrete.ifaceState.stack.link.medium = .Ethernet)
    (coherent : LinkLayerArp.LinkCoherent point.concrete.ifaceState.stack.link)
    (ipWrap : TransportIpWrapLength (tcp := tcp) (udp := udp) point)
    (deviceExact : DeviceTransmitExact driver point.concrete.dev now)
    (sent : iface.egress.InterfaceOf.udp_step false driver tcp udp point.concrete.ifaceState now
      point.concrete.dev point.concrete.sockets = ok (.Sent, after.toTuple)) :
    ∃ joined op frame,
      NativeTransportEmission (tcp := tcp) (udp := udp) point.joined joined
        point.concrete.ifaceState.stack.last_now frame ∧
      Related after.ifaceState after.sockets
        { point.control with transportPending := .Nothing } joined ∧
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
  let frameLen := if total < MIN_FRAME then MIN_FRAME else total
  let plan : tx.EthPlan := ⟨offset, total, frameLen, mac, unit.requested, header.requested⟩
  let stagedState : State := { point.concrete with
    ifaceState := { point.concrete.ifaceState with stack := { s with turn := .Second, link } }
    sockets := { point.concrete.sockets with udp := { point.concrete.sockets.udp with udp := written } } }
  let control : Control := { point.control with transportPending := .Upper offset unit.requested total }
  let staged : Point := ⟨stagedState, control, joinedView stagedState.ifaceState stagedState.sockets control⟩
  have prepared : (TransportOps).LayerInst.prepare point.joined.upper s.last_now =
      ok (some unit, staged.joined.upper) := by
    rw [show point.joined = joinedView point.concrete.ifaceState point.concrete.sockets point.control from related]
    have selected := pair_prepare_udp_ready Tcp u point.concrete.sockets.tcp.host
      point.concrete.sockets.tcp.host point.concrete.sockets.udp.udp written .Second point.control.holder
      s.last_now unit offered (by intro impossible; cases impossible)
    simp only [joinedView, second]
    exact selected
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
      exact ipWrap prepared ipHeader (by omega) payloadLength wrapped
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
    exact ⟨joined, _, frame, ⟨_, _, unit, outer, total, grant, prepared, ready,
      totalLen, grantLength, wrote, settled⟩, outRelated, .sent transmit exactGrant wire (.nil _)⟩

theorem bare_tcp_sent_emission
    {point : Point} {after : State}
    (rows : RowsLawful TcpRows)
    (related : RelatedByRows TcpRows point.concrete.ifaceState point.concrete.sockets point.control point.joined)
    (first : point.concrete.ifaceState.stack.turn = .First)
    (medium : point.concrete.ifaceState.stack.link.medium = .Ip)
    (own : StackDriven.Own
      (⟨point.concrete.ifaceState.stack, ⟨point.concrete.sockets.tcp.host, point.concrete.sockets.udp.udp⟩⟩ :
        StackDriven.State R MB TM B G C O UM U P Rows Addr))
    (payloadFits : IpPayloadFitsMtu point.concrete.ifaceState.stack.ip)
    (ipWrap : TransportIpWrapLength (tcp := tcp) (udp := udp) point)
    (deviceExact : DeviceTransmitExact driver point.concrete.dev now)
    (sent : iface.egress.InterfaceOf.tcp_step true driver tcp udp point.concrete.ifaceState now
      point.concrete.dev point.concrete.sockets = ok (.Sent, after.toTuple)) :
    ∃ joined op frame,
      NativeTransportEmission (tcp := tcp) (udp := udp) point.joined joined
        point.concrete.ifaceState.stack.last_now frame ∧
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
      exact ipWrap prepared ipHeader (by omega) (by omega) wrapped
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
    exact ⟨withTcpRows joined writtenRows, _, frame, ⟨_, _, unit, outer, total, grant, prepared, ready,
      totalLen, grantLength, wroteRows, settled⟩, outRelated.byRows.writeTcpRows agreesWritten,
      .sent transmit exactGrant wire (.nil _)⟩

theorem ethernet_tcp_sent_emission
    {point : Point} {after : State}

    (rows : RowsLawful TcpRows)
    (related : RelatedByRows TcpRows point.concrete.ifaceState point.concrete.sockets point.control point.joined)
    (first : point.concrete.ifaceState.stack.turn = .First)
    (medium : point.concrete.ifaceState.stack.link.medium = .Ethernet)
    (coherent : LinkLayerArp.LinkCoherent point.concrete.ifaceState.stack.link)
    (ipWrap : TransportIpWrapLength (tcp := tcp) (udp := udp) point)
    (deviceExact : DeviceTransmitExact driver point.concrete.dev now)
    (sent : iface.egress.InterfaceOf.tcp_step false driver tcp udp point.concrete.ifaceState now
      point.concrete.dev point.concrete.sockets = ok (.Sent, after.toTuple)) :
    ∃ joined op frame,
      NativeTransportEmission (tcp := tcp) (udp := udp) point.joined joined
        point.concrete.ifaceState.stack.last_now frame ∧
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
      exact ipWrap prepared ipHeader (by omega) payloadLength wrapped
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
    exact ⟨withTcpRows joined writtenRows, _, frame, ⟨_, _, unit, outer, total, grant, prepared, ready,
      totalLen, grantLength, wroteRows, settled⟩, outRelated.byRows.writeTcpRows agreesWritten,
      .sent transmit exactGrant wire (.nil _)⟩

#print axioms bare_udp_sent_emission
#print axioms ethernet_udp_sent_emission
#print axioms bare_tcp_sent_emission
#print axioms ethernet_tcp_sent_emission

end StackGlue.Poll
