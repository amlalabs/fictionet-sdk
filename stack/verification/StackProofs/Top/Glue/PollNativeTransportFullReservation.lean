import StackProofs.Top.Glue.PollUdpFullOperations
import StackProofs.Top.Glue.PollTcpFullOperations
import StackProofs.Top.Glue.PollTransportRows
import StackProofs.Top.Glue.PollTcpTransportChoice
import StackProofs.Top.Glue.PollUdpTransportChoice

/-! Exact native transport reservation and denied-grant writeback. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend)
open fictionet_layer_link (MIN_FRAME)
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
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "rowOps" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- Recover the real reservation and denial trace for either native member
on Ethernet or bare IP, retaining the actual row and device writebacks. -/
theorem native_transport_full_reservation
    {isIp : Bool} {point : Point} {after : State} {turn : layer.Turn} {now : time.Instant}
    (tcpRows : RowsLawful rowOps)
    (related : RelatedByRows rowOps point.concrete.ifaceState point.concrete.sockets
      point.control point.joined)
    (medium : point.concrete.ifaceState.stack.link.medium = if isIp then .Ip else .Ethernet)
    (bareFits : isIp = true → ∀ {request} {header : layer.Header (fictionet_interface_packets.Frame U32)},
      (ipLayer R MB).header point.concrete.ifaceState.stack.ip request =
        ok (.Now header, point.concrete.ifaceState.stack.ip) →
      ¬ header.requested.bytes > LinkEffect.sendMtu point.concrete.ifaceState.stack.link
        header.requested.next_hop)
    (full : (match turn with
      | .First => iface.egress.InterfaceOf.tcp_step isIp driver tcp udp point.concrete.ifaceState now point.concrete.dev point.concrete.sockets
      | .Second => iface.egress.InterfaceOf.udp_step isIp driver tcp udp point.concrete.ifaceState now point.concrete.dev point.concrete.sockets) =
        ok (.Full, after.toTuple)) :
    ∃ offset request total joined grant,
      scheduledUpperReserve (networkTakes R MB).LayerInst (transportsTakes Tcp Udp).LayerInst
        (point.chooseTransport turn).joined point.concrete.ifaceState.stack.last_now =
        ok (some (joined, grant)) ∧
      RelatedByRows rowOps after.ifaceState after.sockets
        { (point.chooseTransport turn).control with transportPending := .Upper offset request total } joined ∧
      TxDeviceTrace driver now point.concrete.dev [] after.dev := by
  let selected := point.chooseTransport turn
  have selectedRelated := related.chooseTransport turn
  have hDenial : ∀ {offset total : Usize} {request : IpSend U32 Unit}
      {unit : layer.Header (IpSend U32 Unit)} {outerH : layer.Header fictionet_interface_frames.Device}
      {raw : Option (Slice U8)} {back : Option (Slice U8) → D},
      (transportsTakes Tcp Udp).LayerInst.prepare
        (joinedView selected.concrete.ifaceState selected.concrete.sockets selected.control).upper
        selected.concrete.ifaceState.stack.last_now =
        ok (some unit, (joinedView after.ifaceState after.sockets
          { selected.control with transportPending := .Upper outerH.len unit.requested total }).upper) →
      (networkTakes R MB).LayerInst.header
        (joinedView selected.concrete.ifaceState selected.concrete.sockets selected.control).lower unit.requested =
        ok (.Now outerH, (joinedView after.ifaceState after.sockets
          { selected.control with transportPending := .Upper outerH.len unit.requested total }).lower) →
      outerH.len + unit.len = ok total →
      driver.transmit selected.concrete.dev now (if total < outerH.least then outerH.least else total) =
        ok (raw, back) →
      (raw = none ∨ ∃ buf, raw = some buf ∧ buf.len < (if total < outerH.least then outerH.least else total)) →
      after.dev = back raw →
      offset = outerH.len → request = unit.requested →
      ∃ joined grant,
        scheduledUpperReserve (networkTakes R MB).LayerInst (transportsTakes Tcp Udp).LayerInst
        (point.chooseTransport turn).joined point.concrete.ifaceState.stack.last_now =
        ok (some (joined, grant)) ∧
      RelatedByRows rowOps after.ifaceState after.sockets
        { (point.chooseTransport turn).control with transportPending := .Upper offset request total } joined ∧
      TxDeviceTrace driver now point.concrete.dev [] after.dev := by
    intro offset total request unit outerH raw back prepared header added transmit denial writeback rfl rfl
    obtain ⟨_, reserved, agrees⟩ := scheduled_upper_reservation_by_rows tcpRows selectedRelated.1
      prepared header added rfl
    rw [← selectedRelated.2] at reserved
    refine ⟨_, _, reserved, Related.byRows rfl |>.writeTcpRows agrees, ?_⟩
    rw [writeback]
    exact .denied transmit denial (.nil _)
  cases turn with
  | First =>
    have offered : ∃ unit prepared, (StackGlue.tcpLayer Tcp).prepare point.concrete.sockets.tcp.host
        point.concrete.ifaceState.stack.last_now = ok (some unit, prepared) := by
      cases isIp with
      | true => obtain ⟨u, _, _, p, _, _, _, r, _⟩ := tcp_ip_step_full_operations driver tcp udp full; exact ⟨u, p, r⟩
      | false => obtain ⟨u, _, _, _, _, _, _, _, p, _, _, _, r, _⟩ := tcp_eth_step_full_operations driver tcp udp full; exact ⟨u, p, r⟩
    obtain ⟨_, _, offered⟩ := offered
    have denied := (tcp_step_with_preferred_turn (udp := udp) isIp driver point.concrete.ifaceState now
      point.concrete.dev point.concrete.sockets offered).trans full
    cases isIp with
    | true =>
      obtain ⟨unit, header, total, prepared, _, raw, back, offered', _, _, ipHeader, least, enabled,
        added, _, _, _, transmit, unavailable, _, written, _, _, state, socketsWrite⟩ :=
          tcp_ip_step_full_operations driver tcp udp denied
      let ctrl : Control := { selected.control with transportPending := .Upper header.len unit.requested total }
      have net := tcp_ip_step_full_network_header selected.control.networkPending medium ipHeader least enabled
        (bareFits rfl ipHeader)
      have headerRun : (networkTakes R MB).LayerInst.header (joinedView selected.concrete.ifaceState selected.concrete.sockets selected.control).lower unit.requested =
          ok (.Now ⟨header.len, (), 0#usize⟩, (joinedView after.ifaceState after.sockets ctrl).lower) := by
        simpa only [joinedView, selected, EgressPoint.chooseTransport, EgressState.chooseTransport, ctrl, state] using net
      have prepRun : (transportsTakes Tcp Udp).LayerInst.prepare
          (joinedView selected.concrete.ifaceState selected.concrete.sockets selected.control).upper
          selected.concrete.ifaceState.stack.last_now =
          ok (some unit, (joinedView after.ifaceState after.sockets ctrl).upper) := by
        have sel := pair_prepare_tcp_ready Tcp Udp selected.concrete.sockets.tcp.host prepared
          selected.concrete.sockets.udp.udp selected.concrete.sockets.udp.udp .First selected.control.holder
          selected.concrete.ifaceState.stack.last_now unit offered' (by intro imp; cases imp)
        simpa only [joinedView, selected, EgressPoint.chooseTransport, EgressState.chooseTransport,
          udp_after_preference, ctrl, state, socketsWrite] using sel
      have noPad : ¬ total < (0#usize : Usize) := Nat.not_lt_zero _
      obtain ⟨j, grant, reserve, kept, trace⟩ := hDenial prepRun headerRun added
        (by simpa only [noPad, ↓reduceIte, selected, EgressPoint.chooseTransport, EgressState.chooseTransport] using transmit)
        (by simpa only [noPad, ↓reduceIte] using unavailable) written rfl rfl
      exact ⟨header.len, unit.requested, total, j, grant, reserve, kept, trace⟩
    | false =>
      obtain ⟨unit, header, _, _, _, _, offset, total, prepared, _, raw, back, offered', _, _,
        ipHeader, least, _, _, linkHeader, _, _, _, offsetSize, added, _, _, _, transmit, unavailable, _,
        written, _, _, state, socketsWrite⟩ := tcp_eth_step_full_operations driver tcp udp denied
      let ctrl : Control := { selected.control with transportPending := .Upper offset unit.requested total }
      obtain ⟨_, _, net⟩ := tcp_eth_step_full_network_header selected.control.networkPending
        medium ipHeader least linkHeader offsetSize
      have headerRun : (networkTakes R MB).LayerInst.header (joinedView selected.concrete.ifaceState selected.concrete.sockets selected.control).lower unit.requested =
          ok (.Now ⟨offset, (), MIN_FRAME⟩, (joinedView after.ifaceState after.sockets ctrl).lower) := by
        simpa only [joinedView, selected, EgressPoint.chooseTransport, EgressState.chooseTransport, ctrl, state] using net
      have prepRun : (transportsTakes Tcp Udp).LayerInst.prepare
          (joinedView selected.concrete.ifaceState selected.concrete.sockets selected.control).upper
          selected.concrete.ifaceState.stack.last_now =
          ok (some unit, (joinedView after.ifaceState after.sockets ctrl).upper) := by
        have sel := pair_prepare_tcp_ready Tcp Udp selected.concrete.sockets.tcp.host prepared
          selected.concrete.sockets.udp.udp selected.concrete.sockets.udp.udp .First selected.control.holder
          selected.concrete.ifaceState.stack.last_now unit offered' (by intro imp; cases imp)
        simpa only [joinedView, selected, EgressPoint.chooseTransport, EgressState.chooseTransport,
          udp_after_preference, ctrl, state, socketsWrite] using sel
      obtain ⟨j, grant, reserve, kept, trace⟩ := hDenial prepRun headerRun added
        (by simpa only [selected, EgressPoint.chooseTransport, EgressState.chooseTransport] using transmit) unavailable written rfl rfl
      exact ⟨offset, unit.requested, total, j, grant, reserve, kept, trace⟩
  | Second =>
    have offered : ∃ unit prepared, (StackGlue.udpLayer Udp).prepare point.concrete.sockets.udp.udp
        point.concrete.ifaceState.stack.last_now = ok (some unit, prepared) := by
      cases isIp with
      | true => obtain ⟨u, _, _, p, _, _, _, r, _⟩ := udp_ip_step_full_operations driver tcp udp full; exact ⟨u, p, r⟩
      | false => obtain ⟨u, _, _, _, _, _, p, _, _, _, _, _, r, _⟩ := udp_eth_step_full_operations driver tcp udp full; exact ⟨u, p, r⟩
    obtain ⟨_, _, offered⟩ := offered
    have denied := (udp_step_with_preferred_turn (ready := point.concrete) isIp offered).trans full
    cases isIp with
    | true =>
      obtain ⟨unit, header, total, _, _, raw, back, offered', _, _, _, ipHeader, least, enabled,
        added, _, _, _, transmit, unavailable, _, written, _, _, state, socketsWrite⟩ :=
          udp_ip_step_full_operations driver tcp udp denied
      let ctrl : Control := { selected.control with transportPending := .Upper header.len unit.requested total }
      have net := udp_ip_step_full_network_header selected.control.networkPending medium ipHeader least enabled
        (bareFits rfl ipHeader)
      have headerRun : (networkTakes R MB).LayerInst.header (joinedView selected.concrete.ifaceState selected.concrete.sockets selected.control).lower unit.requested =
          ok (.Now ⟨header.len, (), 0#usize⟩, (joinedView after.ifaceState after.sockets ctrl).lower) := by
        simpa only [joinedView, selected, EgressPoint.chooseTransport, EgressState.chooseTransport, ctrl, state] using net
      have prepRun : (transportsTakes Tcp Udp).LayerInst.prepare
          (joinedView selected.concrete.ifaceState selected.concrete.sockets selected.control).upper
          selected.concrete.ifaceState.stack.last_now =
          ok (some unit, (joinedView after.ifaceState after.sockets ctrl).upper) := by
        have sel := pair_prepare_udp_ready Tcp Udp selected.concrete.sockets.tcp.host
          selected.concrete.sockets.tcp.host selected.concrete.sockets.udp.udp _ .Second
          selected.control.holder selected.concrete.ifaceState.stack.last_now unit offered' (by intro imp; cases imp)
        simpa only [joinedView, selected, EgressPoint.chooseTransport, EgressState.chooseTransport,
          tcp_after_preference, ctrl, state, socketsWrite] using sel
      have noPad : ¬ total < (0#usize : Usize) := Nat.not_lt_zero _
      obtain ⟨j, grant, reserve, kept, trace⟩ := hDenial prepRun headerRun added
        (by simpa only [noPad, ↓reduceIte, selected, EgressPoint.chooseTransport, EgressState.chooseTransport] using transmit)
        (by simpa only [noPad, ↓reduceIte] using unavailable) written rfl rfl
      exact ⟨header.len, unit.requested, total, j, grant, reserve, kept, trace⟩
    | false =>
      obtain ⟨unit, header, _, _, offset, total, _, _, raw, back, _, _, offered', _,
        ipHeader, least, _, linkHeader, _, _, offsetSize, added, _, _, _, transmit, unavailable, _,
        written, _, _, state, socketsWrite⟩ := udp_eth_step_full_operations driver tcp udp denied
      let ctrl : Control := { selected.control with transportPending := .Upper offset unit.requested total }
      obtain ⟨_, _, net⟩ := udp_eth_step_full_network_header selected.control.networkPending
        medium ipHeader least linkHeader offsetSize
      have headerRun : (networkTakes R MB).LayerInst.header (joinedView selected.concrete.ifaceState selected.concrete.sockets selected.control).lower unit.requested =
          ok (.Now ⟨offset, (), MIN_FRAME⟩, (joinedView after.ifaceState after.sockets ctrl).lower) := by
        simpa only [joinedView, selected, EgressPoint.chooseTransport, EgressState.chooseTransport, ctrl, state] using net
      have prepRun : (transportsTakes Tcp Udp).LayerInst.prepare
          (joinedView selected.concrete.ifaceState selected.concrete.sockets selected.control).upper
          selected.concrete.ifaceState.stack.last_now =
          ok (some unit, (joinedView after.ifaceState after.sockets ctrl).upper) := by
        have sel := pair_prepare_udp_ready Tcp Udp selected.concrete.sockets.tcp.host
          selected.concrete.sockets.tcp.host selected.concrete.sockets.udp.udp _ .Second
          selected.control.holder selected.concrete.ifaceState.stack.last_now unit offered' (by intro imp; cases imp)
        simpa only [joinedView, selected, EgressPoint.chooseTransport, EgressState.chooseTransport,
          tcp_after_preference, ctrl, state, socketsWrite] using sel
      obtain ⟨j, grant, reserve, kept, trace⟩ := hDenial prepRun headerRun added
        (by simpa only [selected, EgressPoint.chooseTransport, EgressState.chooseTransport] using transmit) unavailable written rfl rfl
      exact ⟨offset, unit.requested, total, j, grant, reserve, kept, trace⟩


#print axioms native_transport_full_reservation

end StackGlue.Poll
