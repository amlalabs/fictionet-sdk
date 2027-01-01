import StackProofs.Top.Glue.PollUdpFullOperations
import StackProofs.Top.Glue.PollTcpFullOperations
import StackProofs.Top.Glue.PollTcpTransportChoice
import StackProofs.Top.Glue.PollUdpTransportChoice

/-! # A transport turn the device had no room for, from the native state itself -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams (IpSend)
open fictionet_layer_link (MIN_FRAME)
open StackDriven.Prepare (ipLayer networkTakes transportsTakes)
open Machines Machines.Calls Machines.Storage
open StackDriven.Prepare (chainPrepare ifaceEmit)
open StackIpTold (ipLessonCall ipLessonAnswer)
open StackHeadlineJoin (ipUpRouted)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "Point" => EgressPoint lm im D TM UM TE UE B G C O U P Rows Addr
local notation "State" => EgressState lm im D TM UM TE UE B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst

/-- What a Full step left: a unit for the host itself, which waits for the next poll, or the reservation it made and the
device call that gave no room, for both transports on both media. The joined state after it is the native one. -/
theorem native_transport_full_exact
    {isIp : Bool} {point : Point} {after : State} {turn : layer.Turn} {now : fictionet_core.Time}
    (related : Related point.concrete.ifaceState point.concrete.sockets point.control point.joined)
    (medium : point.concrete.ifaceState.stack.link.medium = if isIp then .Ip else .Ethernet)
    (bareFits : isIp = true → ∀ {request} {header : layer.Header (fictionet_interface_packets.Frame U32)},
      (ipLayer im).header point.concrete.ifaceState.stack.ip request =
        ok (.Now header, point.concrete.ifaceState.stack.ip) →
      ¬ header.requested.bytes > LinkEffect.sendMtu point.concrete.ifaceState.stack.link
        header.requested.next_hop)
    (full : (match turn with
      | .First => iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp point.concrete.ifaceState now point.concrete.dev point.concrete.sockets
      | .Second => iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp point.concrete.ifaceState now point.concrete.dev point.concrete.sockets) =
        ok (.Full, after.toTuple)) :
    (match turn with
      | .First => StackEffect.Iface.TcpStayed tcp udp point.concrete.ifaceState point.concrete.sockets .Full
          after.ifaceState after.sockets
      | .Second => StackEffect.Iface.UdpStayed tcp udp point.concrete.ifaceState point.concrete.sockets .Full
          after.ifaceState after.sockets) ∧ after.dev = point.concrete.dev ∨
    ∃ offset request total joined room,
      scheduledUpperReserve (networkTakes lm im).LayerInst (transportsTakes Tcp Udp).LayerInst
        (point.chooseTransport turn).joined point.concrete.ifaceState.stack.last_now =
        ok (some (joined, room)) ∧
      Related after.ifaceState after.sockets
        { (point.chooseTransport turn).control with transportPending := .Upper offset request total } joined ∧
      TxDeviceTrace driver now point.concrete.dev [] after.dev := by
  let selected := point.chooseTransport turn
  have selectedRelated : selected.joined =
      joinedView selected.concrete.ifaceState selected.concrete.sockets selected.control := by
    change { point.joined with upper := { point.joined.upper with turn } } = _
    rw [show point.joined = _ from related]
    rfl
  have hDenial : ∀ {offset total : Usize} {request : IpSend U32 fictionet_interface_datagrams.Leading}
      {unit : layer.Header (IpSend U32 fictionet_interface_datagrams.Leading)} {outerH : layer.Header fictionet_interface_frames.Device}
      {raw : Option (Slice U8)} {back : Option (Slice U8) → D},
      (transportsTakes Tcp Udp).LayerInst.prepare
        (joinedView selected.concrete.ifaceState selected.concrete.sockets selected.control).upper
        selected.concrete.ifaceState.stack.last_now =
        ok (some unit, (joinedView after.ifaceState after.sockets
          { selected.control with transportPending := .Upper outerH.len unit.requested total }).upper) →
      (networkTakes lm im).LayerInst.header
        (joinedView selected.concrete.ifaceState selected.concrete.sockets selected.control).lower unit.requested =
        ok (.Now outerH, (joinedView after.ifaceState after.sockets
          { selected.control with transportPending := .Upper outerH.len unit.requested total }).lower) →
      outerH.len + unit.len = ok total →
      driver.transmit selected.concrete.dev now (if total < outerH.least then outerH.least else total) =
        ok (raw, back) →
      (raw = none ∨ ∃ buf, raw = some buf ∧ buf.len < (if total < outerH.least then outerH.least else total)) →
      after.dev = back raw →
      offset = outerH.len → request = unit.requested →
      ∃ joined room,
        scheduledUpperReserve (networkTakes lm im).LayerInst (transportsTakes Tcp Udp).LayerInst
        (point.chooseTransport turn).joined point.concrete.ifaceState.stack.last_now =
        ok (some (joined, room)) ∧
      Related after.ifaceState after.sockets
        { (point.chooseTransport turn).control with transportPending := .Upper offset request total } joined ∧
      TxDeviceTrace driver now point.concrete.dev [] after.dev := by
    intro offset total request unit outerH raw back prepared header added transmit denial writeback rfl rfl
    have reserved := scheduledUpperReserve.of_parts prepared header added
    rw [← selectedRelated] at reserved
    refine ⟨_, _, reserved, rfl, ?_⟩
    rw [writeback]
    exact .denied transmit denial (.nil _)
  cases turn with
  | First =>
    obtain ⟨_, _, ready_⟩ : ∃ unit prepared, (StackGlue.tcpLayer Tcp).prepare point.concrete.sockets.tcp.host
        point.concrete.ifaceState.stack.last_now = ok (some unit, prepared) := by
      cases tcp_step_full_operations isIp driver tcp udp full with
      | inside stays => cases stays with | mk offered => exact ⟨_, _, offered⟩
      | bareIp | ethernet => exact ⟨_, _, by assumption⟩
    have denied := (tcp_step_with_preferred_turn (udp := udp) isIp driver point.concrete.ifaceState now
      point.concrete.dev point.concrete.sockets ready_).trans full
    cases isIp with
    | true =>
      obtain ⟨stays, same⟩ | ⟨unit, header, total, prepared, _, raw, back, ready_', _, _, ipHeader, least, enabled,
        added, _, _, _, transmit, unavailable, _, written, _, _, state, socketsWrite⟩ :=
          tcp_ip_step_full_operations driver tcp udp denied
      · exact .inl ⟨stays.turn, same⟩
      let ctrl : Control := { selected.control with transportPending := .Upper header.len unit.requested total }
      have net := tcp_ip_step_full_network_header selected.control.networkPending medium ipHeader least enabled
        (bareFits rfl ipHeader)
      have headerRun : (networkTakes lm im).LayerInst.header (joinedView selected.concrete.ifaceState selected.concrete.sockets selected.control).lower unit.requested =
          ok (.Now ⟨header.len, (), 0#usize⟩, (joinedView after.ifaceState after.sockets ctrl).lower) := by
        simpa only [joinedView, selected, EgressPoint.chooseTransport, EgressState.chooseTransport, ctrl, state] using net
      have prepRun : (transportsTakes Tcp Udp).LayerInst.prepare
          (joinedView selected.concrete.ifaceState selected.concrete.sockets selected.control).upper
          selected.concrete.ifaceState.stack.last_now =
          ok (some unit, (joinedView after.ifaceState after.sockets ctrl).upper) := by
        have sel := pair_prepare_tcp_ready Tcp Udp selected.concrete.sockets.tcp.host prepared
          selected.concrete.sockets.udp.udp selected.concrete.sockets.udp.udp .First selected.control.holder
          selected.concrete.ifaceState.stack.last_now unit ready_' (by intro imp; cases imp)
        simpa only [joinedView, selected, EgressPoint.chooseTransport, EgressState.chooseTransport,
          udp_after_preference, ctrl, state, socketsWrite] using sel
      have noPad : ¬ total < (0#usize : Usize) := Nat.not_lt_zero _
      obtain ⟨j, room, reserve, kept, trace⟩ := hDenial prepRun headerRun added
        (by simpa only [noPad, ↓reduceIte, selected, EgressPoint.chooseTransport, EgressState.chooseTransport] using transmit)
        (by simpa only [noPad, ↓reduceIte] using unavailable) written rfl rfl
      exact .inr ⟨header.len, unit.requested, total, j, room, reserve, kept, trace⟩
    | false =>
      obtain ⟨stays, same⟩ | ⟨unit, header, _, _, _, _, offset, total, prepared, _, raw, back, ready_', _, _,
        ipHeader, least, _, _, linkHeader, _, _, _, offsetSize, added, _, _, _, transmit, unavailable, _,
        written, _, _, state, socketsWrite⟩ := tcp_eth_step_full_operations driver tcp udp denied
      · exact .inl ⟨stays.turn, same⟩
      let ctrl : Control := { selected.control with transportPending := .Upper offset unit.requested total }
      obtain ⟨_, _, net⟩ := tcp_eth_step_full_network_header selected.control.networkPending
        medium ipHeader least linkHeader offsetSize
      have headerRun : (networkTakes lm im).LayerInst.header (joinedView selected.concrete.ifaceState selected.concrete.sockets selected.control).lower unit.requested =
          ok (.Now ⟨offset, (), MIN_FRAME⟩, (joinedView after.ifaceState after.sockets ctrl).lower) := by
        simpa only [joinedView, selected, EgressPoint.chooseTransport, EgressState.chooseTransport, ctrl, state] using net
      have prepRun : (transportsTakes Tcp Udp).LayerInst.prepare
          (joinedView selected.concrete.ifaceState selected.concrete.sockets selected.control).upper
          selected.concrete.ifaceState.stack.last_now =
          ok (some unit, (joinedView after.ifaceState after.sockets ctrl).upper) := by
        have sel := pair_prepare_tcp_ready Tcp Udp selected.concrete.sockets.tcp.host prepared
          selected.concrete.sockets.udp.udp selected.concrete.sockets.udp.udp .First selected.control.holder
          selected.concrete.ifaceState.stack.last_now unit ready_' (by intro imp; cases imp)
        simpa only [joinedView, selected, EgressPoint.chooseTransport, EgressState.chooseTransport,
          udp_after_preference, ctrl, state, socketsWrite] using sel
      obtain ⟨j, room, reserve, kept, trace⟩ := hDenial prepRun headerRun added
        (by simpa only [selected, EgressPoint.chooseTransport, EgressState.chooseTransport] using transmit) unavailable written rfl rfl
      exact .inr ⟨offset, unit.requested, total, j, room, reserve, kept, trace⟩
  | Second =>
    obtain ⟨_, _, ready_⟩ : ∃ unit prepared, (StackGlue.udpLayer Udp).prepare point.concrete.sockets.udp.udp
        point.concrete.ifaceState.stack.last_now = ok (some unit, prepared) := by
      cases udp_step_full_operations isIp driver tcp udp full with
      | inside stays => cases stays with | mk offered => exact ⟨_, _, offered⟩
      | bareIp | ethernet => exact ⟨_, _, by assumption⟩
    have denied := (udp_step_with_preferred_turn (ready := point.concrete) isIp ready_).trans full
    cases isIp with
    | true =>
      obtain ⟨stays, same⟩ | ⟨unit, header, total, _, _, raw, back, ready_', _, _, _, ipHeader, least, enabled,
        added, _, _, _, transmit, unavailable, _, written, _, _, state, socketsWrite⟩ :=
          udp_ip_step_full_operations driver tcp udp denied
      · exact .inl ⟨stays.turn, same⟩
      let ctrl : Control := { selected.control with transportPending := .Upper header.len unit.requested total }
      have net := udp_ip_step_full_network_header selected.control.networkPending medium ipHeader least enabled
        (bareFits rfl ipHeader)
      have headerRun : (networkTakes lm im).LayerInst.header (joinedView selected.concrete.ifaceState selected.concrete.sockets selected.control).lower unit.requested =
          ok (.Now ⟨header.len, (), 0#usize⟩, (joinedView after.ifaceState after.sockets ctrl).lower) := by
        simpa only [joinedView, selected, EgressPoint.chooseTransport, EgressState.chooseTransport, ctrl, state] using net
      have prepRun : (transportsTakes Tcp Udp).LayerInst.prepare
          (joinedView selected.concrete.ifaceState selected.concrete.sockets selected.control).upper
          selected.concrete.ifaceState.stack.last_now =
          ok (some unit, (joinedView after.ifaceState after.sockets ctrl).upper) := by
        have sel := pair_prepare_udp_ready Tcp Udp selected.concrete.sockets.tcp.host
          selected.concrete.sockets.tcp.host selected.concrete.sockets.udp.udp _ .Second
          selected.control.holder selected.concrete.ifaceState.stack.last_now unit ready_' (by intro imp; cases imp)
        simpa only [joinedView, selected, EgressPoint.chooseTransport, EgressState.chooseTransport,
          tcp_after_preference, ctrl, state, socketsWrite] using sel
      have noPad : ¬ total < (0#usize : Usize) := Nat.not_lt_zero _
      obtain ⟨j, room, reserve, kept, trace⟩ := hDenial prepRun headerRun added
        (by simpa only [noPad, ↓reduceIte, selected, EgressPoint.chooseTransport, EgressState.chooseTransport] using transmit)
        (by simpa only [noPad, ↓reduceIte] using unavailable) written rfl rfl
      exact .inr ⟨header.len, unit.requested, total, j, room, reserve, kept, trace⟩
    | false =>
      obtain ⟨stays, same⟩ | ⟨unit, header, _, _, offset, total, _, _, raw, back, _, _, ready_', _,
        ipHeader, least, _, linkHeader, _, _, offsetSize, added, _, _, _, transmit, unavailable, _,
        written, _, _, state, socketsWrite⟩ := udp_eth_step_full_operations driver tcp udp denied
      · exact .inl ⟨stays.turn, same⟩
      let ctrl : Control := { selected.control with transportPending := .Upper offset unit.requested total }
      obtain ⟨_, _, net⟩ := udp_eth_step_full_network_header selected.control.networkPending
        medium ipHeader least linkHeader offsetSize
      have headerRun : (networkTakes lm im).LayerInst.header (joinedView selected.concrete.ifaceState selected.concrete.sockets selected.control).lower unit.requested =
          ok (.Now ⟨offset, (), MIN_FRAME⟩, (joinedView after.ifaceState after.sockets ctrl).lower) := by
        simpa only [joinedView, selected, EgressPoint.chooseTransport, EgressState.chooseTransport, ctrl, state] using net
      have prepRun : (transportsTakes Tcp Udp).LayerInst.prepare
          (joinedView selected.concrete.ifaceState selected.concrete.sockets selected.control).upper
          selected.concrete.ifaceState.stack.last_now =
          ok (some unit, (joinedView after.ifaceState after.sockets ctrl).upper) := by
        have sel := pair_prepare_udp_ready Tcp Udp selected.concrete.sockets.tcp.host
          selected.concrete.sockets.tcp.host selected.concrete.sockets.udp.udp _ .Second
          selected.control.holder selected.concrete.ifaceState.stack.last_now unit ready_' (by intro imp; cases imp)
        simpa only [joinedView, selected, EgressPoint.chooseTransport, EgressState.chooseTransport,
          tcp_after_preference, ctrl, state, socketsWrite] using sel
      obtain ⟨j, room, reserve, kept, trace⟩ := hDenial prepRun headerRun added
        (by simpa only [selected, EgressPoint.chooseTransport, EgressState.chooseTransport] using transmit) unavailable written rfl rfl
      exact .inr ⟨offset, unit.requested, total, j, room, reserve, kept, trace⟩

#print axioms native_transport_full_exact

end StackGlue.Poll
