import StackProofs.Top.Glue.PollPublicPollJoinTurnSent

/-! # A transport turn that sends, for both transports on both media -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines Machines.Calls Machines.Storage
open StackDriven.Prepare (ipLayer networkTakes transportsTakes)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState lm im D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint lm im D TM UM TE UE B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst

/-- A Sent step took in a packet for the host itself, or it writes one frame. The joined layers, at the native state
before it, write the same octets and come to the native state after it. -/
theorem native_transport_sent_exact
    {isIp : Bool} {now : fictionet_core.Time} {start after : State} {turn : layer.Turn} (control : Control)
    (medium : start.ifaceState.stack.link.medium = if isIp then .Ip else .Ethernet)
    (own : isIp = true → StackDriven.Own
      (⟨start.ifaceState.stack, ⟨start.sockets.tcp.host, start.sockets.udp.udp⟩⟩ :
        StackDriven.State lm im TM B G C O UM U P Rows Addr))
    (payload : isIp = true → IpPayloadFitsMtu start.ifaceState.stack.ip)
    (coherent : isIp = false → LinkLayerArp.LinkCoherent start.ifaceState.stack.link)
    (exactDev : DeviceTransmitExact driver start.dev now)
    (step : (match turn with
      | .First => iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp start.ifaceState now start.dev start.sockets
      | .Second => iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp start.ifaceState now start.dev
          start.sockets) = ok (.Sent, after.toTuple)) :
    (match turn with
      | .First => StackEffect.Iface.TcpStayed tcp udp start.ifaceState start.sockets .Sent after.ifaceState after.sockets
      | .Second => StackEffect.Iface.UdpStayed tcp udp start.ifaceState start.sockets .Sent after.ifaceState
          after.sockets) ∧ after.dev = start.dev ∨
    ∃ op frame, NativeTransportEmission (tcp := tcp) (udp := udp)
        (joinedView (start.chooseTransport turn).ifaceState start.sockets control)
        (joinedView after.ifaceState after.sockets { control with transportPending := .Nothing })
        start.ifaceState.stack.last_now frame ∧
      TxDeviceTrace driver now start.dev [op] after.dev ∧ op.bytes = frame ∧ op.bytes.len = op.len := by
  let selected : Point := ⟨start.chooseTransport turn, control,
    joinedView (start.chooseTransport turn).ifaceState start.sockets control⟩
  have bareOwn (bare : isIp = true) : StackDriven.Own
      (⟨selected.concrete.ifaceState.stack,
        ⟨selected.concrete.sockets.tcp.host, selected.concrete.sockets.udp.udp⟩⟩ :
          StackDriven.State lm im TM B G C O UM U P Rows Addr) :=
    ⟨(own bare).link_due, (own bare).link_clock, (own bare).ip_fits_link, (own bare).ip_clock⟩
  have wrap (ran : ∃ joined op frame, NativeTransportEmission (tcp := tcp) (udp := udp) selected.joined joined
        start.ifaceState.stack.last_now frame ∧
      Related after.ifaceState after.sockets { control with transportPending := .Nothing } joined ∧
      TxDeviceTrace driver now start.dev [op] after.dev ∧ op.bytes = frame ∧ op.bytes.len = op.len) :
      ∃ op frame, NativeTransportEmission (tcp := tcp) (udp := udp) selected.joined
        (joinedView after.ifaceState after.sockets { control with transportPending := .Nothing })
        start.ifaceState.stack.last_now frame ∧
      TxDeviceTrace driver now start.dev [op] after.dev ∧ op.bytes = frame ∧ op.bytes.len = op.len := by
    obtain ⟨joined, op, frame, emission, related, rest⟩ := ran
    obtain rfl : joined = _ := related
    exact ⟨op, frame, emission, rest⟩
  cases turn with
  | First =>
    have ready_ : ∃ unit written, (tcpLayer Tcp).prepare start.sockets.tcp.host
        start.ifaceState.stack.last_now = ok (some unit, written) := by
      cases isIp with
      | true =>
        rcases tcp_ip_step_sent_operations driver tcp udp step with ⟨⟨prepared, -⟩, -⟩ | ⟨_, _, _, _, _, _, _, prepared, _⟩ <;>
          exact ⟨_, _, prepared⟩
      | false =>
        rcases tcp_eth_step_sent_operations driver tcp udp step with
          ⟨⟨prepared, -⟩, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, prepared, _⟩ <;> exact ⟨_, _, prepared⟩
    obtain ⟨_, _, ready_⟩ := ready_
    have sent := (tcp_step_with_preferred_turn (udp := udp) isIp driver start.ifaceState now
      start.dev start.sockets ready_).trans step
    cases isIp with
    | true =>
      exact (bare_tcp_sent_exact (point := selected) rfl rfl medium (bareOwn rfl) (payload rfl) exactDev sent).imp
        (And.imp_left (·.turn)) wrap
    | false =>
      exact (ethernet_tcp_sent_exact (point := selected) rfl rfl medium (coherent rfl) exactDev sent).imp
        (And.imp_left (·.turn)) wrap
  | Second =>
    have ready_ : ∃ unit written, (udpLayer Udp).prepare start.sockets.udp.udp
        start.ifaceState.stack.last_now = ok (some unit, written) := by
      cases isIp with
      | true =>
        rcases udp_ip_step_sent_operations driver tcp udp step with ⟨⟨prepared, -⟩, -⟩ | ⟨_, _, _, _, _, _, _, prepared, _⟩ <;>
          exact ⟨_, _, prepared⟩
      | false =>
        rcases udp_eth_step_sent_operations driver tcp udp step with
          ⟨⟨prepared, -⟩, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, prepared, _⟩ <;> exact ⟨_, _, prepared⟩
    obtain ⟨_, _, ready_⟩ := ready_
    have sent : iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp selected.concrete.ifaceState now
        selected.concrete.dev selected.concrete.sockets = ok (.Sent, after.toTuple) :=
      (udp_step_with_preferred_turn (ready := start) isIp ready_).trans step
    cases isIp with
    | true =>
      exact (bare_udp_sent_exact (point := selected) rfl rfl medium (bareOwn rfl) (payload rfl) exactDev sent).imp
        (And.imp_left (·.turn)) wrap
    | false =>
      exact (ethernet_udp_sent_exact (point := selected) rfl rfl medium (coherent rfl) exactDev sent).imp
        (And.imp_left (·.turn)) wrap

#print axioms native_transport_sent_exact

end StackGlue.Poll
