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
    ∃ next op frame, NativeTransportEmission (tcp := tcp) (udp := udp)
        (joinedView start.ifaceState start.sockets (control.choose turn))
        (joinedView after.ifaceState after.sockets
          { control with turn := next, chosen := turn, transportPending := .Nothing })
        start.ifaceState.stack.last_now frame ∧
      TxDeviceTrace driver now start.dev [op] after.dev ∧ op.bytes = frame ∧ op.bytes.len = op.len := by
  let selected : Point := ⟨start, control.choose turn, joinedView start.ifaceState start.sockets (control.choose turn)⟩
  have wrap {next} (ran : ∃ joined op frame, NativeTransportEmission (tcp := tcp) (udp := udp) selected.joined joined
        start.ifaceState.stack.last_now frame ∧
      Related after.ifaceState after.sockets { selected.control with turn := next, transportPending := .Nothing } joined ∧
      TxDeviceTrace driver now start.dev [op] after.dev ∧ op.bytes = frame ∧ op.bytes.len = op.len) :
      ∃ next op frame, NativeTransportEmission (tcp := tcp) (udp := udp) selected.joined
        (joinedView after.ifaceState after.sockets
          { control with turn := next, chosen := turn, transportPending := .Nothing })
        start.ifaceState.stack.last_now frame ∧
      TxDeviceTrace driver now start.dev [op] after.dev ∧ op.bytes = frame ∧ op.bytes.len = op.len := by
    obtain ⟨joined, op, frame, emission, related, rest⟩ := ran
    obtain rfl : joined = _ := related
    exact ⟨next, op, frame, emission, rest⟩
  cases turn <;> cases isIp
  · exact (ethernet_tcp_sent_exact (point := selected) rfl rfl rfl medium (coherent rfl) exactDev step).imp_right wrap
  · exact (bare_tcp_sent_exact (point := selected) rfl rfl rfl medium (own rfl) (payload rfl) exactDev step).imp_right wrap
  · exact (ethernet_udp_sent_exact (point := selected) rfl rfl rfl medium (coherent rfl) exactDev step).imp_right wrap
  · exact (bare_udp_sent_exact (point := selected) rfl rfl rfl medium (own rfl) (payload rfl) exactDev step).imp_right wrap

#print axioms native_transport_sent_exact

end StackGlue.Poll
