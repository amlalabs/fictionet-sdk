import StackProofs.Acceptance.OnMemory
import IpLayer.Top.WrapProtocol
import StackProofs.Top.Accept.OwedLowerStep
import StackProofs.Top.Glue.PollEgressBareLinkKept
import StackProofs.Top.Glue.PollEgressIpOwesAsked
import StackProofs.Top.Glue.PollNetTraceIpTransportRan
import StackProofs.Top.Glue.PollNetTraceWrapBehind
import StackProofs.Top.Glue.PollNetTraceWriteProducerTurn
import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressTcpLowerPayload
import StackProofs.Top.Glue.TcpBareRetry
import StackProofs.Top.Glue.TransportProtocolNumbers
import UdpLayer.Top.SentUnit

/-! # A transport's step on bare IP writes no ICMPv4 packet

Its frame is what IP's `wrap` made, whose protocol octet is the transport's number: 6 or 17. The messages IP owes
stay as they are. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend)
open IpLayerWire FictionetSpec.Ip StackGlue.Poll
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackAccept

variable {R MB : Usize} {D TM UM TE UE B G C O P Q Rows Addr : Type} {rest : List StackBoundary.Frame}
  {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE P Q Rows Addr}
  {now : time.Instant} {dev dev' : D} {went : iface.Went}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE P Q Rows Addr

/-- None of the frames written in `calls` is an ICMPv4 packet. -/
def NoIcmp4 (calls : List (PublicDeviceCall D)) : Prop := (wroteIn calls).filter isIcmp4 = []

/-- What a transport wrote on bare IP, for a unit that carries its own length and is not of ICMP. -/
private theorem turn_not_icmp {s s' : stackOn! lm R MB} {calls : List (IpCallAt R MB)} {prepared writer}
    {entries : List (PublicDeviceEntry D)} {device : List (PublicDeviceCall D)} (ip : IpOwesFirst rest s.ip)
    (made : TurnProduced true s s' now calls prepared writer went device)
    (order : PublicStepOrder driver now true dev went entries device dev')
    (asks : ∀ {unit head}, prepared unit →
      fictionet_layer_ip.Host.header_for (ipMem R MB) s.ip.host unit.requested = ok (.Now head) →
        unit.requested.payload.val = unit.len.val ∧ unit.requested.protocol.val ≠ 1) : NoIcmp4 device := by
  cases made with
  | unwritten unsent => cases order with
    | idle | full => rfl
    | sent => exact absurd rfl unsent
  | @wrap write unit head _ _ room written asked header _ _ _ sized _ ran _ frame =>
    have ready := ip_header_ready header
    obtain ⟨length, other⟩ := asks asked ready
    obtain ⟨-, -, bytes⟩ := IpLayerPads.header_shape (ipMem R MB) s.ip _ _ ready
    have most := StackGlue.ip_ready_bytes_le s _ _ header
    have least := ip_ready_header_least_length ready
    have limits := ip.payload
    have fits : match unit.requested.destination with
        | .V4 _ => 20 ≤ room.length ∧ room.length ≤ 65535
        | .V6 _ => 40 ≤ room.length ∧ room.length ≤ 65575 := by
      cases family : unit.requested.destination with
      | V4 _ => rw [family] at most; dsimp only at most ⊢; omega
      | V6 _ =>
        have := ip_ready_header_six ready family
        rw [family] at most; dsimp only at most ⊢; omega
    have octets : write.emitted.val = written.val := by
      generalize write.emitted.val = emitted at frame
      cases frame; rfl
    have one : wroteIn [.wrote now (publicWriteOf true write)] = [written.val] := by
      simp only [wroteIn, List.filterMap_cons, List.filterMap_nil, publicWriteOf_operation, octets]
    rw [NoIcmp4, one, List.filter_eq_nil_iff]
    intro frame here icmp
    cases List.mem_singleton.mp here
    simp only [isIcmp4_wire, decide_eq_true_eq] at icmp
    exact other ((IpLayerTop.wrap_names_protocol ready fits ran icmp.1).symm.trans icmp.2)

theorem owed_tcp_step {s s' : ifaceOn! lm R MB} {set set' : Socks} (owes : BareOwes rest s.stack)
    (ran : iface.egress.InterfaceOf.tcp_step true lm.mem driver tcp udp s now dev set = ok (went, s', dev', set')) :
    BareOwes rest s'.stack ∧ ∃ entries calls, PublicDeviceOrder driver dev entries calls dev' ∧ NoIcmp4 calls := by
  obtain ⟨_, made, asked⟩ := tcpStepCalls_ran ran
  obtain ⟨entries, device, order, -, _, produced⟩ :=
    tcp_step_produced (by rw [owes.link.medium]; rfl) ran made
  have link := tcp_step_bare_link ran
  refine ⟨⟨link ▸ owes.link, link ▸ owes.silent, owes.ip.asked asked (tcpStepCalls_asks made), link ▸ owes.fits⟩, entries, device,
    order.order.1, turn_not_icmp owes.ip produced order fun prepared ready => ?_⟩
  refine ⟨tcp_unit_payload_of_ready prepared ready, ?_⟩
  rw [(tcp_unit_request prepared).2, tcp_protocol_number]
  decide

theorem owed_udp_step {s s' : ifaceOn! lm R MB} {set set' : Socks} (owes : BareOwes rest s.stack)
    (ran : iface.egress.InterfaceOf.udp_step true lm.mem driver tcp udp s now dev set = ok (went, s', dev', set')) :
    BareOwes rest s'.stack ∧ ∃ entries calls, PublicDeviceOrder driver dev entries calls dev' ∧ NoIcmp4 calls := by
  obtain ⟨_, made, asked⟩ := udpStepCalls_ran ran
  obtain ⟨entries, device, order, -, _, produced⟩ :=
    udp_step_produced (by rw [owes.link.medium]; rfl) ran made
  have link := udp_step_bare_link ran
  refine ⟨⟨link ▸ owes.link, link ▸ owes.silent, owes.ip.asked asked (udpStepCalls_asks made), link ▸ owes.fits⟩, entries, device,
    order.order.1, turn_not_icmp owes.ip produced order fun {unit head} prepared ready => ?_⟩
  refine ⟨?_, ?_⟩
  · have payload := UdpLayerTop.udp_prepare_payload prepared
    obtain ⟨-, -, bytes⟩ := IpLayerPads.header_shape (ipMem R MB) s.stack.ip _ _ ready
    have least := ip_ready_header_least_length ready
    have : head.requested.bytes.val ≤ 4294967295 := by scalar_tac
    omega
  · rw [(UdpLayerTop.udp_prepare_receiver_limit_none _ _ _ _ _ prepared).2]
    decide

#print axioms owed_tcp_step
#print axioms owed_udp_step

end StackAccept
