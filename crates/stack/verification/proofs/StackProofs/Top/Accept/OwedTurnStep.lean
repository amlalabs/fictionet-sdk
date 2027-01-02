import IpLayer.Top.WrapProtocol
import StackProofs.Top.Accept.OwedLowerStep
import StackProofs.Top.Glue.PollNetTraceIpTransportRan
import IpLayer.Top.WrapBehind
import StackProofs.Top.Glue.PollNetTraceWriteProducerTurn
import StackProofs.Top.Glue.PollReturnsIp
import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressTcpLowerPayload
import StackProofs.Top.Glue.TcpBareRetry
import StackProofs.Top.Glue.TransportProtocolNumbers
import UdpLayer.Top.SentUnit

/-! # A transport's step on bare IP writes no ICMPv4 packet

Its frame is what IP's `wrap` made, whose protocol octet is the transport's number: 6 or 17. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams (IpSend)
open IpLayerWire FictionetSpec.Ip StackGlue.Poll
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackAccept

variable {im : IpMemory} {D TM UM TE UE B G C O P Q Rows Addr : Type} {rest : List StackBoundary.Frame}
  {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE P Q Rows Addr}
  {now : fictionet_core.Time} {dev dev' : D} {went : iface.Went}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE P Q Rows Addr

/-- None of the frames written in `calls` is an ICMPv4 packet. -/
def NoIcmp4 (calls : List (PublicDeviceCall D)) : Prop := (wroteIn calls).filter isIcmp4 = []

/-- What a step asked the device, by its answer: at most one frame is written, and only by a step that sent. -/
structure OneWrite (went : iface.Went) (calls : List (PublicDeviceCall D)) : Prop where
  unsent : went ≠ .Sent → wroteIn calls = []
  one : (wroteIn calls).length ≤ 1

private theorem _root_.StackGlue.Poll.PublicStepOrder.one_write {entries : List (PublicDeviceEntry D)}
    {calls : List (PublicDeviceCall D)} {bare : Bool} (order : PublicStepOrder driver now bare dev went entries calls dev') :
    OneWrite went calls := by
  cases order with
  | sent => exact ⟨fun unsent => absurd rfl unsent, le_rfl⟩
  | _ => exact ⟨fun _ => rfl, Nat.zero_le _⟩

/-- What a transport wrote on bare IP, for a unit that carries its own length and is not of ICMP. -/
private theorem turn_not_icmp {s s' : stackOn! lm im} {calls : List (IpCallAt im)} {Host : Type} {prepared writer}
    {left : Host} {entries : List (PublicDeviceEntry D)} {device : List (PublicDeviceCall D)} (reads : IpTablesRead s.ip)
    (made : TurnProduced true s s' now calls prepared writer left went device)
    (order : PublicStepOrder driver now true dev went entries device dev')
    (asks : ∀ {unit head}, prepared unit →
      fictionet_layer_ip.Host.header_for (ipMem im) s.ip.host unit.requested = ok (.Now head) →
        unit.requested.payload.val = unit.len.val ∧ unit.requested.protocol.val ≠ 1) : NoIcmp4 device := by
  cases made with
  | unwritten unsent => cases order with
    | idle | full | later => rfl
    | sent | inside => exact absurd rfl unsent
  | crossed => rfl
  | @wrap write unit head _ _ room written asked header _ _ _ sized _ ran _ frame =>
    have ready := (IpLayerTop.header_ready.mp header).1
    obtain ⟨length, other⟩ := asks asked ready
    obtain ⟨-, -, bytes⟩ := IpLayerPads.header_shape (ipMem im) s.ip _ _ ready
    have most := StackGlue.ip_ready_bytes_le s _ _ header
    have least := IpLayerTop.header_least ready
    have := reads.payload4
    have := reads.payload6
    have := reads.bounds.mtuLe
    have fits : match unit.requested.destination with
        | .V4 _ => 20 ≤ room.length ∧ room.length ≤ 65535
        | .V6 _ => 40 ≤ room.length ∧ room.length ≤ 65575 := by
      cases family : unit.requested.destination with
      | V4 _ => rw [family] at most; dsimp only at most ⊢; omega
      | V6 _ =>
        have := IpLayerTop.header_six ready family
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

theorem owed_tcp_step {s s' : ifaceOn! lm im} {set set' : Socks} (owes : BareOwes rest s.stack) (reads : IpTablesRead s.stack.ip)
    (ran : iface.egress.InterfaceOf.tcp_step true lm.mem im.mem driver tcp udp s now dev set = ok (went, s', dev', set')) :
    ∃ entries calls, PublicDeviceOrder driver dev entries calls dev' ∧ NoIcmp4 calls ∧ OneWrite went calls := by
  obtain ⟨_, made, -⟩ := tcpStepCalls_ran ran
  obtain ⟨entries, device, order, -, _, produced⟩ :=
    tcp_step_produced (fun _ => by rw [owes.link.medium]; rfl) ran made
  refine ⟨entries, device, order.order.1, turn_not_icmp reads produced order fun prepared ready => ?_, order.one_write⟩
  refine ⟨tcp_unit_payload_of_ready prepared ready, ?_⟩
  rw [(tcp_unit_request prepared).2.1, tcp_protocol_number]
  decide

theorem owed_udp_step {s s' : ifaceOn! lm im} {set set' : Socks} (owes : BareOwes rest s.stack) (reads : IpTablesRead s.stack.ip)
    (ran : iface.egress.InterfaceOf.udp_step true lm.mem im.mem driver tcp udp s now dev set = ok (went, s', dev', set')) :
    ∃ entries calls, PublicDeviceOrder driver dev entries calls dev' ∧ NoIcmp4 calls ∧ OneWrite went calls := by
  obtain ⟨_, made, -⟩ := udpStepCalls_ran ran
  obtain ⟨entries, device, order, -, _, produced⟩ :=
    udp_step_produced (fun _ => by rw [owes.link.medium]; rfl) ran made
  refine ⟨entries, device, order.order.1, turn_not_icmp reads produced order fun {unit head} prepared ready => ?_, order.one_write⟩
  refine ⟨?_, ?_⟩
  · have payload := UdpLayerTop.udp_prepare_payload prepared
    obtain ⟨-, -, bytes⟩ := IpLayerPads.header_shape (ipMem im) s.stack.ip _ _ ready
    have least := IpLayerTop.header_least ready
    have : head.requested.bytes.val ≤ 4294967295 := by scalar_tac
    omega
  · rw [(UdpLayerTop.udp_prepare_receiver_limit_none _ _ _ _ _ prepared).2]
    decide

#print axioms owed_tcp_step
#print axioms owed_udp_step

end StackAccept
