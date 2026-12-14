import StackProofs.Top.Glue.IpUp
import StackProofs.Top.Glue.EthernetIngress
import TcpLayer.Effect.Tcp.ArriveAnswer
import TcpLayer.Effect.Tcp.TakeLesson
import TcpLayer.Top.Assembly.Discharges.ArriveReturns
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Records.ArriveIcmpPlus

/-! # TCP records handed up by IP

The transport pair sends TCP records to the same translated arrival as
the fused stack. An ICMP error also reads and applies the TCP path lesson
before returning to the caller. -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_core
open TcpProtoSpec TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus
open StackDriven.Prepare (linkTakes ipTakes transportsTakes)

set_option autoImplicit false

namespace StackGlue

variable {R MB : Usize} {T B G C O X U P D A : Type}
variable (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
variable (udp : fictionet_layer_udp.memory.Memory X U P D A)

private abbrev tcpTakes :=
  fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple tcp

/-- A TCP record dispatches without calling UDP or changing the pair's
turn or holder. -/
theorem pair_arrive_tcp_done (u : upper.Transports T X B G C O U P D A)
    (turn holder : layer.Turn) (now : U64) {b : _} {next : fictionet_layer_tcp.Tcp T B G C O}
    (protocol : fictionet_interface_datagrams.Up.Insts.Fictionet_coreLayerRouted.protocol b =
      ok fictionet_layer_tcp.PROTOCOL)
    (received : (tcpTakes tcp).arrive u.tcp now b = ok (.Done, next)) :
    (transportsTakes tcp udp).arrive
      ⟨u.tcp, fictionet_layer_tcp.PROTOCOL, u.udp, fictionet_layer_udp.PROTOCOL, turn, holder⟩ now b =
      ok (.Done, ⟨next, fictionet_layer_tcp.PROTOCOL, u.udp, fictionet_layer_udp.PROTOCOL, turn, holder⟩) := by
  unfold transportsTakes
  dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
    fictionet_interface_datagrams.Up.Insts.Fictionet_coreLayerRouted]
  unfold layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive
  dsimp only [tcpTakes,
    fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple]
    at received
  simp only [protocol, received, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte]

/-- After Link and IP hand up an ICMP error for TCP, both frame
deliveries return the same states, including TCP's lesson applied to
IP. The TCP arrival witness comes from the carried TCP invariant. -/
theorem deliver_tcp_icmp_eq
    {laws : TcpStorageLaws tcp} {config : fictionet_layer_tcp.memory.Config}
    {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    (s : Stack R MB) (u : upper.Transports T X B G C O U P D A)
    (turn holder : layer.Turn) (inner : layer.Pending (fictionet_interface_packets.Frame U32))
    (outer : layer.Pending (fictionet_interface_datagrams.IpSend U32 Unit)) (frame : Slice U8)
    {packet link ip : _} (e : fictionet_interface_datagrams.Errored (Slice U8))
    {l : List (CallsEv Msg)} {h : List LayerEv}
    (related : TcpTopInvPlus tcp laws config key cookieKey deviceMtu u.tcp l h)
    (linkUp : linkTakes.arrive s.link s.last_now { bytes := frame } = ok (.Up packet, link))
    (ipUp : (ipTakes R MB).arrive s.ip s.last_now packet =
      ok (.Up (.Upward (.Error fictionet_layer_tcp.PROTOCOL e)), ip)) :
    Stack.deliver_frame (upper.Transports.Insts.Fictionet_stackUpper tcp udp) s u frame =
      joinedDelivery tcp udp s u turn holder inner outer frame := by
  obtain ⟨answer, after, received, _⟩ :=
    TcpLayerTopHandshakeArriveIcmpEnd.arrive_icmp_plus s.last_now fictionet_layer_tcp.PROTOCOL e related
  have done := TcpEffect.takes_arrive_answer_done tcp received
  subst answer
  exact deliver_ip_up_eq tcp udp s u turn holder inner outer frame _ _ _ _ _ _ true
    linkUp ipUp rfl (pair_arrive_tcp_done tcp udp u turn holder s.last_now rfl received)
    (fun impossible => by cases impossible)

/-- The ordinary segment path agrees when the arrival leaves no transport
lesson to read. The TCP arrival always supplies the same Done answer. -/
theorem deliver_tcp_segment_eq
    (s : Stack R MB) (u : upper.Transports T X B G C O U P D A)
    (turn holder : layer.Turn) (inner : layer.Pending (fictionet_interface_packets.Frame U32))
    (outer : layer.Pending (fictionet_interface_datagrams.IpSend U32 Unit)) (frame : Slice U8)
    {packet link ip : _} (segment : fictionet_interface_datagrams.Datagram (Slice U8))
    {after : fictionet_layer_tcp.Tcp T B G C O} {answer : _}
    (linkUp : linkTakes.arrive s.link s.last_now { bytes := frame } = ok (.Up packet, link))
    (ipUp : (ipTakes R MB).arrive s.ip s.last_now packet =
      ok (.Up (.Upward (.Transport fictionet_layer_tcp.PROTOCOL segment)), ip))
    (received : (tcpTakes tcp).arrive u.tcp s.last_now (.Upward (.Transport fictionet_layer_tcp.PROTOCOL segment)) =
      ok (answer, after))
    (tcpQuiet : after.too_big = none) (udpQuiet : u.udp.too_big = none) :
    Stack.deliver_frame (upper.Transports.Insts.Fictionet_stackUpper tcp udp) s u frame =
      joinedDelivery tcp udp s u turn holder inner outer frame := by
  have done := TcpEffect.takes_arrive_answer_done tcp received
  subst answer
  exact deliver_ip_up_eq tcp udp s u turn holder inner outer frame _ _ _ _ _ _ false
    linkUp ipUp rfl (pair_arrive_tcp_done tcp udp u turn holder s.last_now rfl received)
    (fun _ => ⟨tcpQuiet, udpQuiet⟩)

/-- After Link and IP hand up a TCP segment, TCP's invariant gives the
returning native call. Taking the segment preserves the path lesson, so
the ordinary path agrees on both media when both slots start empty. -/
theorem deliver_tcp_segment_medium_eq
    {laws : TcpStorageLaws tcp} {config : fictionet_layer_tcp.memory.Config}
    {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    (s : Stack R MB) (u : upper.Transports T X B G C O U P D A)
    (turn holder : layer.Turn) (inner : layer.Pending (fictionet_interface_packets.Frame U32))
    (outer : layer.Pending (fictionet_interface_datagrams.IpSend U32 Unit)) (frame : Slice U8)
    {packet link ip : _} (segment : fictionet_interface_datagrams.Datagram (Slice U8))
    {l : List (CallsEv Msg)} {h : List LayerEv}
    (related : TcpTopInvPlus tcp laws config key cookieKey deviceMtu u.tcp l h)
    (linkUp : linkTakes.arrive s.link s.last_now { bytes := frame } = ok (.Up packet, link))
    (ipUp : (ipTakes R MB).arrive s.ip s.last_now packet =
      ok (.Up (.Upward (.Transport fictionet_layer_tcp.PROTOCOL segment)), ip))
    (tcpQuiet : u.tcp.too_big = none) (udpQuiet : u.udp.too_big = none) :
    (s.link.medium = .Ip →
      Stack.deliver_frame_ip (upper.Transports.Insts.Fictionet_stackUpper tcp udp) s u frame =
        joinedDelivery tcp udp s u turn holder inner outer frame) ∧
    (s.link.medium = .Ethernet →
      Stack.deliver_frame_eth (upper.Transports.Insts.Fictionet_stackUpper tcp udp) s u frame =
        joinedDelivery tcp udp s u turn holder inner outer frame) := by
  obtain ⟨_, _, received⟩ := TcpLayerTopAssemblyDischarges.tcp_arrive_returns related s.last_now
    (.Upward (.Transport fictionet_layer_tcp.PROTOCOL segment))
  have keepsLesson := TcpEffect.PathLesson.arrives_transport_keeps_lesson tcp received
  have equal := deliver_tcp_segment_eq tcp udp s u turn holder inner outer frame segment
    linkUp ipUp received (keepsLesson.trans tcpQuiet) udpQuiet
  exact ⟨fun medium => (deliver_frame_ip_eq _ _ _ _ medium).trans equal,
    fun medium => (deliver_frame_eth_eq _ _ _ _ medium).trans equal⟩

/-- On either medium a group TCP datagram only advances the TCP clock.
The clock equation supplies the return and preserves the empty input lesson slots. -/
theorem deliver_tcp_group_eq
    (s : Stack R MB) (u : upper.Transports T X B G C O U P D A)
    (turn holder : layer.Turn) (inner : layer.Pending (fictionet_interface_packets.Frame U32))
    (outer : layer.Pending (fictionet_interface_datagrams.IpSend U32 Unit)) (frame : Slice U8)
    {packet link ip : _} (segment : fictionet_interface_datagrams.Datagram (Slice U8))
    (linkUp : linkTakes.arrive s.link s.last_now { bytes := frame } = ok (.Up packet, link))
    (ipUp : (ipTakes R MB).arrive s.ip s.last_now packet =
      ok (.Up (.Upward (.Transport fictionet_layer_tcp.PROTOCOL segment)), ip))
    (group : segment.delivery ≠ .Unicast ∨ fictionet_layer_tcp.destination_group segment.endpoints = ok true)
    (tcpQuiet : u.tcp.too_big = none) (udpQuiet : u.udp.too_big = none) :
    (s.link.medium = .Ip →
      Stack.deliver_frame_ip (upper.Transports.Insts.Fictionet_stackUpper tcp udp) s u frame =
        joinedDelivery tcp udp s u turn holder inner outer frame) ∧
    (s.link.medium = .Ethernet →
      Stack.deliver_frame_eth (upper.Transports.Insts.Fictionet_stackUpper tcp udp) s u frame =
        joinedDelivery tcp udp s u turn holder inner outer frame) := by
  have received := TcpEffect.takes_arrive_group_eq tcp u.tcp s.last_now fictionet_layer_tcp.PROTOCOL segment group
  have equal := deliver_tcp_segment_eq tcp udp s u turn holder inner outer frame segment
    linkUp ipUp received tcpQuiet udpQuiet
  exact ⟨fun medium => (deliver_frame_ip_eq _ _ _ _ medium).trans equal,
    fun medium => (deliver_frame_eth_eq _ _ _ _ medium).trans equal⟩

/-- The specialized bare-IP and Ethernet entry points preserve the
reached TCP ICMP arrival and path-lesson equality. -/
theorem deliver_tcp_icmp_medium_eq
    {laws : TcpStorageLaws tcp} {config : fictionet_layer_tcp.memory.Config}
    {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    (s : Stack R MB) (u : upper.Transports T X B G C O U P D A)
    (turn holder : layer.Turn) (inner : layer.Pending (fictionet_interface_packets.Frame U32))
    (outer : layer.Pending (fictionet_interface_datagrams.IpSend U32 Unit)) (frame : Slice U8)
    {packet link ip : _} (e : fictionet_interface_datagrams.Errored (Slice U8))
    {l : List (CallsEv Msg)} {h : List LayerEv}
    (related : TcpTopInvPlus tcp laws config key cookieKey deviceMtu u.tcp l h)
    (linkUp : linkTakes.arrive s.link s.last_now { bytes := frame } = ok (.Up packet, link))
    (ipUp : (ipTakes R MB).arrive s.ip s.last_now packet =
      ok (.Up (.Upward (.Error fictionet_layer_tcp.PROTOCOL e)), ip)) :
    (s.link.medium = .Ip →
      Stack.deliver_frame_ip (upper.Transports.Insts.Fictionet_stackUpper tcp udp) s u frame =
        joinedDelivery tcp udp s u turn holder inner outer frame) ∧
    (s.link.medium = .Ethernet →
      Stack.deliver_frame_eth (upper.Transports.Insts.Fictionet_stackUpper tcp udp) s u frame =
        joinedDelivery tcp udp s u turn holder inner outer frame) := by
  have equal := deliver_tcp_icmp_eq tcp udp s u turn holder inner outer frame e related linkUp ipUp
  exact ⟨fun medium => (deliver_frame_ip_eq _ _ _ _ medium).trans equal,
    fun medium => (deliver_frame_eth_eq _ _ _ _ medium).trans equal⟩

#print axioms deliver_tcp_segment_medium_eq
#print axioms deliver_tcp_group_eq
#print axioms deliver_tcp_icmp_medium_eq

end StackGlue
