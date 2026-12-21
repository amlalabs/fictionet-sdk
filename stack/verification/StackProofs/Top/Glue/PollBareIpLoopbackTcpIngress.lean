import StackProofs.Top.Glue.PollBareIpLoopbackIngress
import TcpLayer.Effect.Tcp.ArriveAnswer

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.StorageSliceVec
open StackEffect.Tx (ipMem)
open IpLayerWire FictionetSpec.Ip

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev addr := bareIpLoopbackCidr.address
private abbrev udpMemory := vecUdpSocketsMemory .Off
private abbrev tcpArrive :=
  fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive vecTcpMemory

/-- Native IPv4 delivers a whole TCP loopback frame with the original packet,
local endpoints and exact TCP slice bounds. -/
theorem bare_ip_loopback_ipv4_tcp_input {R MB : Usize} (s : Stack R MB)
    (frame : Slice U8) (packet : Ipv4Datagram)
    (count : s.ip.host.v4_len = 1#usize) (head : s.ip.host.v4.val[0]? = some bareIpLoopbackCidr)
    (loopback : s.ip.host.config.loopback = true)
    (encoded : Ipv4Encodes packet (wire frame.val)) (ihl : packet.header.ihl.toNat = 5)
    (mf : packet.header.mf = false) (offset : packet.header.fragmentOffset.toNat = 0)
    (protocol : packet.header.protocol.toNat = 6)
    (source : packet.header.src.toNat = addr.val) (destination : packet.header.dst.toNat = addr.val) :
    ∃ d : fictionet_interface_datagrams.Datagram (Slice U8),
      v4.arrive (ipMem R MB) s.ip (Machines.callNow s.last_now) .Unicast frame =
        ok (.Up (.Upward (.Transport fictionet_layer_tcp.PROTOCOL d)), s.ip) ∧
      d.packet = frame ∧ d.start = 20#u32 ∧ d.end = UScalar.cast .U32 frame.len ∧
      d.endpoints = .V4 addr addr ∧ d.delivery = .Unicast ∧ d.source_class = .Unicast ∧
      d.specific = .Destination ∧ d.link = .Unicast ∧ d.reply_allowed = true := by
  have tcpProtocol : fictionet_layer_tcp.PROTOCOL = 6#u8 := by unfold fictionet_layer_tcp.PROTOCOL; rfl
  rw [tcpProtocol]
  exact bare_ip_loopback_ipv4_transport_arrive s.ip (Machines.callNow s.last_now) frame packet
    count head loopback encoded ihl mf offset 6#u8 protocol (by unfold v4.ICMP; decide) source destination

/-- On a returning native TCP arrival, the bare-IP socket facade installs the
returned TCP host, marks TCP input and leaves the UDP facade intact. -/
theorem bare_ip_loopback_deliver_owned_tcp {R MB : Usize} (s : Stack R MB)
    (ss : AppVecSockets) (frame : Slice U8) (packet : Ipv4Datagram)
    (d : fictionet_interface_datagrams.Datagram (Slice U8)) (next : AppVecTcpHost)
    (encoded : Ipv4Encodes packet (wire frame.val)) (ihl : packet.header.ihl.toNat = 5)
    (fits : frame.len ≤ s.link.receive_limit) (due : Stack.sync_link_due s = ok s)
    (routes4 : s.ip.host.routes4_len = 0#usize)
    (ip : v4.arrive (ipMem R MB) s.ip (Machines.callNow s.last_now) .Unicast frame =
      ok (.Up (.Upward (.Transport fictionet_layer_tcp.PROTOCOL d)), s.ip))
    {answer : _}
    (taken : tcpArrive ss.tcp.host s.last_now (.Upward (.Transport fictionet_layer_tcp.PROTOCOL d)) =
      ok (answer, next)) :
    Stack.deliver_frame_ip (socketUpper vecTcpSocketsMemory udpMemory) s ss frame =
      ok (s, { ss with
        tcp := { ss.tcp with
          host := next
          due_at := 0#u64
          input := true
          touched := true
          pending := if ss.tcp.count = 0#usize then true else ss.tcp.pending }
        arrived_changed := true }) := by
  have done : answer = .Done := by
    apply TcpEffect.takes_arrive_answer_done vecTcpMemory
      (s := ss.tcp.host) (next := next) (now := s.last_now)
      (below := .Upward (.Transport fictionet_layer_tcp.PROTOCOL d))
    exact taken
  subst answer
  have upper : (socketUpper vecTcpSocketsMemory udpMemory).arrive ss s.last_now
      (.Upward (.Transport fictionet_layer_tcp.PROTOCOL d)) =
      ok (none, { ss with
        tcp := { ss.tcp with
          host := next
          due_at := 0#u64
          input := true
          touched := true
          pending := if ss.tcp.count = 0#usize then true else ss.tcp.pending }
        arrived_changed := true }) := by
    change sockets.SocketSet.Insts.Fictionet_stackUpper.arrive vecTcpSocketsMemory udpMemory ss s.last_now
      (.Upward (.Transport fictionet_layer_tcp.PROTOCOL d)) = _
    have take :
        fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
        vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst ss.tcp.host
        s.last_now (.Upward (.Transport fictionet_layer_tcp.PROTOCOL d)) = ok (.Done, next) := taken
    by_cases empty : ss.tcp.count = 0#usize <;>
      simp [sockets.SocketSet.Insts.Fictionet_stackUpper.arrive, sockets.tcp.TcpSockets.mark_input,
      fictionet_interface_datagrams.Up.Insts.Fictionet_coreLayerRouted.protocol,
      fictionet_interface_datagrams.upward_protocol, take, empty]
  exact bare_ip_loopback_deliver_transport (socketUpper vecTcpSocketsMemory udpMemory) s ss _
    frame packet fictionet_layer_tcp.PROTOCOL d encoded ihl fits due routes4 ip upper

end StackGlue.Poll
