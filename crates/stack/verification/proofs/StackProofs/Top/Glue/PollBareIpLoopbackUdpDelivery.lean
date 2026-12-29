import StackProofs.Top.Glue.PollBareIpLoopbackIngress
import StackProofs.Top.Glue.PollBareIpLoopbackUdpReceive

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open StackEffect.StorageSliceVec
open StackEffect.Tx (ipMem)
open IpLayerWire FictionetSpec.Ip

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

private abbrev udpMemory := vecUdpSocketsMemory .Off
private abbrev mem := vecUdpMemory .Off

/-- The native bare-IP receive entrance passes the exact validated frame from
IP to UDP and returns the state produced by UDP's queue write. -/
theorem bare_ip_loopback_deliver_udp {im : IpMemory} (s : stackOn! lm im)
    (ss : AppVecSockets) (frame : Slice U8) (packet : Ipv4Datagram)
    (d : fictionet_interface_datagrams.Datagram (Slice U8)) (after : AppVecUdpState)
    (encoded : Ipv4Encodes packet (wire frame.val)) (ihl : packet.header.ihl.toNat = 5)
    (fits : frame.len ≤ s.link.receive_limit) (due : Stack.sync_link_due lm.mem im.mem s = ok s)
    (routes4 : s.ip.host.routes4_len = 0#usize) (routes6 : s.ip.host.routes6_len = 0#usize)
    (ip : v4.arrive (ipMem im) s.ip (Machines.callNow s.last_now) .Unicast frame =
      ok (.Up (.Upward (.Transport 17#u8 d)), s.ip))
    (specific : d.specific = .Destination)
    (udp : fictionet_layer_udp.Udp.take mem ss.udp.udp d = ok (.Done, after)) :
    Stack.deliver_frame_ip lm.mem im.mem (socketUpper vecTcpSocketsMemory udpMemory) s ss frame =
      ok (s, { ss with udp := { ss.udp with udp := after } }) := by
  have upper : sockets.SocketSet.Insts.Fictionet_stackUpper.arrive vecTcpSocketsMemory udpMemory
      ss s.last_now (.Upward (.Transport 17#u8 d)) =
      ok (none, { ss with udp := { ss.udp with udp := after } }) := by
    have tcpOther : (17#u8 : U8) ≠ fictionet_layer_tcp.PROTOCOL := by unfold fictionet_layer_tcp.PROTOCOL; decide
    have udpProtocol : (17#u8 : U8) = fictionet_layer_udp.PROTOCOL := by unfold fictionet_layer_udp.PROTOCOL; rfl
    have keep : ({ d with specific := .Destination } : fictionet_interface_datagrams.Datagram (Slice U8)) = d := by
      rw [← specific]
    have take : fictionet_layer_udp.Udp.take udpMemory.fictionet_layer_udpmemoryMemoryInst ss.udp.udp d =
        ok (.Done, after) := udp
    simp [sockets.SocketSet.Insts.Fictionet_stackUpper.arrive, sockets.upper.SocketSet.arrive_udp,
      fictionet_interface_datagrams.Up.Insts.Fictionet_coreLayerRouted.protocol,
      fictionet_interface_datagrams.upward_protocol,
      tcpOther, ← udpProtocol, specific, keep, take]
  exact bare_ip_loopback_deliver_transport (socketUpper vecTcpSocketsMemory udpMemory) s ss _
    frame packet 17#u8 d encoded ihl fits due routes4 routes6 ip upper

end StackGlue.Poll
