import StackProofs.Top.Glue.PollBareIpLoopbackIngress
import StackProofs.Top.Glue.PollBareIpLoopbackUdpReceive

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.StorageSliceVec
open StackEffect.Tx (ipMem linkMem)
open IpLayerWire FictionetSpec.Ip

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev udpMemory := vecUdpSocketsMemory .Off
private abbrev mem := vecUdpMemory .Off

/-- The native bare-IP receive entrance passes the exact validated frame from
IP to UDP and returns the state produced by UDP's queue write. -/
theorem bare_ip_loopback_deliver_udp {R MB : Usize} (s : Stack R MB)
    (ss : AppVecSockets) (frame : Slice U8) (packet : Ipv4Datagram)
    (d : fictionet_interface_datagrams.Datagram (Slice U8)) (after : AppVecUdpState)
    (encoded : Ipv4Encodes packet (wire frame.val)) (ihl : packet.header.ihl.toNat = 5)
    (fits : frame.len ≤ s.link.receive_limit) (due : Stack.sync_link_due s = ok s)
    (ip : v4.arrive (ipMem R MB) s.ip (Machines.callNow s.last_now) .Unicast frame =
      ok (.Up (.Upward (.Transport 17#u8 d)), s.ip))
    (specific : d.specific = .Destination)
    (udp : fictionet_layer_udp.Udp.take mem ss.udp.udp d = ok (.Done, after)) :
    Stack.deliver_frame_ip (socketUpper vecTcpSocketsMemory udpMemory) s ss frame =
      ok (s, { ss with udp := { ss.udp with udp := after } }) := by
  have first := bare_ip_loopback_ipv4_first_byte frame packet encoded ihl
  have nonempty : core.slice.Slice.is_empty frame = ok false := by
    cases h : frame.val with
    | nil => simp [Slice.index_usize, Slice.getElem?_Usize_eq, h] at first
    | cons _ _ => simp [core.slice.Slice.is_empty, Slice.length, h]
  have limit : fictionet_layer_link.Link.impl.receive_limit linkMem s.link = ok s.link.receive_limit := rfl
  have version : (69#u8 : U8) >>> 4#i32 = ok 4#u8 := by
    obtain ⟨v, run, value, _⟩ := Library.ok_of_spec
      (U8.ShiftRight_IScalar_spec 69#u8 4#i32 (by decide) (by decide))
    have eq : v = 4#u8 := UScalar.eq_of_val_eq (value.trans (by decide))
    rwa [eq] at run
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
  have ingress : deliver_ip_packet (socketUpper vecTcpSocketsMemory udpMemory) s.ip ss s.last_now
      (.Packet (.Ipv4 frame .Unicast)) = ok (none, s.ip, { ss with udp := { ss.udp with udp := after } }) := by
    simp [deliver_ip_packet,
      Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive,
      Machines.call_time_eq, ip, upper, is_error, answer_ip_refusal]
  simp only [Stack.deliver_frame_ip, nonempty, limit, fits, first, version, ingress, due,
    Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]

end StackGlue.Poll
