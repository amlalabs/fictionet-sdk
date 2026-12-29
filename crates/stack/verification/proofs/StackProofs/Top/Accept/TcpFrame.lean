import StackProofs.Acceptance.OnMemory
import StackProofs.Lemmas.HeadlineBridges
import StackProofs.Top.Accept.MessagesFrame
import StackProofs.Top.Accept.TcpReads
import StackProofs.Top.Glue.FrameTold

/-! # A frame that brings a TCP segment

`frame_to_tcp`: the delivery of a packet of TCP that Link hands up and the host takes gives its segment to TCP as the packet finds it
(`FrameTold`), and to the TCP sockets nothing else. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip IpLayerHost IpLayerTop
open StackDriven.Prepare (ipTakes)
open StackHeadlineJoin (tcpTakes)
open TcpLayerTopJoin (tcpReadingWithSettle)
open TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open StackGlue StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {s s' : stackOn! p.link p.R p.MB} {set mid set' : p.Sockets} {frame packet : Slice U8}

/-- The sockets give a datagram for TCP to TCP, which refuses none. -/
private theorem socket_gives {now : U64} {dg : fictionet_interface_datagrams.Datagram (Slice U8)} {why}
    (run : (socketUpper p.tcp p.udp).arrive set now (.Upward (.Transport fictionet_layer_tcp.PROTOCOL dg)) =
      ok (why, set')) :
    ∃ a, (tcpTakes p.tcp.fictionet_layer_tcpmemoryMemoryInst).arrive set.tcp.host now
      (.Upward (.Transport fictionet_layer_tcp.PROTOCOL dg)) = ok (a, set'.tcp.host) := by
  change sockets.SocketSet.Insts.Fictionet_stackUpper.arrive p.tcp p.udp set now _ = _ at run
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.arrive sockets.tcp.TcpSockets.mark_input at run
  obtain ⟨_, routed, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj routed
  rw [ite_eq_left rfl, Std.bind_ok] at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨a, host⟩, arrives, run⟩ := Library.bind_ok_inv run
  exact ⟨a, by cases a <;> (cases (Library.ok_pair_inj run).2; exact arrives)⟩

/-- What the stack does with a frame whose datagram IP hands up for TCP. -/
private theorem deliver_gives {link ip} {b : fictionet_interface_packets.ToIp (Slice U8)}
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    (linkUp : p.link.takes.arrive s.link s.last_now { bytes := frame } = ok (.Up b, link))
    (ipUp : (ipTakes p.R p.MB).arrive s.ip s.last_now b =
      ok (.Up (.Upward (.Transport fictionet_layer_tcp.PROTOCOL dg)), ip))
    (first : FrameTold (socketUpper p.tcp p.udp) s frame set mid)
    (run : Stack.deliver_frame p.link.mem (socketUpper p.tcp p.udp) s set frame = ok (s', set')) :
    ∃ a, (tcpTakes p.tcp.fictionet_layer_tcpmemoryMemoryInst).arrive mid.tcp.host s.last_now
      (.Upward (.Transport fictionet_layer_tcp.PROTOCOL dg)) = ok (a, set'.tcp.host) := by
  unfold Stack.deliver_frame at run
  obtain ⟨_, arrives, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj (arrives.symm.trans linkUp)
  obtain ⟨⟨_, _⟩, step, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  cases (Library.ok_pair_inj run).2
  obtain ⟨⟨_, _, _⟩, packet, step⟩ := Library.bind_ok_inv step
  unfold deliver_ip_packet at packet
  replace packet := ((first.of_link linkUp).goes_on _).symm.trans packet
  obtain ⟨_, arrives, packet⟩ := Library.bind_ok_inv packet
  cases Library.ok_inj (arrives.symm.trans ipUp)
  obtain ⟨_, error, packet⟩ := Library.bind_ok_inv packet
  cases Library.ok_inj error
  obtain ⟨⟨_, _⟩, gives, packet⟩ := Library.bind_ok_inv packet
  obtain ⟨_, -, packet⟩ := Library.bind_ok_inv packet
  cases Library.ok_inj packet
  cases Library.ok_inj step
  exact socket_gives gives

/-- A packet of TCP, and what Link padded it with: TCP takes its segment. -/
theorem frame_to_tcp {state : p.State} {m : PublicModel p} (reached : PublicReached p state m)
    (up : LinkHands state.ifaceState.stack frame packet)
    (plain : TakenPacket (netsOf (ipAdmissionView state.ifaceState.stack.ip.host).addresses4) packet.val)
    (tcp : octet packet.val 9 = 6)
    (first : FrameTold (socketUpper p.tcp p.udp) state.ifaceState.stack frame state.sockets mid)
    (run : Stack.deliver_frame p.link.mem (socketUpper p.tcp p.udp) state.ifaceState.stack state.sockets frame = ok (s', set')) :
    ∃ b a, ∃ x : TcpProtoSpec.SegmentIn, (tcpTakes p.tcp.fictionet_layer_tcpmemoryMemoryInst).arrive
        mid.tcp.host state.ifaceState.stack.last_now b = ok (a, set'.tcp.host) ∧
      (∀ mtu, tcpArrivalEvidence mtu b) ∧
      x.bytes = segmentOf (packet.val.take (word packet.val 2)) ∧ x.facts.broadcastDestination = false ∧ x.facts.sourceValid = true ∧
      x.facts.sourceUnspecified = TcpProtoSpec.unspecifiedSource (.v4 (wordAt packet.val 12).bv) ∧
      (∀ done, tcpReadingWithSettle.below done (.record b) =
        .host (.segment (.v4 (wordAt packet.val 12).bv) (.v4 (wordAt packet.val 16).bv) x)) := by
  obtain ⟨_, _, _, _, _, _, atSt⟩ := reached.lower.lower.ip
  rw [atSt.inv.reading.2.2.1] at plain
  obtain ⟨_, linkUp⟩ := up
  obtain ⟨proto, dg, _, ipUp, carries, hands, -⟩ := upper_left atSt plain (by omega) state.ifaceState.stack.last_now
  obtain rfl : proto = fictionet_layer_tcp.PROTOCOL := UScalar.eq_of_val_eq
    (carries.trans (tcp.trans (by simp [fictionet_layer_tcp.PROTOCOL])))
  obtain ⟨a, takes⟩ := deliver_gives linkUp ipUp first run
  obtain ⟨x, bytes, alone, valid, source, reads⟩ := tcp_reads atSt.inv.cfgOk plain hands
  refine ⟨_, a, x, takes, fun _ => ?_, bytes, alone, valid, source, reads _⟩
  change match dg.endpoints with | .V4 _ _ => True | .V6 _ _ => _
  rw [(hands_plain plain hands).2.2.2]
  trivial

#print axioms frame_to_tcp

end StackAccept
