import StackProofs.Top.Glue.PollLowerMatch
import StackProofs.Top.Glue.PollTurnOrder
import StackProofs.Top.Glue.BareNetwork
import StackProofs.Top.Glue.PollTcpSentOperationLeaves

/-! Match a prepared transport offer's native device call and its joined emit. -/

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)
open fictionet_core
open fictionet_interface_datagrams (IpSend)
open fictionet_layer_link (HEADER MIN_FRAME)
open StackDriven.Prepare (ifaceEmit ipLayer networkTakes)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : fictionet_core.Time}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState lm im D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint lm im D TM UM TE UE B G C O U P Rows Addr
local notation "SocketState" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst

/-- Match a returned bare-IP TCP emit at an exact grant, with IP's
header and wrap read from its live layer relation. -/
theorem tcp_bare_emit_to_joined
    {staged : Point} {plan : tx.IpPlan} {input bytes : Slice U8}
    {stack : stackOn! lm im} {host : fictionet_layer_tcp.Tcp TM B G C O}
    {header : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)}
    (related : staged.related)
    (pending : staged.control.transportPending = .Upper plan.hdr_len plan.request plan.total)
    (selected : staged.concrete.ifaceState.stack.turn = .First)
    (medium : staged.concrete.ifaceState.stack.link.medium = .Ip)
    (ipHeader : (ipLayer im).header staged.concrete.ifaceState.stack.ip plan.request =
      ok (.Now header, staged.concrete.ifaceState.stack.ip))
    (enabled : ¬ LinkEffect.v6DisabledHop staged.concrete.ifaceState.stack.link header.requested.next_hop)
    (fits : ¬ header.requested.bytes > LinkEffect.sendMtu staged.concrete.ifaceState.stack.link header.requested.next_hop)
    (wrapLen : ∀ {packet wire ip}, packet.length = plan.total.val →
      (ipLayer im).wrap staged.concrete.ifaceState.stack.ip staged.concrete.ifaceState.stack.last_now
        plan.request packet = ok (ip, wire) → wire.length = packet.length)
    (head : plan.hdr_len ≤ plan.total) (exactLen : input.len = plan.total)
    (returned : tx.Stack.emit_tcp_ip lm.mem im.mem tcp.fictionet_layer_tcpmemoryMemoryInst
      staged.concrete.ifaceState.stack staged.concrete.sockets.tcp.host plan input = ok (stack, host, bytes)) :
    ∃ joined, ifaceEmit Tcp Udp lm im staged.joined staged.concrete.ifaceState.stack.last_now input =
      ok (joined, bytes) ∧
      Related { staged.concrete.ifaceState with stack }
        { staged.concrete.sockets with tcp := { staged.concrete.sockets.tcp with host := host } }
        { staged.control with transportPending := .Nothing } joined := by
  have room : plan.total ≤ input.len := le_of_eq exactLen.symm
  have headerFits : plan.hdr_len ≤ input.len := head.trans room
  obtain ⟨wholeBack, whole, _⟩ := StackDriven.Prepare.entire_frame input input rfl
  rw [exactLen] at whole
  unfold tx.Stack.emit_tcp_ip at returned
  simp only [room, ↓reduceIte, whole, Std.bind_ok, uncurry_apply_pair, headerFits] at returned
  obtain ⟨⟨payload, putPayload⟩, part, returned⟩ := Library.bind_ok_inv returned
  obtain ⟨⟨next, body⟩, emitted, returned⟩ := Library.bind_ok_inv returned
  have payloadLen := (Counted.len_index_mut_range part).2.2 body
  obtain ⟨restores, full, wrote⟩ := StackDriven.Prepare.entire_frame input (putPayload body) payloadLen
  rw [exactLen] at full
  have backEq : wholeBack = restores := (Prod.mk.inj (Library.ok_inj (whole.symm.trans full))).2
  have replace : wholeBack (putPayload body) = putPayload body := backEq ▸ wrote
  simp only [uncurry_apply_pair, replace] at returned
  obtain ⟨⟨packet, putPacket⟩, packetPrefix, returned⟩ := Library.bind_ok_inv returned
  obtain ⟨⟨ip, wire⟩, wrapped, returned⟩ := Library.bind_ok_inv returned
  have networkWrap := StackGlue.bare_network_wrap staged.concrete.ifaceState.stack
    staged.control.networkPending plan.request header packet wire ip medium ipHeader enabled fits
    wrapped (wrapLen (Counted.len_index_mut_range_to packetPrefix).1 wrapped)
  have matched := StackGlue.emit_tcp_ip_eq Tcp Udp staged.concrete.ifaceState.stack
    staged.concrete.sockets.tcp.host next staged.concrete.sockets.udp.udp
    staged.control.holder staged.control.networkPending plan input payload body packet
    putPayload putPacket ip selected head exactLen.symm part emitted packetPrefix wire wrapped networkWrap
  cases Library.ok_inj returned
  let j := joinedView
    { staged.concrete.ifaceState with stack := { staged.concrete.ifaceState.stack with ip := ip, turn := .Second } }
    { staged.concrete.sockets with tcp := { staged.concrete.sockets.tcp with host := host } }
    { staged.control with transportPending := .Nothing }
  refine ⟨j, ?_, rfl⟩
  unfold EgressPoint.related at related
  rw [related, joinedView, pending]
  exact matched.2

#print axioms tcp_bare_emit_to_joined

/-- Match a returned bare-IP UDP emit at an exact grant, with IP's
header and wrap read from its live layer relation. -/
theorem udp_bare_emit_to_joined
    {staged : Point} {plan : tx.IpPlan} {input bytes : Slice U8}
    {stack : stackOn! lm im} {host : fictionet_layer_udp.Udp UM U P Rows Addr}
    {header : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)}
    (related : staged.related)
    (pending : staged.control.transportPending = .Upper plan.hdr_len plan.request plan.total)
    (selected : staged.concrete.ifaceState.stack.turn = .Second)
    (medium : staged.concrete.ifaceState.stack.link.medium = .Ip)
    (ipHeader : (ipLayer im).header staged.concrete.ifaceState.stack.ip plan.request =
      ok (.Now header, staged.concrete.ifaceState.stack.ip))
    (enabled : ¬ LinkEffect.v6DisabledHop staged.concrete.ifaceState.stack.link header.requested.next_hop)
    (fits : ¬ header.requested.bytes > LinkEffect.sendMtu staged.concrete.ifaceState.stack.link header.requested.next_hop)
    (wrapLen : ∀ {packet wire ip}, packet.length = plan.total.val →
      (ipLayer im).wrap staged.concrete.ifaceState.stack.ip staged.concrete.ifaceState.stack.last_now
        plan.request packet = ok (ip, wire) → wire.length = packet.length)
    (head : plan.hdr_len ≤ plan.total) (exactLen : input.len = plan.total)
    (returned : tx.Stack.emit_udp_ip lm.mem im.mem udp.fictionet_layer_udpmemoryMemoryInst
      staged.concrete.ifaceState.stack staged.concrete.sockets.udp.udp plan input = ok (stack, host, bytes)) :
    ∃ joined, ifaceEmit Tcp Udp lm im staged.joined staged.concrete.ifaceState.stack.last_now input =
      ok (joined, bytes) ∧
      Related { staged.concrete.ifaceState with stack }
        { staged.concrete.sockets with udp := { staged.concrete.sockets.udp with udp := host } }
        { staged.control with transportPending := .Nothing } joined := by
  have room : plan.total ≤ input.len := le_of_eq exactLen.symm
  unfold tx.Stack.emit_udp_ip at returned
  simp only [head, room, decide_true, Bool.and_self, ↓reduceIte] at returned
  obtain ⟨⟨payload, putPayload⟩, part, returned⟩ := Library.bind_ok_inv returned
  obtain ⟨⟨next, body⟩, emitted, returned⟩ := Library.bind_ok_inv returned
  obtain ⟨⟨packet, putPacket⟩, packetPrefix, returned⟩ := Library.bind_ok_inv returned
  obtain ⟨⟨ip, wire⟩, wrapped, returned⟩ := Library.bind_ok_inv returned
  have networkWrap := StackGlue.bare_network_wrap staged.concrete.ifaceState.stack
    staged.control.networkPending plan.request header packet wire ip medium ipHeader enabled fits
    wrapped (wrapLen (Counted.len_index_mut_range_to packetPrefix).1 wrapped)
  have exactOut : plan.total = (putPacket wire).len := by
    apply UScalar.eq_of_val_eq
    have len := (Counted.len_index_mut_range_to packetPrefix).2.2 wire
    have bodyLen := (Counted.len_index_mut_range part).2.2 body
    exact (congrArg (fun n : Usize => n.val) exactLen.symm).trans (len.trans bodyLen).symm
  have matched := StackGlue.emit_udp_ip_eq Tcp Udp staged.concrete.ifaceState.stack
    staged.concrete.sockets.tcp.host staged.concrete.sockets.udp.udp next
    staged.control.holder staged.control.networkPending plan input payload body packet
    putPayload putPacket ip selected head room part emitted packetPrefix wire wrapped networkWrap exactOut
  cases Library.ok_inj returned
  let j := joinedView
    { staged.concrete.ifaceState with stack := { staged.concrete.ifaceState.stack with ip := ip, turn := .First } }
    { staged.concrete.sockets with udp := { staged.concrete.sockets.udp with udp := host } }
    { staged.control with transportPending := .Nothing }
  refine ⟨j, ?_, rfl⟩
  unfold EgressPoint.related at related
  rw [related, joinedView, pending]
  exact matched.2

#print axioms udp_bare_emit_to_joined

end StackGlue.Poll
