import IpLayer.Top.HostWrap
import StackProofs.Top.Glue.PollTransportMatch
import StackProofs.Top.Glue.TcpEthernetEmit

/-! Read an Ethernet TCP emit back into its joined reservation. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_layer_link
open _root_.Ip.Calls (IpMemory)
open StackDriven.Prepare (ifaceEmit ipLayer)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Point" => EgressPoint lm im D TM UM TE UE B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst

private theorem ethernet_padding {input : Slice U8} {total frameLen : Usize}
    (fits : total ≤ frameLen) (full : input.len = frameLen) :
    ∃ output, (if total < frameLen then do
        let (tail, back) ← core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeFromUsizeSlice U8) input { start := total }
        let zeros ← core.slice.Slice.fill core.clone.CloneU8 tail 0#u8
        ok (back zeros)
      else ok input) = ok output := by
  by_cases short : total < frameLen
  · have tail := StackDriven.Prepare.tail_frame input total
    rw [full] at tail
    obtain ⟨part, back, sliced, _, _⟩ := Machines.Calls.index_range_mut input total frameLen
      ⟨fits, by rw [← Slice.len_val, full]⟩
    obtain ⟨zeros, fill, _⟩ := Machines.Calls.fill_zero part
    refine ⟨back zeros, ?_⟩
    rw [ite_eq_left short, ← tail, Slice.index_mut_SliceIndexRangeUsizeSliceInst,
      sliced, Std.bind_ok, uncurry_apply_pair, fill, Std.bind_ok]
  · exact ⟨input, ite_eq_right short⟩

/-- Read the actual TCP and IP writes. In IPv4, the native inline
header equals the resolved Link write on the prefix. In IPv6, the
native return supplies the resolved Link write directly. -/
theorem tcp_ethernet_emit_to_joined
    {staged : Point} {plan : tx.EthPlan} {input bytes : Slice U8}
    {stack : stackOn! lm im} {host : fictionet_layer_tcp.Tcp TM B G C O}
    {headerLen least : Usize}
    (related : staged.related) (bare : plan.ip_request.options.len = 0#u8)
    (pending : staged.control.transportPending = .Upper plan.hdr_len plan.ip_request plan.total)
    (selected : staged.control.chosen = .First)
    (medium : staged.concrete.ifaceState.stack.link.medium = .Ethernet)
    (ipHeader : (ipLayer im).header staged.concrete.ifaceState.stack.ip plan.ip_request =
      ok (.Now ⟨headerLen, plan.link_request, least⟩, staged.concrete.ifaceState.stack.ip))
    (linkHeader : lm.takes.LayerInst.header staged.concrete.ifaceState.stack.link plan.link_request =
      ok (.Now ⟨HEADER, (), MIN_FRAME⟩, staged.concrete.ifaceState.stack.link))
    (chosen : Link.destination_for_send lm.mem staged.concrete.ifaceState.stack.link plan.link_request.next_hop =
      ok (some plan.mac, staged.concrete.ifaceState.stack.link))
    (wrapLen : ∀ {packet wire ip}, packet.length + HEADER.val = plan.total.val →
      (ipLayer im).wrap staged.concrete.ifaceState.stack.ip staged.concrete.ifaceState.stack.last_now
        plan.ip_request packet = ok (ip, wire) → wire.length = packet.length)
    (roomLink : HEADER ≤ plan.hdr_len) (roomIp : plan.hdr_len ≤ plan.total)
    (frameFits : plan.total ≤ plan.frame_len) (exactLen : input.len = plan.frame_len)
    (returned : tx.Stack.emit_tcp_eth lm.mem im.mem Tcp staged.concrete.ifaceState.stack
      staged.concrete.sockets.tcp.host plan input = ok (stack, host, bytes)) :
    ∃ joined, ifaceEmit Tcp Udp lm im staged.joined staged.concrete.ifaceState.stack.last_now input =
      ok (joined, bytes) ∧
      Related { staged.concrete.ifaceState with stack }
        { staged.concrete.sockets with tcp := { staged.concrete.sockets.tcp with host := host } }
        { staged.control with turn := .Second, transportPending := .Nothing } joined := by
  have grantFits : plan.frame_len ≤ input.len := le_of_eq exactLen.symm
  obtain ⟨wholeBack, whole, _⟩ := StackDriven.Prepare.entire_frame input input rfl
  rw [exactLen] at whole
  have ran := returned
  unfold tx.Stack.emit_tcp_eth at ran
  simp only [roomLink, roomIp, frameFits, grantFits, decide_true, Bool.and_self, ↓reduceIte,
    whole, Std.bind_ok, uncurry_apply_pair] at ran
  obtain ⟨⟨payload, putTcp⟩, payloadPart, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨next, tcpBytes⟩, emitted, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨ipPacket, putIp⟩, ipPart, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, ipWire⟩, wrote, ran⟩ := Library.bind_ok_inv ran
  have ipWrap := IpLayerTop.wrap_iff.mpr ⟨_, rfl, (IpLayerTop.host_wrap_bare_iff bare).mpr wrote⟩
  have ipWrittenLen : (putIp ipWire).length = plan.frame_len.val :=
    ((Counted.len_index_mut_range ipPart).2.2 ipWire).trans
      (((Counted.len_index_mut_range payloadPart).2.2 tcpBytes).trans
        (congrArg (fun len : Usize => len.val) exactLen))
  obtain ⟨packet, putFrame, packetPrefix, link, frame, linkWrap⟩ :
      ∃ packet putFrame,
        core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8)
          (putIp ipWire) { «end» := plan.total } = ok (packet, putFrame) ∧
        ∃ link frame, Link.wrap_resolved lm.mem staged.concrete.ifaceState.stack.link
          staged.concrete.ifaceState.stack.last_now plan.link_request plan.mac packet = ok (link, frame) := by
    cases hop : plan.link_request.next_hop with
    | V4 address =>
      obtain ⟨packet, putFrame, sliced, _, _⟩ := Machines.Calls.index_to_mut
        (putIp ipWire) plan.total (by rw [ipWrittenLen]; exact frameFits)
      have packetPrefix : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8)
          (putIp ipWire) { «end» := plan.total } = ok (packet, putFrame) := by
        rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, sliced]
      have headerRoom : 14 ≤ packet.length := by
        rw [(Counted.len_index_mut_range_to packetPrefix).1]
        have head : HEADER ≤ plan.total := le_trans roomLink roomIp
        rw [HEADER] at head
        exact head
      obtain ⟨frame, write, _⟩ := Library.ok_of_spec
        (LinkStationSend.write_header_spec packet plan.mac staged.concrete.ifaceState.stack.link.address IPV4 headerRoom)
      refine ⟨packet, putFrame, packetPrefix, staged.concrete.ifaceState.stack.link, frame, LinkEffect.wrap_resolved_of_run lm.mem ?_⟩
      exact .v4 medium hop (by rw [hop]; rfl) write
    | V6 address =>
      obtain ⟨⟨_, _⟩, wrapped, _⟩ := Library.bind_ok_inv ran
      rw [hop] at wrapped
      obtain ⟨⟨packet, putFrame⟩, packetPrefix, wrapped⟩ := Library.bind_ok_inv wrapped
      obtain ⟨⟨link, frame⟩, linkWrap, _⟩ := Library.bind_ok_inv wrapped
      exact ⟨packet, putFrame, packetPrefix, link, frame, linkWrap⟩
  have prefixLen := (Counted.len_index_mut_range_to packetPrefix).1
  have headerRoom : 14 ≤ packet.length := by
    rw [prefixLen]
    have head : HEADER ≤ plan.total := le_trans roomLink roomIp
    rw [HEADER] at head
    exact head
  have frameLen := (resolved_frame_length headerRoom linkWrap).trans prefixLen
  have fullLen : (putFrame frame).len = plan.frame_len :=
    UScalar.eq_of_val_eq (((Counted.len_index_mut_range_to packetPrefix).2.2 frame).trans ipWrittenLen)
  obtain ⟨output, pad⟩ := ethernet_padding frameFits fullLen
  have matched := StackGlue.emit_tcp_eth_eq Tcp Udp staged.concrete.ifaceState.stack
    staged.concrete.sockets.tcp.host next staged.concrete.sockets.udp.udp
    staged.control.turn staged.control.chosen staged.control.holder staged.control.networkPending plan headerLen least
    input payload tcpBytes ipPacket ipWire packet frame output putTcp putIp putFrame _ link
    bare medium selected roomLink roomIp frameFits exactLen.symm payloadPart emitted ipPart
    ipHeader linkHeader chosen ipWrap (wrapLen (Counted.len_index_mut_range ipPart).1 ipWrap) packetPrefix linkWrap frameLen pad
  dsimp only [] at matched
  cases Library.ok_inj (matched.1.symm.trans returned)
  refine ⟨_, ?_, rfl⟩
  unfold EgressPoint.related at related
  rw [related, joinedView, pending]
  exact matched.2

#print axioms tcp_ethernet_emit_to_joined

end StackGlue.Poll
