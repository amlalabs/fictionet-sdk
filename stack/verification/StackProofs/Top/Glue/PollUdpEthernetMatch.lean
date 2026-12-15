import StackProofs.Top.Glue.PollTransportMatch
import StackProofs.Top.Glue.UdpEthernetEmit
import LinkLayer.Effect.WrapResolved
import LinkLayer.Lemmas.StationSend.Lookup

/-! Read an Ethernet UDP emit back into its joined reservation. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_layer_link
open StackDriven.Prepare (ifacePrepare ifaceEmit ipLayer linkTakes)
open StackEffect.Tx (ipMem linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "SocketState" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst

private theorem written_header_length {packet frame : Slice U8}
    {dst src : Std.Array U8 6#usize} {kind : U16}
    (room : 14 ≤ packet.length)
    (run : write_header packet dst src kind = ok frame) :
    frame.length = packet.length := by
  obtain ⟨out, wrote, bytes⟩ := Library.ok_of_spec (LinkStationSend.write_header_spec packet dst src kind room)
  rw [run] at wrote
  cases Library.ok_inj wrote
  have kindLen : (core.num.U16.to_be_bytes kind).val.length = 2 := (core.num.U16.to_be_bytes kind).property
  have dstLen : dst.val.length = 6 := dst.property
  have srcLen : src.val.length = 6 := src.property
  change frame.val.length = packet.val.length
  rw [bytes]
  simp only [List.length_append, List.length_drop, dstLen, srcLen, kindLen]
  exact Nat.add_sub_of_le room

private theorem resolved_frame_length
    {link next : StackDriven.LinkState} {tick : U64}
    {request : fictionet_interface_packets.Frame U32} {mac : Std.Array U8 6#usize}
    {packet frame : Slice U8} (room : 14 ≤ packet.length)
    (run : Link.wrap_resolved linkMem link tick request mac packet = ok (next, frame)) :
    frame.length = packet.length := by
  cases LinkEffect.wrap_resolved_to_run linkMem run with
  | bare => rfl
  | v4 _ _ _ write => exact written_header_length room write
  | v6 _ _ _ _ write => exact written_header_length room write

private theorem padding_of_return {X Y : Type} {input output : Slice U8} {total frameLen : Usize}
    {x : X} {y : Y} (next : X) (host : Y)
    (full : input.len = frameLen)
    (returned : (if total < frameLen then do
      let (suffix, put) ← core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice U8) input { start := total, «end» := frameLen }
      let zeros ← core.slice.Slice.fill core.clone.CloneU8 suffix 0#u8
      ok (next, host, put zeros)
    else ok (next, host, input)) = ok (x, y, output)) :
    (if total < frameLen then do
      let (suffix, put) ← core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeFromUsizeSlice U8) input { start := total }
      let zeros ← core.slice.Slice.fill core.clone.CloneU8 suffix 0#u8
      ok (put zeros)
    else ok input) = ok output := by
  have tail := StackDriven.Prepare.tail_frame input total
  rw [full] at tail
  by_cases padded : total < frameLen
  · rw [ite_eq_left padded, tail] at returned
    rw [ite_eq_left padded]
    obtain ⟨⟨suffix, put⟩, borrow, rest⟩ := Library.bind_ok_inv returned
    obtain ⟨zeros, fill, final⟩ := Library.bind_ok_inv rest
    have same := congrArg (fun result : X × Y × Slice U8 => result.2.2) (Library.ok_inj final)
    rw [borrow, Std.bind_ok, uncurry_apply_pair, fill, Std.bind_ok]
    exact congrArg ok same
  · rw [ite_eq_right padded] at returned ⊢
    have same := congrArg (fun result : X × Y × Slice U8 => result.2.2) (Library.ok_inj returned)
    exact congrArg ok same

/-- Recover the joined emit for the actual native UDP Ethernet return.
Link writes the same resolved destination and the native padding fills
the same suffix, with the IPv6 deadline carried into the returned stack. -/
theorem udp_ethernet_emit_to_joined
    {staged : Point} {plan : tx.EthPlan} {input bytes : Slice U8}
    {stack : Stack R MB} {host : fictionet_layer_udp.Udp UM U P Rows Addr}
    {headerLen least : Usize}
    (related : staged.related)
    (pending : staged.control.transportPending = .Upper plan.hdr_len plan.ip_request plan.total)
    (selected : staged.concrete.ifaceState.stack.turn = .Second)
    (medium : staged.concrete.ifaceState.stack.link.medium = .Ethernet)
    (ipHeader : (ipLayer R MB).header staged.concrete.ifaceState.stack.ip plan.ip_request =
      ok (.Now ⟨headerLen, plan.link_request, least⟩, staged.concrete.ifaceState.stack.ip))
    (linkHeader : linkTakes.LayerInst.header staged.concrete.ifaceState.stack.link plan.link_request =
      ok (.Now ⟨HEADER, (), MIN_FRAME⟩, staged.concrete.ifaceState.stack.link))
    (chosen : Link.destination_for_send linkMem staged.concrete.ifaceState.stack.link plan.link_request.next_hop =
      ok (some plan.mac, staged.concrete.ifaceState.stack.link))
    (wrapLen : ∀ {packet wire ip},
      (ipLayer R MB).wrap staged.concrete.ifaceState.stack.ip staged.concrete.ifaceState.stack.last_now
        plan.ip_request packet = ok (ip, wire) → wire.length = packet.length)
    (roomLink : HEADER ≤ plan.hdr_len) (roomIp : plan.hdr_len ≤ plan.total)
    (frameFits : plan.total ≤ plan.frame_len) (exactLen : input.len = plan.frame_len)
    (returned : tx.Stack.emit_udp_eth Udp staged.concrete.ifaceState.stack
      staged.concrete.sockets.udp.udp plan input = ok (stack, host, bytes)) :
    ∃ joined, ifaceEmit Tcp Udp R MB staged.joined staged.concrete.ifaceState.stack.last_now input =
      ok (joined, bytes) ∧
      Related { staged.concrete.ifaceState with stack }
        { staged.concrete.sockets with udp := { staged.concrete.sockets.udp with udp := host } }
        { staged.control with transportPending := .Nothing } joined := by
  have grantFits : plan.frame_len ≤ input.len := le_of_eq exactLen.symm
  have ran := returned
  unfold tx.Stack.emit_udp_eth at ran
  simp only [roomLink, roomIp, frameFits, grantFits, decide_true, Bool.and_self, ↓reduceIte] at ran
  obtain ⟨⟨payload, putUdp⟩, payloadPart, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨next, udpBytes⟩, emitted, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨ipPacket, putIp⟩, ipPart, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨ip, ipWire⟩, ipWrap, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨packet, putFrame⟩, packetPrefix, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨link, frame⟩, linkWrap, ran⟩ := Library.bind_ok_inv ran
  have prefixLen := (Counted.len_index_mut_range_to packetPrefix).1
  have headerRoom : 14 ≤ packet.length := by
    rw [prefixLen]
    have head : HEADER ≤ plan.total := le_trans roomLink roomIp
    rw [HEADER] at head
    exact head
  have frameLen := (resolved_frame_length headerRoom linkWrap).trans prefixLen
  have fullLen : (putFrame frame).len = plan.frame_len := by
    apply UScalar.eq_of_val_eq
    exact ((Counted.len_index_mut_range_to packetPrefix).2.2 frame).trans
      (((Counted.len_index_mut_range ipPart).2.2 ipWire).trans
        (((Counted.len_index_mut_range payloadPart).2.2 udpBytes).trans
          (congrArg (fun n : Usize => n.val) exactLen)))
  have pad : (if plan.total < plan.frame_len then do
      let (tail, back) ← core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeFromUsizeSlice U8) (putFrame frame) { start := plan.total }
      let zeros ← core.slice.Slice.fill core.clone.CloneU8 tail 0#u8
      ok (back zeros)
    else ok (putFrame frame)) = ok bytes := by
    cases hop : plan.link_request.next_hop <;>
      simp only [hop, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, Stack.sync_link_due] at ran
    · exact padding_of_return { staged.concrete.ifaceState.stack with link, ip, turn := .First }
        next fullLen ran
    · split at ran <;> simp only [Std.bind_ok] at ran
      · exact padding_of_return
          { staged.concrete.ifaceState.stack with link, ip, link_due := link.due, turn := .First } next fullLen ran
      · exact padding_of_return
          { staged.concrete.ifaceState.stack with link, ip, link_due := link.arp_due, turn := .First } next fullLen ran
  have matched := StackGlue.emit_udp_eth_eq Tcp Udp staged.concrete.ifaceState.stack
    staged.concrete.sockets.tcp.host staged.concrete.sockets.udp.udp next
    staged.control.holder staged.control.networkPending plan headerLen least
    input payload udpBytes ipPacket ipWire packet frame bytes putUdp putIp putFrame ip link
    medium selected roomLink roomIp frameFits exactLen.symm payloadPart emitted ipPart
    ipHeader linkHeader chosen ipWrap (wrapLen ipWrap) packetPrefix linkWrap frameLen pad
  dsimp only [] at matched
  cases Library.ok_inj (matched.1.symm.trans returned)
  refine ⟨_, ?_, rfl⟩
  unfold EgressPoint.related at related
  rw [related, joinedView, pending]
  exact matched.2

#print axioms udp_ethernet_emit_to_joined

/-- Match the UDP Ethernet step's actual loan, emit and device writeback
after joining the native and layer preparations. -/
theorem udp_ethernet_ready_step_to_joined
    {start staged : Point} {out : State} {went : iface.Went} {plan : tx.EthPlan}
    {offer : fictionet_core.layer.Header fictionet_interface_frames.Device}
    {headerLen least : Usize}
    (related : start.related) (stagedRelated : staged.related)
    (prepared : ifacePrepare Tcp Udp R MB start.joined start.concrete.ifaceState.stack.last_now =
      ok (some offer, staged.joined))
    (nativePrepare : tx.Stack.prepare_udp_eth Udp start.concrete.ifaceState.stack
      start.concrete.sockets.udp.udp =
      ok (.Emit plan, staged.concrete.ifaceState.stack, staged.concrete.sockets.udp.udp))
    (socketWrite : staged.concrete.sockets = { start.concrete.sockets with
      udp := { start.concrete.sockets.udp with udp := staged.concrete.sockets.udp.udp } })
    (clock : staged.concrete.ifaceState.stack.last_now = start.concrete.ifaceState.stack.last_now)
    (dev : staged.concrete.dev = start.concrete.dev)
    (facade : staged.concrete.ifaceState = { start.concrete.ifaceState with stack := staged.concrete.ifaceState.stack })
    (pending : staged.control.transportPending = .Upper plan.hdr_len plan.ip_request plan.total)
    (length : offer.len = plan.frame_len)
    (selected : staged.concrete.ifaceState.stack.turn = .Second)
    (medium : staged.concrete.ifaceState.stack.link.medium = .Ethernet)
    (ipHeader : (ipLayer R MB).header staged.concrete.ifaceState.stack.ip plan.ip_request =
      ok (.Now ⟨headerLen, plan.link_request, least⟩, staged.concrete.ifaceState.stack.ip))
    (linkHeader : linkTakes.LayerInst.header staged.concrete.ifaceState.stack.link plan.link_request =
      ok (.Now ⟨HEADER, (), MIN_FRAME⟩, staged.concrete.ifaceState.stack.link))
    (chosen : Link.destination_for_send linkMem staged.concrete.ifaceState.stack.link plan.link_request.next_hop =
      ok (some plan.mac, staged.concrete.ifaceState.stack.link))
    (wrapLen : ∀ {packet wire ip},
      (ipLayer R MB).wrap staged.concrete.ifaceState.stack.ip staged.concrete.ifaceState.stack.last_now
        plan.ip_request packet = ok (ip, wire) → wire.length = packet.length)
    (roomLink : HEADER ≤ plan.hdr_len) (roomIp : plan.hdr_len ≤ plan.total)
    (frameFits : plan.total ≤ plan.frame_len)
    (deviceSize : ∀ {buf : Slice U8} {back}, driver.transmit staged.concrete.dev now offer.len =
      ok (some buf, back) → offer.len ≤ buf.len → buf.len = offer.len)
    (returned : iface.egress.InterfaceOf.udp_step false driver tcp udp start.concrete.ifaceState now
      start.concrete.dev start.concrete.sockets = ok (went, out.toTuple)) :
    ∃ control joined frames,
      TurnStepJoined driver tcp udp now start.concrete.ifaceState start.concrete.dev
        start.concrete.sockets start.control start.joined went frames
        out.ifaceState out.dev out.sockets control joined := by
  unfold iface.egress.InterfaceOf.udp_step at returned
  simp only [Bool.false_eq_true, ↓reduceIte, nativePrepare, Std.bind_ok, uncurry_apply_pair] at returned
  obtain ⟨⟨sent, final, sockets, devOut⟩, send, rest⟩ := Library.bind_ok_inv returned
  have nativeSend : transportSend driver now staged.concrete offer.len
      (tx.Stack.emit_udp_eth Udp staged.concrete.ifaceState.stack staged.concrete.sockets.udp.udp plan)
      (fun host => { staged.concrete.sockets with udp := { staged.concrete.sockets.udp with udp := host } }) =
      ok (sent, final, sockets, devOut) := by
    rw [length]
    unfold transportSend
    rw [dev]
    have same := congrArg (fun ss : SocketState =>
      iface.egress.InterfaceOf.send_udp_eth driver tcp udp staged.concrete.ifaceState.stack ss plan now start.concrete.dev)
      socketWrite
    exact same.trans send
  cases out
  dsimp only [EgressState.toTuple] at rest
  cases sent <;> cases Library.ok_inj rest <;>
    refine transport_send_to_joined
      (out := ⟨{ start.concrete.ifaceState with stack := final }, devOut, sockets⟩)
      _ _ related stagedRelated prepared clock dev pending deviceSize ?_ rfl facade nativeSend
  all_goals
    intro buf bytes stack host exactLen emit
    obtain ⟨joined, output, kept⟩ := udp_ethernet_emit_to_joined stagedRelated pending selected medium ipHeader
      linkHeader chosen wrapLen roomLink roomIp frameFits (exactLen.trans length) emit
    have sameIface : ({ staged.concrete.ifaceState with stack } : iface.InterfaceOf R MB) =
        { start.concrete.ifaceState with stack } :=
      congrArg (fun ifaceState : iface.InterfaceOf R MB => { ifaceState with stack }) facade
    exact ⟨{ staged.control with transportPending := .Nothing }, joined, by simpa only [clock] using output,
      sameIface ▸ kept, rfl⟩

#print axioms udp_ethernet_ready_step_to_joined

end StackGlue.Poll
