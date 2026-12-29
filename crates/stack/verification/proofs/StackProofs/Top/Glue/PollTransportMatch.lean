import StackProofs.Top.Glue.PollLowerMatch
import StackProofs.Top.Glue.PollTurnOrder
import StackProofs.Top.Glue.BareNetwork
import StackProofs.Effect.Tx.PrepareTcpIp
import StackProofs.Effect.Tx.PrepareTcpEth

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
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState lm im D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint lm im D TM UM TE UE B G C O U P Rows Addr
local notation "SocketState" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst

/-- The four native send bodies all borrow, emit into the grant and send.
The emitter's host writeback changes only the selected socket. -/
def transportSend {Host : Type} (driver : device.Device D) (now : time.Instant)
    (staged : State) (len : Usize)
    (emit : Slice U8 → Result (stackOn! lm im × Host × Slice U8))
    (write : Host → SocketState) : Result (Bool × stackOn! lm im × SocketState × D) := do
  let (loan, back) ← iface.egress.lent driver staged.dev now len
  match loan with
  | none => ok (false, staged.ifaceState.stack, staged.sockets, back none)
  | some buf =>
    let (stack, host, bytes) ← emit buf
    let transmitted ← driver.send (back (some bytes))
    ok (true, stack, write host, transmitted)

/-- A successful device call exposes its grant, emitted bytes and socket write. -/
theorem transport_send_sent_inv {Host : Type}
    {staged : State} {len : Usize} {stack : stackOn! lm im} {sockets : SocketState} {done : D}
    {emit : Slice U8 → Result (stackOn! lm im × Host × Slice U8)} {write : Host → SocketState}
    (sent : transportSend driver now staged len emit write = ok (true, stack, sockets, done)) :
    ∃ grant bytes back host, iface.egress.lent driver staged.dev now len = ok (some grant, back) ∧
      emit grant = ok (stack, host, bytes) ∧ driver.send (back (some bytes)) = ok done ∧
      sockets = write host := by
  unfold transportSend at sent
  obtain ⟨⟨loan, back⟩, lent, sent⟩ := Library.bind_ok_inv sent
  cases loan with
  | none => cases (Library.ok_pair_inj sent).1
  | some grant =>
    obtain ⟨⟨_, host, bytes⟩, emitted, sent⟩ := Library.bind_ok_inv sent
    obtain ⟨_, wire, sent⟩ := Library.bind_ok_inv sent
    simp only [ok.injEq, Prod.mk.injEq] at sent
    obtain ⟨_, rfl, rfl, rfl⟩ := sent
    exact ⟨grant, bytes, back, host, lent, emitted, wire, rfl⟩

/-- A successful bare TCP step supplies its actual transport offer, header,
grant, emitted frame, and device writeback. -/
theorem tcp_ip_step_sent_operations (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : ifaceOn! lm im} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.tcp_step true lm.mem im.mem driver tcp udp s ts dev set =
      ok (.Sent, s', dev', set')) :
    ∃ (unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
      (header : layer.Header (fictionet_interface_packets.Frame U32))
      (total : Usize) (prepared : fictionet_layer_tcp.Tcp TM B G C O)
      (grant frame : Slice U8) (back : Option (Slice U8) → D),
      let staged := { s.stack with turn := layer.Turn.First }
      let plan : tx.IpPlan := ⟨header.len, total, unit.requested⟩
      (fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal
        tcp.fictionet_layer_tcpmemoryMemoryInst).prepare
        set.tcp.host s.stack.last_now = ok (some unit, prepared) ∧
      tx.Stack.tx_ip_header lm.mem im.mem staged unit.requested = ok (.Now header) ∧
      header.len + unit.len = ok total ∧
      iface.egress.lent driver dev ts total = ok (some grant, back) ∧
      tx.Stack.emit_tcp_ip lm.mem im.mem tcp.fictionet_layer_tcpmemoryMemoryInst staged prepared plan grant =
        ok (s'.stack, set'.tcp.host, frame) ∧
      driver.send (back (some frame)) = ok dev' ∧
      s' = { s with stack := s'.stack } ∧
      set' = { set with tcp := { set.tcp with host := set'.tcp.host } } := by
  unfold iface.egress.InterfaceOf.tcp_step at step
  simp only [↓reduceIte] at step
  obtain ⟨⟨offer, staged, prepared⟩, ranPrepare, step⟩ := Library.bind_ok_inv step
  simp only [uncurry_apply_pair] at step
  cases offer with
  | None | Retry => cases (Prod.mk.inj (Library.ok_inj step)).1
  | Emit plan =>
    obtain ⟨⟨sent, _, _, _⟩, sentRun, step⟩ := Library.bind_ok_inv step
    cases sent with
    | false => simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, ok.injEq,
        Prod.mk.injEq] at step; cases step.1
    | true =>
      simp only [uncurry_apply_pair, ↓reduceIte, ok.injEq, Prod.mk.injEq] at step
      obtain ⟨_, rfl, rfl, rfl⟩ := step
      cases StackEffect.Tx.PrepareTcpIp.of_run ranPrepare with
      | @emit _ unit header total tcpOffer fastHeader size =>
        let staged : State := ⟨{ s with stack := { s.stack with turn := .First } }, dev,
          { set with tcp := { set.tcp with host := prepared } }⟩
        let plan : tx.IpPlan := ⟨header.len, total, unit.requested⟩
        obtain ⟨grant, frame, back, host, lent, emitted, wire, written⟩ :=
          transport_send_sent_inv (staged := staged) (len := total)
            (emit := tx.Stack.emit_tcp_ip lm.mem im.mem tcp.fictionet_layer_tcpmemoryMemoryInst
              staged.ifaceState.stack prepared plan)
            (write := fun host => { set with tcp := { set.tcp with host } }) sentRun
        exact ⟨unit, header, total, prepared, grant, frame, back, tcpOffer, fastHeader,
          size, lent, by rw [written]; exact emitted, wire, rfl, by rw [written]⟩

/-- A successful Ethernet TCP step exposes the prepared neighbour, lengths
including the padding minimum, exact device grant and emitted frame. -/
theorem tcp_eth_step_sent_operations (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : ifaceOn! lm im} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.tcp_step false lm.mem im.mem driver tcp udp s ts dev set =
      ok (.Sent, s', dev', set')) :
    ∃ (unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
      (header : layer.Header (fictionet_interface_packets.Frame U32))
      (link : lm.State) (mac : Std.Array U8 6#usize) (offset total : Usize)
      (prepared : fictionet_layer_tcp.Tcp TM B G C O)
      (grant frame : Slice U8) (back : Option (Slice U8) → D),
      let staged := { s.stack with turn := layer.Turn.First, link }
      let plan : tx.EthPlan := ⟨offset, total, if total < MIN_FRAME
        then MIN_FRAME else total, mac, unit.requested, header.requested⟩
      (fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal
        tcp.fictionet_layer_tcpmemoryMemoryInst).prepare
        set.tcp.host s.stack.last_now = ok (some unit, prepared) ∧
      tx.Stack.tx_ip_header lm.mem im.mem { s.stack with turn := .First } unit.requested = ok (.Now header) ∧
      fictionet_layer_link.Link.send_to lm.mem s.stack.link header.requested = ok (.Now mac, link) ∧
      HEADER + header.len = ok offset ∧ offset + unit.len = ok total ∧
      iface.egress.lent driver dev ts plan.frame_len = ok (some grant, back) ∧
      tx.Stack.emit_tcp_eth lm.mem im.mem tcp.fictionet_layer_tcpmemoryMemoryInst staged prepared plan grant =
        ok (s'.stack, set'.tcp.host, frame) ∧
      driver.send (back (some frame)) = ok dev' ∧
      s' = { s with stack := s'.stack } ∧
      set' = { set with tcp := { set.tcp with host := set'.tcp.host } } := by
  unfold iface.egress.InterfaceOf.tcp_step at step
  simp only [Bool.false_eq_true, ↓reduceIte] at step
  obtain ⟨⟨packet, staged, prepared⟩, ranPrepare, step⟩ := Library.bind_ok_inv step
  simp only [uncurry_apply_pair] at step
  cases packet with
  | None | Retry => cases (Prod.mk.inj (Library.ok_inj step)).1
  | Emit plan =>
    obtain ⟨⟨sent, _, _, _⟩, sentRun, step⟩ := Library.bind_ok_inv step
    cases sent with
    | false => simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, ok.injEq,
        Prod.mk.injEq] at step; cases step.1
    | true =>
      simp only [uncurry_apply_pair, ↓reduceIte, ok.injEq, Prod.mk.injEq] at step
      obtain ⟨_, rfl, rfl, rfl⟩ := step
      cases StackEffect.Tx.PrepareTcpEth.of_run ranPrepare with
      | @emit _ unit header mac link offset total tcpOffer ipHeader sentTo headerSize packetSize =>
        let staged : State := ⟨{ s with stack := { s.stack with turn := .First, link } }, dev,
          { set with tcp := { set.tcp with host := prepared } }⟩
        let plan : tx.EthPlan := ⟨offset, total, if total < MIN_FRAME then MIN_FRAME else total,
          mac, unit.requested, header.requested⟩
        obtain ⟨grant, frame, back, host, lent, emitted, wire, written⟩ :=
          transport_send_sent_inv (staged := staged) (len := plan.frame_len)
            (emit := tx.Stack.emit_tcp_eth lm.mem im.mem tcp.fictionet_layer_tcpmemoryMemoryInst
              staged.ifaceState.stack prepared plan)
            (write := fun host => { set with tcp := { set.tcp with host } }) sentRun
        exact ⟨unit, header, link, mac, offset, total, prepared, grant, frame, back, tcpOffer, ipHeader,
          sentTo, headerSize, packetSize, lent, by rw [written]; exact emitted, wire, rfl, by rw [written]⟩

#print axioms tcp_ip_step_sent_operations
#print axioms tcp_eth_step_sent_operations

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
