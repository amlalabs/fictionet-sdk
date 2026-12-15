import StackProofs.Top.Glue.PollLowerMatch
import StackProofs.Top.Glue.PollTurnOrder
import StackProofs.Top.Glue.BareNetwork

/-! Match a prepared transport offer's native device call and its joined emit. -/

open Aeneas Aeneas.Std Result fictionet_stack
open fictionet_core
open fictionet_interface_datagrams (IpSend)
open fictionet_layer_link (HEADER MIN_FRAME)
open StackDriven.Prepare (ifacePrepare ifaceEmit ipLayer networkTakes)
open StackEffect.Tx (linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "SocketState" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst

/-- The four native send bodies all borrow, emit into the grant and send.
The emitter's host writeback changes only the selected socket. -/
def transportSend {Host : Type} (driver : device.Device D) (now : time.Instant)
    (staged : State) (len : Usize)
    (emit : Slice U8 → Result (Stack R MB × Host × Slice U8))
    (write : Host → SocketState) : Result (Bool × Stack R MB × SocketState × D) := do
  let (loan, back) ← iface.egress.lent driver staged.dev now len
  match loan with
  | none => ok (false, staged.ifaceState.stack, staged.sockets, back none)
  | some buf =>
    let (stack, host, bytes) ← emit buf
    let transmitted ← driver.send (back (some bytes))
    ok (true, stack, write host, transmitted)

/-- A successful device call exposes its grant, emitted bytes and socket write. -/
theorem transport_send_sent_inv {Host : Type}
    {staged : State} {len : Usize} {stack : Stack R MB} {sockets : SocketState} {done : D}
    {emit : Slice U8 → Result (Stack R MB × Host × Slice U8)} {write : Host → SocketState}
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
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.tcp_step true driver tcp udp s ts dev set =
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
      tx.Stack.tx_ip_header staged unit.requested = ok (.Now header) ∧
      header.len + unit.len = ok total ∧
      iface.egress.lent driver dev ts total = ok (some grant, back) ∧
      tx.Stack.emit_tcp_ip tcp.fictionet_layer_tcpmemoryMemoryInst staged prepared plan grant =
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
      unfold tx.Stack.prepare_tcp_ip at ranPrepare
      obtain ⟨⟨found, next⟩, tcpOffer, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
      cases found with
      | none => cases (Prod.mk.inj (Library.ok_inj ranPrepare)).1
      | some unit =>
        obtain ⟨answer, fastHeader, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
        cases answer with
        | Later =>
          iterate 2 obtain ⟨_, _, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
          cases (Prod.mk.inj (Library.ok_inj ranPrepare)).1
        | Never _ =>
          obtain ⟨_, _, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
          cases (Prod.mk.inj (Library.ok_inj ranPrepare)).1
        | Now header =>
          obtain ⟨total, size, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
          simp only [ok.injEq, Prod.mk.injEq] at ranPrepare
          obtain ⟨planEq, rfl, rfl⟩ := ranPrepare
          cases planEq
          let staged : State := ⟨{ s with stack := { s.stack with turn := .First } }, dev,
            { set with tcp := { set.tcp with host := next } }⟩
          let plan : tx.IpPlan := ⟨header.len, total, unit.requested⟩
          obtain ⟨grant, frame, back, host, lent, emitted, wire, written⟩ :=
            transport_send_sent_inv (staged := staged) (len := total)
              (emit := tx.Stack.emit_tcp_ip tcp.fictionet_layer_tcpmemoryMemoryInst
                staged.ifaceState.stack next plan)
              (write := fun host => { set with tcp := { set.tcp with host } }) sentRun
          exact ⟨unit, header, total, next, grant, frame, back, tcpOffer, fastHeader,
            size, lent, by rw [written]; exact emitted, wire, rfl, by rw [written]⟩

/-- A successful Ethernet TCP step exposes the prepared neighbour, lengths
including the padding minimum, exact device grant and emitted frame. -/
theorem tcp_eth_step_sent_operations (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.tcp_step false driver tcp udp s ts dev set =
      ok (.Sent, s', dev', set')) :
    ∃ (unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
      (header : layer.Header (fictionet_interface_packets.Frame U32))
      (link : StackDriven.LinkState) (mac : Std.Array U8 6#usize) (offset total : Usize)
      (prepared : fictionet_layer_tcp.Tcp TM B G C O)
      (grant frame : Slice U8) (back : Option (Slice U8) → D),
      let staged := { s.stack with turn := layer.Turn.First, link }
      let plan : tx.EthPlan := ⟨offset, total, if total < MIN_FRAME
        then MIN_FRAME else total, mac, unit.requested, header.requested⟩
      (fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal
        tcp.fictionet_layer_tcpmemoryMemoryInst).prepare
        set.tcp.host s.stack.last_now = ok (some unit, prepared) ∧
      tx.Stack.tx_ip_header { s.stack with turn := .First } unit.requested = ok (.Now header) ∧
      fictionet_layer_link.Link.send_to linkMem s.stack.link header.requested = ok (.Now mac, link) ∧
      HEADER + header.len = ok offset ∧ offset + unit.len = ok total ∧
      iface.egress.lent driver dev ts plan.frame_len = ok (some grant, back) ∧
      tx.Stack.emit_tcp_eth tcp.fictionet_layer_tcpmemoryMemoryInst staged prepared plan grant =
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
      unfold tx.Stack.prepare_tcp_eth at ranPrepare
      obtain ⟨⟨found, next⟩, tcpOffer, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
      cases found with
      | none => cases (Prod.mk.inj (Library.ok_inj ranPrepare)).1
      | some unit =>
        simp only [uncurry_apply_pair] at ranPrepare
        obtain ⟨answer, ipHeader, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
        cases answer with
        | Later =>
          iterate 2 obtain ⟨_, _, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
          cases (Prod.mk.inj (Library.ok_inj ranPrepare)).1
        | Never _ =>
          obtain ⟨_, _, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
          cases (Prod.mk.inj (Library.ok_inj ranPrepare)).1
        | Now header =>
          obtain ⟨⟨sendTo, link⟩, sentTo, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
          cases sendTo with
          | Later =>
            obtain ⟨⟨_, _⟩, _, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
            cases (Prod.mk.inj (Library.ok_inj ranPrepare)).1
          | Never _ =>
            iterate 2 obtain ⟨_, _, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
            cases (Prod.mk.inj (Library.ok_inj ranPrepare)).1
          | Now mac =>
            obtain ⟨offset, headerSize, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
            obtain ⟨total, packetSize, ranPrepare⟩ := Library.bind_ok_inv ranPrepare
            have matched : (plan, staged, prepared) =
                (⟨offset, total, if total < MIN_FRAME
                    then MIN_FRAME else total, mac, unit.requested, header.requested⟩,
                  { s.stack with turn := .First, link }, next) := by
              by_cases padded : total < MIN_FRAME
              · simp only [padded, ↓reduceIte, ok.injEq, Prod.mk.injEq] at ranPrepare ⊢
                exact ⟨tx.TcpEthStep.Emit.inj ranPrepare.1.symm, ranPrepare.2.1.symm, ranPrepare.2.2.symm⟩
              · simp only [padded, ↓reduceIte, ok.injEq, Prod.mk.injEq] at ranPrepare ⊢
                exact ⟨tx.TcpEthStep.Emit.inj ranPrepare.1.symm, ranPrepare.2.1.symm, ranPrepare.2.2.symm⟩
            simp only [Prod.mk.injEq] at matched
            obtain ⟨planEq, stackEq, hostEq⟩ := matched
            subst plan
            subst staged
            subst prepared
            let staged : State := ⟨{ s with stack := { s.stack with turn := .First, link } }, dev,
              { set with tcp := { set.tcp with host := next } }⟩
            let plan : tx.EthPlan := ⟨offset, total, if total < MIN_FRAME then MIN_FRAME else total,
              mac, unit.requested, header.requested⟩
            obtain ⟨grant, frame, back, host, lent, emitted, wire, written⟩ :=
              transport_send_sent_inv (staged := staged) (len := plan.frame_len)
                (emit := tx.Stack.emit_tcp_eth tcp.fictionet_layer_tcpmemoryMemoryInst
                  staged.ifaceState.stack next plan)
                (write := fun host => { set with tcp := { set.tcp with host } }) sentRun
            exact ⟨unit, header, link, mac, offset, total, next, grant, frame, back, tcpOffer, ipHeader,
              sentTo, headerSize, packetSize, lent, by rw [written]; exact emitted, wire, rfl, by rw [written]⟩

#print axioms tcp_ip_step_sent_operations
#print axioms tcp_eth_step_sent_operations

/-- Recover a transport step's complete refusal or send receipt. Refusal
holds the prepared upper reservation and returns the actual device loan,
while a successful grant emits the reserved frame and clears the reservation. -/
theorem transport_send_to_joined {Host : Type}
    {start staged : Point} {out : State}
    {header : fictionet_core.layer.Header fictionet_interface_frames.Device}
    {off total : Usize} {request : IpSend U32 Unit}
    {sent : Bool}
    (emit : Slice U8 → Result (Stack R MB × Host × Slice U8))
    (write : Host → SocketState)
    (related : start.related) (stagedRelated : staged.related)
    (prepared : ifacePrepare Tcp Udp R MB start.joined start.concrete.ifaceState.stack.last_now =
      ok (some header, staged.joined))
    (clock : staged.concrete.ifaceState.stack.last_now = start.concrete.ifaceState.stack.last_now)
    (dev : staged.concrete.dev = start.concrete.dev)
    (pending : staged.control.transportPending = .Upper off request total)
    (deviceSize : ∀ {buf : Slice U8} {back}, driver.transmit staged.concrete.dev now header.len =
      ok (some buf, back) → header.len ≤ buf.len → buf.len = header.len)
    (emitted : ∀ {buf bytes stack host}, buf.len = header.len →
      emit buf = ok (stack, host, bytes) →
      ∃ control joined, ifaceEmit Tcp Udp R MB staged.joined start.concrete.ifaceState.stack.last_now
        buf = ok (joined, bytes) ∧ Related { start.concrete.ifaceState with stack }
          (write host) control joined ∧ control.transportPending = .Nothing)
    (state : out.ifaceState = { start.concrete.ifaceState with stack := out.ifaceState.stack })
    (facade : staged.concrete.ifaceState = { start.concrete.ifaceState with stack := staged.concrete.ifaceState.stack })
    (returned : transportSend driver now staged.concrete header.len emit write =
      ok (sent, out.ifaceState.stack, out.sockets, out.dev)) :
    ∃ control joined frames,
      TurnStepJoined driver tcp udp now start.concrete.ifaceState start.concrete.dev
        start.concrete.sockets start.control start.joined (if sent then .Sent else .Full) frames
        out.ifaceState out.dev out.sockets control joined := by
  cases out
  unfold transportSend at returned
  obtain ⟨⟨loan, back⟩, lent, rest⟩ := Library.bind_ok_inv returned
  cases transmit_receipt_of_lent lent with
  | denied transmit unavailable =>
    have same := Library.ok_inj rest
    simp only [Prod.mk.injEq] at same
    obtain ⟨rfl, sameStack, rfl, rfl⟩ := same
    have sameIface := state.trans (congrArg (fun stack => { start.concrete.ifaceState with stack }) sameStack.symm)
    rw [← facade] at sameIface
    dsimp at sameIface
    rw [sameIface]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [dev] at transmit
    rcases unavailable with rfl | ⟨buf, rfl, short⟩
    · exact ⟨_, _, [], .fullNone related prepared transmit rfl stagedRelated ⟨off, request, total, pending⟩⟩
    · exact ⟨_, _, [], .fullShort related prepared transmit short rfl stagedRelated ⟨off, request, total, pending⟩⟩
  | granted transmit enough =>
    have exactLen := deviceSize transmit enough
    obtain ⟨⟨stack, host, bytes⟩, wrote, rest⟩ := Library.bind_ok_inv rest
    obtain ⟨device, send, rest⟩ := Library.bind_ok_inv rest
    have same := Library.ok_inj rest
    simp only [Prod.mk.injEq] at same
    obtain ⟨rfl, sameStack, rfl, rfl⟩ := same
    obtain ⟨control, joined, emitted, kept, cleared⟩ := emitted exactLen wrote
    rw [dev] at transmit
    have sameIface := state.trans (congrArg (fun stack => { start.concrete.ifaceState with stack }) sameStack.symm)
    rw [sameIface]
    exact ⟨control, joined, _, .sent related prepared stagedRelated clock transmit exactLen emitted send kept cleared⟩

/-- Match a returned bare-IP TCP emit at an exact grant, with IP's
header and wrap read from its live layer relation. -/
theorem tcp_bare_emit_to_joined
    {staged : Point} {plan : tx.IpPlan} {input bytes : Slice U8}
    {stack : Stack R MB} {host : fictionet_layer_tcp.Tcp TM B G C O}
    {header : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)}
    (related : staged.related)
    (pending : staged.control.transportPending = .Upper plan.hdr_len plan.request plan.total)
    (selected : staged.concrete.ifaceState.stack.turn = .First)
    (medium : staged.concrete.ifaceState.stack.link.medium = .Ip)
    (ipHeader : (ipLayer R MB).header staged.concrete.ifaceState.stack.ip plan.request =
      ok (.Now header, staged.concrete.ifaceState.stack.ip))
    (enabled : ¬ LinkEffect.v6DisabledHop staged.concrete.ifaceState.stack.link header.requested.next_hop)
    (fits : ¬ header.requested.bytes > LinkEffect.sendMtu staged.concrete.ifaceState.stack.link header.requested.next_hop)
    (wrapLen : ∀ {packet wire ip}, packet.length = plan.total.val →
      (ipLayer R MB).wrap staged.concrete.ifaceState.stack.ip staged.concrete.ifaceState.stack.last_now
        plan.request packet = ok (ip, wire) → wire.length = packet.length)
    (head : plan.hdr_len ≤ plan.total) (exactLen : input.len = plan.total)
    (returned : tx.Stack.emit_tcp_ip tcp.fictionet_layer_tcpmemoryMemoryInst
      staged.concrete.ifaceState.stack staged.concrete.sockets.tcp.host plan input = ok (stack, host, bytes)) :
    ∃ joined, ifaceEmit Tcp Udp R MB staged.joined staged.concrete.ifaceState.stack.last_now input =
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
    {stack : Stack R MB} {host : fictionet_layer_udp.Udp UM U P Rows Addr}
    {header : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)}
    (related : staged.related)
    (pending : staged.control.transportPending = .Upper plan.hdr_len plan.request plan.total)
    (selected : staged.concrete.ifaceState.stack.turn = .Second)
    (medium : staged.concrete.ifaceState.stack.link.medium = .Ip)
    (ipHeader : (ipLayer R MB).header staged.concrete.ifaceState.stack.ip plan.request =
      ok (.Now header, staged.concrete.ifaceState.stack.ip))
    (enabled : ¬ LinkEffect.v6DisabledHop staged.concrete.ifaceState.stack.link header.requested.next_hop)
    (fits : ¬ header.requested.bytes > LinkEffect.sendMtu staged.concrete.ifaceState.stack.link header.requested.next_hop)
    (wrapLen : ∀ {packet wire ip}, packet.length = plan.total.val →
      (ipLayer R MB).wrap staged.concrete.ifaceState.stack.ip staged.concrete.ifaceState.stack.last_now
        plan.request packet = ok (ip, wire) → wire.length = packet.length)
    (head : plan.hdr_len ≤ plan.total) (exactLen : input.len = plan.total)
    (returned : tx.Stack.emit_udp_ip udp.fictionet_layer_udpmemoryMemoryInst
      staged.concrete.ifaceState.stack staged.concrete.sockets.udp.udp plan input = ok (stack, host, bytes)) :
    ∃ joined, ifaceEmit Tcp Udp R MB staged.joined staged.concrete.ifaceState.stack.last_now input =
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

/-- A bare-IP TCP step with a matched prepared offer yields its
joined denial or emit receipt from the actual device return. -/
theorem tcp_bare_ready_step_to_joined
    {start staged : Point} {nativeStart out : State} {went : iface.Went} {plan : tx.IpPlan}
    {offer : fictionet_core.layer.Header fictionet_interface_frames.Device}
    {header : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)}
    (related : start.related) (stagedRelated : staged.related)
    (prepared : ifacePrepare Tcp Udp R MB start.joined start.concrete.ifaceState.stack.last_now =
      ok (some offer, staged.joined))
    (nativePrepare : tx.Stack.prepare_tcp_ip Tcp nativeStart.ifaceState.stack
      nativeStart.sockets.tcp.host =
      ok (.Emit plan, staged.concrete.ifaceState.stack, staged.concrete.sockets.tcp.host))
    (socketWrite : staged.concrete.sockets = { nativeStart.sockets with
      tcp := { nativeStart.sockets.tcp with host := staged.concrete.sockets.tcp.host } })
    (clock : staged.concrete.ifaceState.stack.last_now = start.concrete.ifaceState.stack.last_now)
    (dev : staged.concrete.dev = start.concrete.dev)
    (sourceDev : nativeStart.dev = start.concrete.dev)
    (sourceIface : nativeStart.ifaceState = { start.concrete.ifaceState with stack := nativeStart.ifaceState.stack })
    (facade : staged.concrete.ifaceState = { start.concrete.ifaceState with stack := staged.concrete.ifaceState.stack })
    (pending : staged.control.transportPending = .Upper plan.hdr_len plan.request plan.total)
    (length : offer.len = plan.total)
    (selected : staged.concrete.ifaceState.stack.turn = .First)
    (medium : staged.concrete.ifaceState.stack.link.medium = .Ip)
    (ipHeader : (ipLayer R MB).header staged.concrete.ifaceState.stack.ip plan.request =
      ok (.Now header, staged.concrete.ifaceState.stack.ip))
    (enabled : ¬ LinkEffect.v6DisabledHop staged.concrete.ifaceState.stack.link header.requested.next_hop)
    (fits : ¬ header.requested.bytes > LinkEffect.sendMtu staged.concrete.ifaceState.stack.link header.requested.next_hop)
    (wrapLen : ∀ {packet wire ip}, packet.length = plan.total.val →
      (ipLayer R MB).wrap staged.concrete.ifaceState.stack.ip staged.concrete.ifaceState.stack.last_now
        plan.request packet = ok (ip, wire) → wire.length = packet.length)
    (head : plan.hdr_len ≤ plan.total)
    (deviceSize : ∀ {buf : Slice U8} {back}, driver.transmit staged.concrete.dev now offer.len =
      ok (some buf, back) → offer.len ≤ buf.len → buf.len = offer.len)
    (returned : iface.egress.InterfaceOf.tcp_step true driver tcp udp nativeStart.ifaceState now
      nativeStart.dev nativeStart.sockets = ok (went, out.toTuple)) :
    ∃ control joined frames,
      TurnStepJoined driver tcp udp now start.concrete.ifaceState start.concrete.dev
        start.concrete.sockets start.control start.joined went frames
        out.ifaceState out.dev out.sockets control joined := by
  unfold iface.egress.InterfaceOf.tcp_step at returned
  simp only [↓reduceIte, nativePrepare, Std.bind_ok, uncurry_apply_pair] at returned
  obtain ⟨⟨sent, final, sockets, devOut⟩, send, rest⟩ := Library.bind_ok_inv returned
  have nativeSend : transportSend driver now staged.concrete offer.len
      (tx.Stack.emit_tcp_ip Tcp staged.concrete.ifaceState.stack staged.concrete.sockets.tcp.host plan)
      (fun host => { staged.concrete.sockets with tcp := { staged.concrete.sockets.tcp with host := host } }) =
      ok (sent, final, sockets, devOut) := by
    rw [length]
    unfold transportSend
    rw [dev, ← sourceDev]
    have same := congrArg (fun ss : SocketState =>
      iface.egress.InterfaceOf.send_tcp_ip driver tcp udp staged.concrete.ifaceState.stack ss plan now nativeStart.dev)
      socketWrite
    exact same.trans send
  cases out
  dsimp only [EgressState.toTuple] at rest
  cases sent <;> cases Library.ok_inj rest <;>
    refine transport_send_to_joined
      (out := ⟨{ nativeStart.ifaceState with stack := final }, devOut, sockets⟩)
      _ _ related stagedRelated prepared clock dev pending deviceSize ?_
      (congrArg (fun state : iface.InterfaceOf R MB => { state with stack := final }) sourceIface)
      facade nativeSend
  all_goals
    intro buf bytes stack host exactLen emit
    obtain ⟨joined, output, kept⟩ := tcp_bare_emit_to_joined stagedRelated pending selected medium ipHeader
      enabled fits wrapLen head (exactLen.trans length) emit
    have sameIface : ({ staged.concrete.ifaceState with stack } : iface.InterfaceOf R MB) =
        { start.concrete.ifaceState with stack } :=
      congrArg (fun ifaceState : iface.InterfaceOf R MB => { ifaceState with stack }) facade
    exact ⟨{ staged.control with transportPending := .Nothing }, joined, by simpa only [clock] using output,
      sameIface ▸ kept, rfl⟩

#print axioms tcp_bare_ready_step_to_joined

/-- A bare-IP UDP step with a matched prepared offer yields its
joined denial or emit receipt from the actual device return. -/
theorem udp_bare_ready_step_to_joined
    {start staged : Point} {nativeStart out : State} {went : iface.Went} {plan : tx.IpPlan}
    {offer : fictionet_core.layer.Header fictionet_interface_frames.Device}
    {header : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)}
    (related : start.related) (stagedRelated : staged.related)
    (prepared : ifacePrepare Tcp Udp R MB start.joined start.concrete.ifaceState.stack.last_now =
      ok (some offer, staged.joined))
    (nativePrepare : tx.Stack.prepare_udp_ip Udp nativeStart.ifaceState.stack
      nativeStart.sockets.udp.udp =
      ok (.Emit plan, staged.concrete.ifaceState.stack, staged.concrete.sockets.udp.udp))
    (socketWrite : staged.concrete.sockets = { nativeStart.sockets with
      udp := { nativeStart.sockets.udp with udp := staged.concrete.sockets.udp.udp } })
    (clock : staged.concrete.ifaceState.stack.last_now = start.concrete.ifaceState.stack.last_now)
    (dev : staged.concrete.dev = start.concrete.dev)
    (sourceDev : nativeStart.dev = start.concrete.dev)
    (sourceIface : nativeStart.ifaceState = { start.concrete.ifaceState with stack := nativeStart.ifaceState.stack })
    (facade : staged.concrete.ifaceState = { start.concrete.ifaceState with stack := staged.concrete.ifaceState.stack })
    (pending : staged.control.transportPending = .Upper plan.hdr_len plan.request plan.total)
    (length : offer.len = plan.total)
    (selected : staged.concrete.ifaceState.stack.turn = .Second)
    (medium : staged.concrete.ifaceState.stack.link.medium = .Ip)
    (ipHeader : (ipLayer R MB).header staged.concrete.ifaceState.stack.ip plan.request =
      ok (.Now header, staged.concrete.ifaceState.stack.ip))
    (enabled : ¬ LinkEffect.v6DisabledHop staged.concrete.ifaceState.stack.link header.requested.next_hop)
    (fits : ¬ header.requested.bytes > LinkEffect.sendMtu staged.concrete.ifaceState.stack.link header.requested.next_hop)
    (wrapLen : ∀ {packet wire ip}, packet.length = plan.total.val →
      (ipLayer R MB).wrap staged.concrete.ifaceState.stack.ip staged.concrete.ifaceState.stack.last_now
        plan.request packet = ok (ip, wire) → wire.length = packet.length)
    (head : plan.hdr_len ≤ plan.total)
    (deviceSize : ∀ {buf : Slice U8} {back}, driver.transmit staged.concrete.dev now offer.len =
      ok (some buf, back) → offer.len ≤ buf.len → buf.len = offer.len)
    (returned : iface.egress.InterfaceOf.udp_step true driver tcp udp nativeStart.ifaceState now
      nativeStart.dev nativeStart.sockets = ok (went, out.toTuple)) :
    ∃ control joined frames,
      TurnStepJoined driver tcp udp now start.concrete.ifaceState start.concrete.dev
        start.concrete.sockets start.control start.joined went frames
        out.ifaceState out.dev out.sockets control joined := by
  unfold iface.egress.InterfaceOf.udp_step at returned
  simp only [↓reduceIte, nativePrepare, Std.bind_ok, uncurry_apply_pair] at returned
  obtain ⟨⟨sent, final, sockets, devOut⟩, send, rest⟩ := Library.bind_ok_inv returned
  have nativeSend : transportSend driver now staged.concrete offer.len
      (tx.Stack.emit_udp_ip Udp staged.concrete.ifaceState.stack staged.concrete.sockets.udp.udp plan)
      (fun host => { staged.concrete.sockets with udp := { staged.concrete.sockets.udp with udp := host } }) =
      ok (sent, final, sockets, devOut) := by
    rw [length]
    unfold transportSend
    rw [dev, ← sourceDev]
    have same := congrArg (fun ss : SocketState =>
      iface.egress.InterfaceOf.send_udp_ip driver tcp udp staged.concrete.ifaceState.stack ss plan now nativeStart.dev)
      socketWrite
    exact same.trans send
  cases out
  dsimp only [EgressState.toTuple] at rest
  cases sent <;> cases Library.ok_inj rest <;>
    refine transport_send_to_joined
      (out := ⟨{ nativeStart.ifaceState with stack := final }, devOut, sockets⟩)
      _ _ related stagedRelated prepared clock dev pending deviceSize ?_
      (congrArg (fun state : iface.InterfaceOf R MB => { state with stack := final }) sourceIface)
      facade nativeSend
  all_goals
    intro buf bytes stack host exactLen emit
    obtain ⟨joined, output, kept⟩ := udp_bare_emit_to_joined stagedRelated pending selected medium ipHeader
      enabled fits wrapLen head (exactLen.trans length) emit
    have sameIface : ({ staged.concrete.ifaceState with stack } : iface.InterfaceOf R MB) =
        { start.concrete.ifaceState with stack } :=
      congrArg (fun ifaceState : iface.InterfaceOf R MB => { ifaceState with stack }) facade
    exact ⟨{ staged.control with transportPending := .Nothing }, joined, by simpa only [clock] using output,
      sameIface ▸ kept, rfl⟩

#print axioms udp_bare_ready_step_to_joined

#print axioms transport_send_to_joined

end StackGlue.Poll
