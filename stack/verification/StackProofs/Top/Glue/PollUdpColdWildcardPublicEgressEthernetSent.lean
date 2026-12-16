import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressEthernetFrame
import StackProofs.Top.Glue.PollTcpSentLinkSending6Fields
import LinkLayer.Lemmas.Arp.Hint.Header

/-! # A public Ethernet UDP step that sent

The inverse of native `InterfaceOf.udp_step` on Ethernet when it answers
`.Sent`: the UDP packet, the IP and Ethernet headers, the buffer the device
lent, the octets of the frame, and the device after it sent them. Nothing is
asked of the socket table, the packet or the buffer beyond the run itself. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open StackDriven.Prepare (ipLayer)
open StackEffect.Tx (ipMem linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

/-- The values one sent Ethernet UDP step computed. -/
structure EthernetUdpValues (D UM U P Rows Addr : Type) where
  /-- The SEND that UDP `prepare` answered, and the UDP state it left. -/
  unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)
  prepared : fictionet_layer_udp.Udp UM U P Rows Addr
  /-- The IP header chosen for it. -/
  header : layer.Header (fictionet_interface_packets.Frame U32)
  /-- The destination address Link chose, and the Link state that left. -/
  mac : Std.Array U8 6#usize
  link : StackDriven.LinkState
  plan : tx.EthPlan
  /-- The buffer the device lent, and the device once it is written back. -/
  buf : Slice U8
  back : Option (Slice U8) → D
  slices : EthernetUdpSlices
  frame : Slice U8

/-- `v` is what the sent step did from `s`, `dev`, `set` to `s'`, `dev'`, `set'`. -/
structure EthernetUdpSent (driver : device.Device D) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (s s' : iface.InterfaceOf R MB) (ts : time.Instant) (dev dev' : D)
    (set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr)
    (v : EthernetUdpValues D UM U P Rows Addr) : Prop where
  prepare : udpPrepare udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp s.stack.last_now =
    ok (some v.unit, v.prepared)
  ipHeader : fictionet_layer_ip.Host.header_for (ipMem R MB) s.stack.ip.host v.unit.requested =
    ok (.Now v.header)
  sendTo : Link.send_to linkMem s.stack.link v.header.requested = ok (.Now v.mac, v.link)
  /-- The payload range: Link's 14 octets, the IP header, then the UDP datagram. -/
  headerRange : v.plan.hdr_len.val = 14 + v.header.len.val
  payloadRange : v.plan.total.val = v.plan.hdr_len.val + v.unit.len.val
  minimum : v.plan.frame_len.val = max v.plan.total.val 60
  plan : v.plan = { v.plan with
    mac := v.mac, ip_request := v.unit.requested, link_request := v.header.requested }
  /-- The device may lend more than the frame needs. -/
  transmit : driver.transmit dev ts v.plan.frame_len = ok (some v.buf, v.back)
  room : v.plan.frame_len.val ≤ v.buf.length
  written : EthernetUdpWritten udp.fictionet_layer_udpmemoryMemoryInst
    { s.stack with turn := .Second, link := v.link } s'.stack v.prepared set'.udp.udp
    v.plan v.buf v.frame v.slices
  send : driver.send (v.back (some v.frame)) = ok dev'
  interface : s' = { s with stack := s'.stack }
  sockets : set' = { set with udp := { set.udp with udp := set'.udp.udp } }

/-- On Ethernet the address `send_to` answers is the one the next hop's
destination lookup reads, and both leave the same Link state. -/
private theorem destination_of_send_to {link next : StackDriven.LinkState}
    {rq : fictionet_interface_packets.Frame U32} {mac : Std.Array U8 6#usize}
    (medium : link.medium = .Ethernet)
    (sent : Link.send_to linkMem link rq = ok (.Now mac, next)) :
    Link.destination_for_send linkMem link rq.next_hop = ok (some mac, next) := by
  have ready := LinkLayerArp.ethernet_send_to_prepared medium sent
  unfold Link.prepare_header at ready
  obtain ⟨decision, decided, rest⟩ := Library.bind_ok_inv ready
  generalize same : decision = d at decided
  cases LinkEffect.decide_to_run linkMem decided with
  | @answer o run noDest =>
    cases o with
    | Now hd => rw [medium] at noDest; cases noDest hd rfl
    | Later | Never _ => subst same; cases (Library.ok_pair_inj rest).1
  | now run _ slotted =>
    subst same
    unfold Link.destination_for_send
    rw [slotted, bind_ok]
    simp only [LinkEffect.placed, uncurry_apply_pair] at rest ⊢
    split at rest
    · rename_i place
      obtain ⟨kept, remembered, rest⟩ := Library.bind_ok_inv rest
      obtain ⟨answer, rfl⟩ := Library.ok_pair_inj rest
      cases answer
      simp only [place, ↓reduceIte, remembered, bind_ok]
    · rename_i place
      obtain ⟨answer, rfl⟩ := Library.ok_pair_inj rest
      cases answer
      simp only [place, Bool.false_eq_true, ↓reduceIte]

theorem udp_step_ethernet_sent_of_run (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.udp_step false driver tcp udp s ts dev set =
      ok (.Sent, s', dev', set')) :
    ∃ v, EthernetUdpSent driver udp s s' ts dev dev' set set' v := by
  obtain ⟨unit, header, link, mac, offset, total, prepared, buf, frame, back, ranPrepare, ranHeader, sentTo,
    offsetRun, totalRun, lent, emitted, sendRun, interface, sockets⟩ :=
    udp_eth_step_sent_operations driver tcp udp step
  have ready : fictionet_layer_ip.Host.header_for (ipMem R MB) s.stack.ip.host unit.requested =
      ok (.Now header) := by
    change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
      (ipMem R MB) s.stack.ip unit.requested = _ at ranHeader
    unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
      at ranHeader
    obtain ⟨answer, chosen, ranHeader⟩ := Library.bind_ok_inv ranHeader
    rw [← (Library.ok_pair_inj ranHeader).1]
    exact chosen
  have fourteen : HEADER.val = 14 := by simp [HEADER]
  have sixty : MIN_FRAME.val = 60 := by simp [MIN_FRAME]
  have sum {x y z : Usize} (run : x + y = ok z) : z.val = x.val + y.val := by
    have := UScalar.add_equiv x y
    rw [run] at this
    exact this.2.1
  have offsetVal : offset.val = 14 + header.len.val := by rw [sum offsetRun, fourteen]
  have totalVal : total.val = offset.val + unit.len.val := sum totalRun
  let plan : tx.EthPlan := ⟨offset, total, if total < MIN_FRAME then MIN_FRAME else total, mac,
    unit.requested, header.requested⟩
  have minimum : plan.frame_len.val = max total.val 60 := by
    change (if total < MIN_FRAME then MIN_FRAME else total : Usize).val = _
    split
    · rename_i short
      have : total.val < MIN_FRAME.val := short
      omega
    · rename_i long
      have : ¬ total.val < MIN_FRAME.val := long
      omega
  obtain ⟨rawBack, transmit, room, sameBack⟩ : ∃ rawBack,
      driver.transmit dev ts plan.frame_len = ok (some buf, rawBack) ∧ plan.frame_len.val ≤ buf.length ∧
      back (some frame) = rawBack (some frame) := by
    unfold iface.egress.lent at lent
    obtain ⟨⟨raw, rawBack⟩, transmit, lent⟩ := Library.bind_ok_inv lent
    cases raw with
    | none => cases (Library.ok_pair_inj lent).1
    | some big =>
      simp only [uncurry_apply_pair] at lent
      by_cases enough : big.len ≥ plan.frame_len
      · rw [ite_eq_left enough] at lent
        obtain ⟨same, rfl⟩ := Library.ok_pair_inj lent
        cases same
        exact ⟨rawBack, transmit, enough, rfl⟩
      · rw [ite_eq_right enough] at lent
        cases (Library.ok_pair_inj lent).1
  rw [sameBack] at sendRun
  obtain ⟨slices, written⟩ := emit_udp_eth_written (plan := plan) (by change 14 ≤ offset.val; omega)
    (by change offset.val ≤ total.val; omega) (by rw [minimum]; exact le_max_left _ _) room emitted
  exact ⟨⟨unit, prepared, header, mac, link, plan, buf, rawBack, slices, frame⟩, {
    prepare := ranPrepare, ipHeader := ready, sendTo := sentTo
    headerRange := offsetVal, payloadRange := totalVal, minimum, plan := rfl
    transmit, room, written
    send := sendRun
    interface, sockets }⟩

/-- The whole buffer given back to the device: the Ethernet header, the wrapped
IP packet, zeros up to 60 octets, and the rest of the lent buffer as it was.
The destination address is the one Link resolved for the IP header's next hop. -/
theorem EthernetUdpSent.frame_octets {driver : device.Device D}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {v : EthernetUdpValues D UM U P Rows Addr}
    (sent : EthernetUdpSent driver udp s s' ts dev dev' set set' v)
    (medium : s.stack.link.medium = .Ethernet) :
    Link.destination_for_send linkMem s.stack.link v.header.requested.next_hop =
      ok (some v.mac, v.link) ∧
    v.frame.val = v.mac.val ++ s'.stack.link.address.val ++
      (core.num.U16.to_be_bytes (ethernetKind v.header.requested.next_hop)).val ++
      v.slices.ipWire.val ++
      List.replicate (v.plan.frame_len.val - v.plan.total.val) 0#u8 ++
      v.buf.val.drop v.plan.frame_len.val ∧
    v.frame.length = v.buf.length ∧
    v.slices.body.length = v.unit.len.val ∧
    (∀ a, v.header.requested.next_hop = .V4 a → s'.stack.link = v.link) := by
  have macEq : v.plan.mac = v.mac := by rw [sent.plan]
  have linkEq : v.plan.link_request = v.header.requested := by rw [sent.plan]
  have sameMedium : v.link.medium = .Ethernet := by
    rw [link_send_to_only_neighbour_hint sent.sendTo]; exact medium
  obtain ⟨wrote, keeps⟩ := sent.written.octets sameMedium (by rw [sent.payloadRange, sent.headerRange]; omega)
  rw [macEq, linkEq] at wrote
  rw [linkEq] at keeps
  have whole := sent.written.out
  rw [wrote] at whole
  refine ⟨?_, whole, ?_, ?_, keeps⟩
  · exact destination_of_send_to medium sent.sendTo
  · have sizes := congrArg List.length sent.written.out
    have linkLen : v.slices.linkWire.val.length = _ := sent.written.linkLength
    have room := sent.room
    have least := sent.minimum
    change _ ≤ v.buf.val.length at room
    change v.frame.val.length = v.buf.val.length
    simp only [List.length_append, List.length_replicate, List.length_drop] at sizes
    omega
  · rw [sent.written.bodyLength, sent.payloadRange]; omega

#print axioms udp_step_ethernet_sent_of_run
#print axioms EthernetUdpSent.frame_octets

end StackGlue.Poll
