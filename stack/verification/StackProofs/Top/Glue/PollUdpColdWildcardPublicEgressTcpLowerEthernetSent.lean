import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressTcpLowerEthernetFrame
import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressTcpLowerPayload
import StackProofs.Top.Glue.PollTcpSentLinkSending6Fields
import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressEthernetLowerStation

/-! # An Ethernet TCP step that sent

The inverse of native `InterfaceOf.tcp_step` on Ethernet when it answers
`.Sent`: the TCP segment, the IP and Ethernet headers, the buffer the device
lent, the octets of the frame, and the device after it sent them. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open StackEffect.Tx (ipMem linkMem)
open StackGlue (tcpLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

/-- The values one sent Ethernet TCP step computed. -/
structure EthernetTcpValues (D TM B G C O : Type) where
  /-- The SEND that TCP `prepare` answered, and the TCP state it left. -/
  unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)
  prepared : fictionet_layer_tcp.Tcp TM B G C O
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
structure EthernetTcpSent (driver : device.Device D) (tcp : sockets.TcpMemory TM TE B G C O)
    (s s' : iface.InterfaceOf R MB) (ts : time.Instant) (dev dev' : D)
    (set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr)
    (v : EthernetTcpValues D TM B G C O) : Prop where
  prepare : (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).prepare set.tcp.host s.stack.last_now =
    ok (some v.unit, v.prepared)
  ipHeader : fictionet_layer_ip.Host.header_for (ipMem R MB) s.stack.ip.host v.unit.requested =
    ok (.Now v.header)
  payload : v.unit.requested.payload.val = v.unit.len.val
  sendTo : Link.send_to linkMem s.stack.link v.header.requested = ok (.Now v.mac, v.link)
  /-- The payload range: Link's 14 octets, the IP header, then the TCP segment. -/
  headerRange : v.plan.hdr_len.val = 14 + v.header.len.val
  payloadRange : v.plan.total.val = v.plan.hdr_len.val + v.unit.len.val
  minimum : v.plan.frame_len.val = max v.plan.total.val 60
  plan : v.plan = { v.plan with
    mac := v.mac, ip_request := v.unit.requested, link_request := v.header.requested }
  /-- The device may lend more than the frame needs. -/
  transmit : driver.transmit dev ts v.plan.frame_len = ok (some v.buf, v.back)
  room : v.plan.frame_len.val ≤ v.buf.length
  written : EthernetTcpWritten tcp.fictionet_layer_tcpmemoryMemoryInst
    { s.stack with turn := .First, link := v.link } s'.stack v.prepared set'.tcp.host
    v.plan v.buf v.frame v.slices
  send : driver.send (v.back (some v.frame)) = ok dev'
  interface : s' = { s with stack := s'.stack }
  sockets : set' = { set with tcp := { set.tcp with host := set'.tcp.host } }

theorem tcp_step_ethernet_sent_of_run (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (medium : s.stack.link.medium = .Ethernet)
    (step : iface.egress.InterfaceOf.tcp_step false driver tcp udp s ts dev set =
      ok (.Sent, s', dev', set')) :
    ∃ v, EthernetTcpSent driver tcp s s' ts dev dev' set set' v := by
  obtain ⟨unit, header, link, mac, offset, total, prepared, buf, frame, back, ranPrepare, ranHeader, sentTo,
    offsetRun, totalRun, lent, emitted, sendRun, interface, sockets⟩ :=
    tcp_eth_step_sent_operations driver tcp udp step
  have ready : fictionet_layer_ip.Host.header_for (ipMem R MB) s.stack.ip.host unit.requested =
      ok (.Now header) := by
    unfold tx.Stack.tx_ip_header at ranHeader
    obtain ⟨carried, _, ranHeader⟩ := Library.bind_ok_inv ranHeader
    obtain ⟨answer, read, ranHeader⟩ := Library.bind_ok_inv ranHeader
    change fictionet_layer_ip.Host.header_for (ipMem R MB) s.stack.ip.host unit.requested = ok answer at read
    rw [read]
    cases carried with
    | true => exact ranHeader
    | false => cases answer <;> simp [Std.bind_ok] at ranHeader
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
  obtain ⟨slices, written⟩ := emit_tcp_eth_written (plan := plan)
    (by change link.medium = _; rw [link_send_to_only_neighbour_hint sentTo]; exact medium) (by change 14 ≤ offset.val; omega)
    (by change offset.val ≤ total.val; omega) (by rw [minimum]; exact le_max_left _ _) room emitted
  exact ⟨⟨unit, prepared, header, mac, link, plan, buf, rawBack, slices, frame⟩, {
    prepare := ranPrepare, ipHeader := ready, payload := tcp_unit_payload_of_ready ranPrepare ready, sendTo := sentTo
    headerRange := offsetVal, payloadRange := totalVal, minimum, plan := rfl
    transmit, room, written
    send := sendRun
    interface, sockets }⟩

/-- The whole buffer given back to the device: the resolved destination, the
interface's own address, the EtherType, the wrapped IP packet, zeros up to 60
octets, and the rest of the lent buffer as it was. -/
theorem EthernetTcpSent.frame_octets {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O}
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {v : EthernetTcpValues D TM B G C O}
    (sent : EthernetTcpSent driver tcp s s' ts dev dev' set set' v)
    (medium : s.stack.link.medium = .Ethernet) :
    v.frame.val = v.mac.val ++ s.stack.link.address.val ++
      (core.num.U16.to_be_bytes (ethernetKind v.header.requested.next_hop)).val ++
      v.slices.ipWire.val ++
      List.replicate (v.plan.frame_len.val - v.plan.total.val) 0#u8 ++
      v.buf.val.drop v.plan.frame_len.val ∧
    v.frame.length = v.buf.length := by
  have macEq : v.plan.mac = v.mac := by rw [sent.plan]
  have linkEq : v.plan.link_request = v.header.requested := by rw [sent.plan]
  have hint := link_send_to_only_neighbour_hint sent.sendTo
  have sameMedium : v.link.medium = .Ethernet := by rw [hint]; exact medium
  have address : s'.stack.link.address = s.stack.link.address := by
    rw [(link_wrap_resolved_keeps_station sent.written.link).2.2]
    change v.link.address = _
    rw [hint]
  have wrote := sent.written.octets sameMedium (by rw [sent.payloadRange, sent.headerRange]; omega)
  rw [macEq, linkEq, address] at wrote
  refine ⟨by rw [sent.written.out, wrote], ?_⟩
  have sizes := congrArg List.length sent.written.out
  have linkLen : v.slices.linkWire.val.length = _ := sent.written.linkLength
  have room := sent.room
  have least := sent.minimum
  change _ ≤ v.buf.val.length at room
  change v.frame.val.length = v.buf.val.length
  simp only [List.length_append, List.length_replicate, List.length_drop] at sizes
  omega

#print axioms tcp_step_ethernet_sent_of_run
#print axioms EthernetTcpSent.frame_octets

end StackGlue.Poll
