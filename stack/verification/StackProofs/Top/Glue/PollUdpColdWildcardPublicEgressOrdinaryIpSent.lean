import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressStep
import StackProofs.Top.Glue.PollUdpRetainedSourceHead
import StackProofs.Top.Glue.PollDeviceGrantLengths
import LayerJoin.ChainIngress

/-! # A public bare-IP UDP step that sent

The native calls, the slices each layer got, the whole buffer given back to the
device, and the returned interface and sockets. Nothing is asked of the socket
table, the packet or the buffer beyond the run itself. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackDriven.Prepare (ipLayer)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

/-- The values one sent bare-IP UDP step computed. -/
structure IpUdpValues (D UM U P Rows Addr : Type) where
  /-- The SEND that UDP `prepare` answered, and the UDP state it left. -/
  unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)
  prepared : fictionet_layer_udp.Udp UM U P Rows Addr
  /-- The IP header chosen for it. -/
  header : layer.Header (fictionet_interface_packets.Frame U32)
  total : Usize
  /-- The buffer the device lent, and the device once it is written back. -/
  buf : Slice U8
  back : Option (Slice U8) → D
  /-- What UDP was given, and what it left there. -/
  body : Slice U8
  wire : Slice U8
  /-- What IP was given, and what it left there. -/
  packet : Slice U8
  ipWire : Slice U8
  /-- The buffer given back. -/
  frame : Slice U8

/-- `v` is what the sent step did from `s`, `dev`, `set` to `s'`, `dev'`, `set'`. -/
structure IpUdpSent (driver : device.Device D) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (s s' : iface.InterfaceOf R MB) (ts : time.Instant) (dev dev' : D)
    (set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr)
    (v : IpUdpValues D UM U P Rows Addr) : Prop where
  prepare : udpPrepare udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp s.stack.last_now =
    ok (some v.unit, v.prepared)
  ipHeader : fictionet_layer_ip.Host.header_for (ipMem R MB) s.stack.ip.host v.unit.requested =
    ok (.Now v.header)
  size : v.total.val = v.header.len.val + v.unit.len.val
  /-- The device may lend more than the packet needs. -/
  transmit : driver.transmit dev ts v.total = ok (some v.buf, v.back)
  room : v.total.val ≤ v.buf.length
  body : v.body.val = (v.buf.val.take v.total.val).drop v.header.len.val
  bodyLength : v.body.length = v.unit.len.val
  emit : udpEmit udp.fictionet_layer_udpmemoryMemoryInst v.prepared s.stack.last_now v.body =
    ok (set'.udp.udp, v.wire)
  wireLength : v.wire.length = v.unit.len.val
  packet : v.packet.val = v.buf.val.take v.header.len.val ++ v.wire.val
  ip : (ipLayer R MB).wrap s.stack.ip s.stack.last_now v.unit.requested v.packet =
    ok (s'.stack.ip, v.ipWire)
  ipLength : v.ipWire.length = v.total.val
  /-- The IP packet, then the rest of the lent buffer as it was. -/
  frame : v.frame.val = v.ipWire.val ++ v.buf.val.drop v.total.val
  send : driver.send (v.back (some v.frame)) = ok dev'
  interface : s' = { s with stack := { s.stack with ip := s'.stack.ip, turn := .First } }
  sockets : set' = { set with udp := { set.udp with udp := set'.udp.udp } }

/-- The step returns the rest of the interface and of the socket set as it was. -/
private theorem udp_step_ip_sockets {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.udp_step true driver tcp udp s ts dev set =
      ok (.Sent, s', dev', set')) :
    s' = { s with stack := s'.stack } ∧ set' = { set with udp := { set.udp with udp := set'.udp.udp } } := by
  unfold iface.egress.InterfaceOf.udp_step at step
  simp only [↓reduceIte] at step
  obtain ⟨⟨decision, reached, prepared⟩, _, step⟩ := Library.bind_ok_inv step
  cases decision with
  | None | Retry => cases Library.ok_inj step
  | Emit plan =>
    obtain ⟨⟨sent, stack, after, device⟩, emit, step⟩ := Library.bind_ok_inv step
    cases sent with
    | false => cases Library.ok_inj step
    | true =>
      cases Library.ok_inj step
      unfold iface.egress.InterfaceOf.send_udp_ip at emit
      obtain ⟨⟨lent, back⟩, _, emit⟩ := Library.bind_ok_inv emit
      cases lent with
      | none => cases Library.ok_inj emit
      | some buf =>
        obtain ⟨⟨_, _, _⟩, _, emit⟩ := Library.bind_ok_inv emit
        obtain ⟨_, _, emit⟩ := Library.bind_ok_inv emit
        cases Library.ok_inj emit
        exact ⟨rfl, rfl⟩

theorem udp_step_ip_sent_of_run (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.udp_step true driver tcp udp s ts dev set =
      ok (.Sent, s', dev', set')) :
    ∃ v, IpUdpSent driver udp s s' ts dev dev' set set' v := by
  obtain ⟨interface, sockets⟩ := udp_step_ip_sockets step
  obtain ⟨⟨unit, header, total, prepared, ranPrepare, ranHeader, totalRun, buf, back, lent, body, putBody, opened,
    bodyLength, wire, ranEmit, packet, putPacket, prefixed, ipWire, ranIp, ranSend, stack⟩⟩ :=
    bare_udp_step_sent_of_run step
  have size : total.val = header.len.val + unit.len.val := by
    have := UScalar.add_equiv header.len unit.len
    rw [totalRun] at this
    exact this.2.1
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
  obtain ⟨rawBack, transmit, room, sameBack⟩ : ∃ rawBack,
      driver.transmit dev ts total = ok (some buf, rawBack) ∧ total.val ≤ buf.length ∧
      back (some (putPacket ipWire)) = rawBack (some (putPacket ipWire)) := by
    unfold iface.egress.lent at lent
    obtain ⟨⟨raw, rawBack⟩, transmit, lent⟩ := Library.bind_ok_inv lent
    cases raw with
    | none => cases (Library.ok_pair_inj lent).1
    | some big =>
      simp only [uncurry_apply_pair] at lent
      by_cases enough : big.len ≥ total
      · rw [ite_eq_left enough] at lent
        obtain ⟨same, rfl⟩ := Library.ok_pair_inj lent
        cases same
        exact ⟨rawBack, transmit, enough, rfl⟩
      · rw [ite_eq_right enough] at lent
        cases (Library.ok_pair_inj lent).1
  rw [sameBack] at ranSend
  have bufSize : total.val ≤ buf.val.length := room
  have emitted : udpEmit udp.fictionet_layer_udpmemoryMemoryInst prepared s.stack.last_now body =
      ok (set'.udp.udp, wire) := ranEmit
  have wireLength : wire.val.length = unit.len.val := (udp_emit_length emitted).trans bodyLength
  obtain ⟨body₁, put₁, run₁, read₁, write₁⟩ := Machines.Calls.index_range_mut buf header.len total
    ⟨by omega, room⟩
  rw [Slice.index_mut_SliceIndexRangeUsizeSliceInst, run₁] at opened
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj opened
  have assembled : (put₁ wire).val = buf.val.take header.len.val ++ wire.val ++ buf.val.drop total.val := by
    rw [write₁, Machines.Calls.setSlice_eq (by omega), wireLength, ← size]
  have assembledSize : total.val ≤ (put₁ wire).length := by
    change total.val ≤ (put₁ wire).val.length
    rw [assembled]; simp only [List.length_append, List.length_take, List.length_drop]; omega
  have front : (buf.val.take header.len.val ++ wire.val).length = total.val := by
    simp only [List.length_append, List.length_take]; omega
  obtain ⟨packet₁, put₂, run₂, read₂, write₂⟩ := Machines.Calls.index_to_mut (put₁ wire) total assembledSize
  rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, run₂] at prefixed
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj prefixed
  have packetVal : packet₁.val = buf.val.take header.len.val ++ wire.val := by
    rw [read₂, assembled, List.slice, List.drop_zero, Nat.sub_zero]
    exact List.take_left' front
  have ipLength : ipWire.val.length = total.val :=
    (ip_wrap_length ranIp).trans ((congrArg List.length packetVal).trans front)
  refine ⟨⟨unit, prepared, header, total, buf, rawBack, body₁, wire, packet₁, ipWire, put₂ ipWire⟩, {
    prepare := ranPrepare, ipHeader := ready, size, transmit, room, body := ?_, bodyLength, emit := ranEmit
    wireLength, packet := packetVal, ip := ranIp, ipLength, frame := ?_, send := ranSend
    interface := ?_, sockets }⟩
  · rw [read₁, List.slice, List.drop_take]
  · rw [write₂, Machines.Calls.setSlice_eq (by
      have : total.val ≤ (put₁ wire).val.length := assembledSize
      omega), List.take_zero, List.nil_append, Nat.zero_add, ipLength, assembled, List.drop_left' front]
  · rw [← stack]; exact interface

#print axioms udp_step_ip_sent_of_run

end StackGlue.Poll
