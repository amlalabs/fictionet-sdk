import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressTcpLowerLength
import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressTcpLowerPayload
import StackProofs.Top.Glue.PollDeviceGrantLengths
import LayerJoin.ChainIngress

/-! # A bare-IP TCP step that sent

The native calls, the slices each layer got, the whole buffer given back to the
device, and the returned interface and sockets. Nothing is asked of the socket
table, the packet or the buffer beyond the run itself. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackDriven.Prepare (ipLayer)
open StackEffect.Tx (ipMem)
open StackGlue (tcpLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

/-- The values one sent bare-IP TCP step computed. -/
structure IpTcpValues (D TM B G C O : Type) where
  /-- The SEND that TCP `prepare` answered, and the TCP state it left. -/
  unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)
  prepared : fictionet_layer_tcp.Tcp TM B G C O
  /-- The IP header chosen for it. -/
  header : layer.Header (fictionet_interface_packets.Frame U32)
  total : Usize
  /-- The buffer the device lent, and the device once it is written back. -/
  buf : Slice U8
  back : Option (Slice U8) → D
  /-- What TCP was given, and what it left there. -/
  body : Slice U8
  wire : Slice U8
  /-- What IP was given, and what it left there. -/
  packet : Slice U8
  ipWire : Slice U8
  /-- The buffer given back. -/
  frame : Slice U8

/-- `v` is what the sent step did from `s`, `dev`, `set` to `s'`, `dev'`, `set'`. -/
structure IpTcpSent (driver : device.Device D) (tcp : sockets.TcpMemory TM TE B G C O)
    (s s' : iface.InterfaceOf R MB) (ts : time.Instant) (dev dev' : D)
    (set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr)
    (v : IpTcpValues D TM B G C O) : Prop where
  prepare : (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).prepare set.tcp.host s.stack.last_now =
    ok (some v.unit, v.prepared)
  ipHeader : fictionet_layer_ip.Host.header_for (ipMem R MB) s.stack.ip.host v.unit.requested =
    ok (.Now v.header)
  payload : v.unit.requested.payload.val = v.unit.len.val
  size : v.total.val = v.header.len.val + v.unit.len.val
  /-- The device may lend more than the packet needs. -/
  transmit : driver.transmit dev ts v.total = ok (some v.buf, v.back)
  room : v.total.val ≤ v.buf.length
  body : v.body.val = (v.buf.val.take v.total.val).drop v.header.len.val
  bodyLength : v.body.length = v.unit.len.val
  emit : (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).emit v.prepared s.stack.last_now v.body =
    ok (set'.tcp.host, v.wire)
  wireLength : v.wire.length = v.unit.len.val
  packet : v.packet.val = v.buf.val.take v.header.len.val ++ v.wire.val
  ip : (ipLayer R MB).wrap s.stack.ip s.stack.last_now v.unit.requested v.packet =
    ok (s'.stack.ip, v.ipWire)
  ipLength : v.ipWire.length = v.total.val
  /-- The IP packet, then the rest of the lent buffer as it was. -/
  frame : v.frame.val = v.ipWire.val ++ v.buf.val.drop v.total.val
  send : driver.send (v.back (some v.frame)) = ok dev'
  interface : s' = { s with stack := { s.stack with ip := s'.stack.ip, turn := .Second } }
  sockets : set' = { set with tcp := { set.tcp with host := set'.tcp.host } }

theorem tcp_step_ip_sent_of_run (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.tcp_step true driver tcp udp s ts dev set =
      ok (.Sent, s', dev', set')) :
    ∃ v, IpTcpSent driver tcp s s' ts dev dev' set set' v := by
  obtain ⟨unit, header, total, prepared, buf, frame, back, ranPrepare, ranHeader, totalRun, lent, emitted,
    ranSend, interface, sockets⟩ := tcp_ip_step_sent_operations driver tcp udp step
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
      back (some frame) = rawBack (some frame) := by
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
  have payload := tcp_unit_payload_of_ready ranPrepare ready
  have whole : total ≤ buf.len := room
  obtain ⟨head₀, put₀, run₀, read₀, write₀⟩ := Machines.Calls.index_to_mut buf total room
  have headVal : head₀.val = buf.val.take total.val := by
    rw [read₀, List.slice, List.drop_zero, Nat.sub_zero]
  have headLen : head₀.length = total.val := by
    change head₀.val.length = _; rw [headVal, List.length_take]; omega
  have headFits : header.len ≤ head₀.len := by
    change header.len.val ≤ head₀.len.val; rw [Slice.len_val, headLen]; omega
  unfold tx.Stack.emit_tcp_ip at emitted
  simp only [whole, ↓reduceIte, Slice.index_mut_SliceIndexRangeToUsizeSliceInst, run₀, bind_ok,
    uncurry_apply_pair, headFits] at emitted
  obtain ⟨⟨body, putBody⟩, opened, afterBody⟩ := Library.bind_ok_inv emitted
  simp only [uncurry_apply_pair] at afterBody
  obtain ⟨⟨next, wire⟩, ranEmit, afterTcp⟩ := Library.bind_ok_inv afterBody
  simp only [uncurry_apply_pair] at afterTcp
  obtain ⟨body₁, put₁, run₁, read₁, write₁⟩ := Machines.Calls.index_range_mut head₀ header.len total
    ⟨by omega, by omega⟩
  rw [Slice.index_mut_SliceIndexRangeUsizeSliceInst, run₁] at opened
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj opened
  have bodyVal : body₁.val = (buf.val.take total.val).drop header.len.val := by
    rw [read₁, headVal, List.slice]
    exact List.take_of_length_le (by rw [List.length_drop, List.length_take]; omega)
  have bodyLength : body₁.length = unit.len.val := by
    change body₁.val.length = _; rw [bodyVal, List.length_drop, List.length_take]; omega
  have wireLength : wire.val.length = unit.len.val := (tcp_emit_length ranEmit).trans bodyLength
  have inner : (put₁ wire).val = buf.val.take header.len.val ++ wire.val := by
    have all : head₀.val.length = total.val := headLen
    rw [write₁, Machines.Calls.setSlice_eq (by omega), wireLength, ← size,
      List.drop_eq_nil_of_le (by omega), List.append_nil, headVal, List.take_take,
      Nat.min_eq_left (by omega)]
  have front : (buf.val.take header.len.val ++ wire.val).length = total.val := by
    simp only [List.length_append, List.length_take]; omega
  have assembled : (put₀ (put₁ wire)).val = buf.val.take header.len.val ++ wire.val ++ buf.val.drop total.val := by
    rw [write₀, inner, Machines.Calls.setSlice_eq (by omega), List.take_zero, List.nil_append,
      Nat.zero_add, front]
  have assembledSize : total.val ≤ (put₀ (put₁ wire)).length := by
    change total.val ≤ (put₀ (put₁ wire)).val.length
    rw [assembled, List.length_append]; omega
  obtain ⟨packet₁, put₂, run₂, read₂, write₂⟩ := Machines.Calls.index_to_mut (put₀ (put₁ wire)) total assembledSize
  rw [run₂, bind_ok, uncurry_apply_pair] at afterTcp
  obtain ⟨⟨ip, ipWire⟩, ranIp, finished⟩ := Library.bind_ok_inv afterTcp
  obtain ⟨stack, finished⟩ := Prod.mk.inj (Library.ok_inj finished)
  obtain ⟨host, rfl⟩ := Prod.mk.inj finished
  have ipAfter : s'.stack.ip = ip := by rw [← stack]
  have packetVal : packet₁.val = buf.val.take header.len.val ++ wire.val := by
    rw [read₂, assembled, List.slice, List.drop_zero, Nat.sub_zero]
    exact List.take_left' front
  have ipLength : ipWire.val.length = total.val :=
    (ip_wrap_length ranIp).trans ((congrArg List.length packetVal).trans front)
  refine ⟨⟨unit, prepared, header, total, buf, rawBack, body₁, wire, packet₁, ipWire, put₂ ipWire⟩, {
    prepare := ranPrepare, ipHeader := ready, payload, size, transmit, room, body := bodyVal, bodyLength
    emit := by rw [← host]; exact ranEmit
    wireLength, packet := packetVal, ip := by rw [ipAfter]; exact ranIp
    ipLength, frame := ?_, send := ranSend, interface := ?_, sockets }⟩
  · rw [write₂, Machines.Calls.setSlice_eq (by
      have : total.val ≤ (put₀ (put₁ wire)).val.length := assembledSize
      omega), List.take_zero, List.nil_append, Nat.zero_add, ipLength, assembled, List.drop_left' front]
  · rw [ipAfter, stack]; exact interface

#print axioms tcp_step_ip_sent_of_run

end StackGlue.Poll
