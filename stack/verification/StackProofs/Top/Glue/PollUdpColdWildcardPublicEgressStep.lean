import StackProofs.Top.Glue.PollUdpTurn

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpLayer" mem => Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal mem

/-- Native preparation for a successful bare-IP send reads both actual
headers and fixes the payload range of the returned transmit plan. -/
theorem prepare_udp_ip_emit_of_run {mem : memory.Memory UM U P Rows Addr}
    {start reached : Stack R MB} {before prepared : UdpState} {plan : tx.IpPlan}
    (run : tx.Stack.prepare_udp_ip mem start before = ok (.Emit plan, reached, prepared)) :
    ∃ offer header,
      (UdpLayer mem).prepare before start.last_now = ok (some offer, prepared) ∧
      tx.Stack.tx_ip_header { start with turn := .Second } offer.requested = ok (.Now header) ∧
      header.len + offer.len = ok plan.total ∧ plan.hdr_len = header.len ∧ plan.request = offer.requested ∧
      reached = { start with turn := .Second } := by
  unfold tx.Stack.prepare_udp_ip at run
  obtain ⟨⟨choice, prepared'⟩, prepare, run⟩ := Library.bind_ok_inv run
  cases choice with
  | none => cases Library.ok_inj run
  | some offer =>
    obtain ⟨decision, read, run⟩ := Library.bind_ok_inv run
    cases decision with
    | Later =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
    | Never why =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
    | Now header =>
      obtain ⟨total, size, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      exact ⟨offer, header, prepare, read, size, rfl, rfl, rfl⟩

private theorem native_udp_lent_fits
    {driver : device.Device D} {d : D} {now : time.Instant} {size : Usize}
    {buf : Slice U8} {back : Option (Slice U8) → D}
    (native : iface.egress.lent driver d now size = ok (some buf, back)) : size ≤ buf.len := by
  unfold iface.egress.lent at native
  obtain ⟨⟨slot, _⟩, _, native⟩ := Library.bind_ok_inv native
  simp only [uncurry_apply_pair] at native
  cases slot with
  | none => cases (Library.ok_pair_inj native).1
  | some offered =>
    by_cases room : offered.len ≥ size
    · simp only [room, ↓reduceIte] at native
      have equal := Option.some.inj (Library.ok_pair_inj native).1
      rw [← equal]
      exact room
    · simp only [room, ↓reduceIte] at native
      cases (Library.ok_pair_inj native).1

/-- The exact native device write, including the UDP payload passed to the
actual IP wrapper, on a completed bare-IP UDP send. -/
structure BareUdpStepSent (driver : device.Device D)
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (start final : iface.InterfaceOf R MB) (ts : time.Instant)
    (before after : Socks) (dev dev' : D) : Type where
  offer : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)
  header : layer.Header (fictionet_interface_packets.Frame U32)
  total : Usize
  prepared : UdpState
  prepare : (UdpLayer udp.fictionet_layer_udpmemoryMemoryInst).prepare before.udp.udp start.stack.last_now =
    ok (some offer, prepared)
  headerRead : tx.Stack.tx_ip_header { start.stack with turn := .Second } offer.requested = ok (.Now header)
  size : header.len + offer.len = ok total
  buffer : Slice U8
  back : Option (Slice U8) → D
  loan : iface.egress.lent driver dev ts total = ok (some buffer, back)
  payload : Slice U8
  putPayload : Slice U8 → Slice U8
  sliced : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) buffer
    { start := header.len, «end» := total } = ok (payload, putPayload)
  payloadLen : payload.length = offer.len.val
  udpBytes : Slice U8
  emit : (UdpLayer udp.fictionet_layer_udpmemoryMemoryInst).emit prepared start.stack.last_now payload =
    ok (after.udp.udp, udpBytes)
  packet : Slice U8
  putPacket : Slice U8 → Slice U8
  prefixed : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8)
    (putPayload udpBytes) { «end» := total } = ok (packet, putPacket)
  wire : Slice U8
  wrap : (ipLayer R MB).wrap start.stack.ip start.stack.last_now offer.requested packet =
    ok (final.stack.ip, wire)
  sent : driver.send (back (some (putPacket wire))) = ok dev'
  stack : final.stack = { start.stack with ip := final.stack.ip, turn := .First }

/-- A successful native public UDP step provides its exact send receipt. Its
accepted buffer is large enough, so the native write took the emit branch. -/
theorem bare_udp_step_sent_of_run
    {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {start final : iface.InterfaceOf R MB} {ts : time.Instant} {before after : Socks} {dev dev' : D}
    (run : iface.egress.InterfaceOf.udp_step true driver tcp udp start ts dev before =
      ok (.Sent, final, dev', after)) :
    Nonempty (BareUdpStepSent driver udp start final ts before after dev dev') := by
  unfold iface.egress.InterfaceOf.udp_step at run
  simp only [↓reduceIte] at run
  obtain ⟨⟨decision, reached, prepared⟩, prep, run⟩ := Library.bind_ok_inv run
  cases decision with
  | None | Retry => cases Library.ok_inj run
  | Emit plan =>
    obtain ⟨offer, header, prepare, read, size, hdr, request, rfl⟩ := prepare_udp_ip_emit_of_run prep
    obtain ⟨⟨sent, finalStack, afterSet, afterDev⟩, emit, run⟩ := Library.bind_ok_inv run
    cases sent with
    | false => cases Library.ok_inj run
    | true =>
      cases Library.ok_inj run
      unfold iface.egress.InterfaceOf.send_udp_ip at emit
      obtain ⟨⟨loaned, back⟩, loan, emit⟩ := Library.bind_ok_inv emit
      cases loaned with
      | none => cases Library.ok_inj emit
      | some buffer =>
        obtain ⟨⟨stack', udp', wireBack⟩, wrapped, emit⟩ := Library.bind_ok_inv emit
        obtain ⟨_, sentDev, emit⟩ := Library.bind_ok_inv emit
        cases Library.ok_inj emit
        have room : plan.total ≤ buffer.len := native_udp_lent_fits loan
        have totalLen := Counted.uscalar_add_ok size
        have head : plan.hdr_len ≤ plan.total := by
          rw [hdr]
          change header.len.val ≤ plan.total.val
          omega
        unfold tx.Stack.emit_udp_ip at wrapped
        simp only [head, room, decide_true, Bool.true_and, ↓reduceIte] at wrapped
        obtain ⟨⟨payload, putPayload⟩, sliced, wrapped⟩ := Library.bind_ok_inv wrapped
        obtain ⟨⟨u, udpBytes⟩, emitted, wrapped⟩ := Library.bind_ok_inv wrapped
        obtain ⟨⟨packet, putPacket⟩, prefixed, wrapped⟩ := Library.bind_ok_inv wrapped
        obtain ⟨⟨ip, wire⟩, ipWrap, wrapped⟩ := Library.bind_ok_inv wrapped
        cases Library.ok_inj wrapped
        have payloadLen : payload.length = offer.len.val := by
          have slicedLen := (Counted.len_index_mut_range' sliced).1
          change payload.length + plan.hdr_len.val = plan.total.val at slicedLen
          rw [hdr] at slicedLen
          omega
        exact ⟨⟨offer, header, plan.total, prepared, prepare, read, size, buffer, back, loan,
          payload, putPayload, by simpa only [hdr] using sliced, payloadLen, udpBytes, emitted,
          packet, putPacket, prefixed, wire, by simpa only [request] using ipWrap, sentDev, rfl⟩⟩

#print axioms bare_udp_step_sent_of_run

end StackGlue.Poll
