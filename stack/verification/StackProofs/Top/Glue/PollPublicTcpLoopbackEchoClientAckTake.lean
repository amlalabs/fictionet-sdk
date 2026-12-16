import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoClientAckPredict
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoReceiveTable
import TcpLayer.Effect.Tcp.TakeWithCe
import TcpLayer.Effect.Tcp.TakeWithMtu

/-! # Native TCP take of the server's advancing ACK on the client row

After the server receives the client's six octets, its pure ACK (window 8186)
reaches client row 1 of the two- or three-row loopback table. The native
`Tcp.take_with_mtu` at zero clock advances the client's SND.UNA over the six
octets and empties its send ring, answers `.Row 1`, and writes only the client
row. The written row satisfies the receive fields the server's six-byte reply
needs, and owes nothing. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv TcpLayerTopDataRing

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace StackGlue.Poll

private abbrev tcpRows := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- The native take of the server's pure advancing ACK on client row 1, with
the written row's receive fields for the server's next six-byte data. -/
theorem loopback_echo_client_take_ack_with_reply_fields
    {serverPort clientPort : U16} {clientSeq endSeq serverSeq : U64}
    (server client : LoopbackTcpRow) (extra : Option LoopbackTcpRow)
    (cf : LoopbackEchoClientAckRowFields client clientPort serverPort clientSeq endSeq serverSeq)
    (serverLocal : server.incarnation.ends.local_port = serverPort)
    (portsNe : serverPort ≠ clientPort)
    (listen : ∀ r, extra = some r → r.incarnation.state = .Listen)
    (host : AppVecTcpHost) (rows : host.rows = loopbackTcpRowsOf server client extra)
    (clock : host.clock = 0#u64) (cookie : host.cookie_sent_at = none)
    (bytes : Slice U8) (pos ack : U32)
    (posWire : seq.wire serverSeq = ok pos) (ackWire : seq.wire endSeq = ok ack)
    (wire : LoopbackFinalAckWireFields bytes clientPort serverPort pos ack 8186#u16) :
    ∃ (clientAcked : LoopbackTcpRow) (flows : _),
      Tcp.take_with_mtu vecTcpMemory host (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
          bytes .Taken false 0#u64 host.device_mtu =
        ok (.Row 1#usize, { host with
          rows := loopbackTcpRowsOf server clientAcked extra
          flows := flows }) ∧
      (∀ i, Tcp.find_filed vecTcpMemory host (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
          serverPort clientPort = ok (some i) → flows = host.flows) ∧
      clientAcked.owes = false ∧ 0#u64 < clientAcked.incarnation.timers.wake ∧
      clientAcked.incarnation.send.una = endSeq ∧ clientAcked.incarnation.send.next = endSeq ∧
      clientAcked.incarnation.send.max = endSeq ∧ clientAcked.send_buffer.len = 0#usize ∧
      LoopbackEchoReceiveRowFieldsAt clientAcked clientPort serverPort endSeq serverSeq 8186#u16 ∧
      (LoopbackEchoClientReplyBeforeAck client → LoopbackEchoClientReplyAfterAck clientAcked) := by
  let net : fictionet_proto_tcp.segment.Network :=
    .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address
  obtain ⟨put, selected, putEq⟩ := loopbackTcpRowsOf_row_mut1 server client extra
  rw [← rows] at selected
  obtain ⟨acked, predicted, receive, next, sendLen, _, _, owes, wake, reply⟩ :=
    loopback_echo_client_predict_ack_with_reply_fields client cf host 1#usize put selected bytes pos ack wire
      posWire ackWire
  obtain ⟨n, count⟩ : ∃ n, tcpRows.count host.rows = ok n := by
    rw [rows]; exact ⟨_, loopbackTcpRowsOf_count _ _ _⟩
  have chosen := loopback_echo_find_client host server client extra rows cf.state cf.ends
    serverLocal portsNe
  have distinct : server.incarnation.ends ≠ client.incarnation.ends := by
    intro same
    have ports := congrArg conn.Ends.local_port same
    rw [serverLocal, cf.ends] at ports
    exact portsNe ports
  let written : AppVecTcpHost := { host with rows := put (some acked) }
  obtain ⟨host', filed⟩ := TcpLayerFlow.afterPredicted_ok vecTcpStorageLaws.rows count written
    net serverPort clientPort 1#usize (.Row 1#usize)
  have result := TcpLayerFlow.afterPredicted_flows filed
  refine ⟨acked, host'.flows, ?_, ?_, owes, wake, receive.sendUna, next, receive.sendMax,
    sendLen, receive, reply⟩
  rotate_left
  · intro i found
    have after := filed
    unfold TcpLayerFlow.afterPredicted at after
    rw [found, Std.bind_ok] at after
    rw [← Result.ok_injective after]
  have hSize : Slice.len bytes = 20#usize :=
    UScalar.eq_of_val_eq (by rw [Slice.len_val, wire.size]; rfl)
  have long : fictionet_proto_tcp.segment.FIXED_LEN ≤ Slice.len bytes := by
    rw [hSize]; unfold fictionet_proto_tcp.segment.FIXED_LEN; decide
  have noSyn : arrive.ACK &&& arrive.SYN = 0#u8 := by unfold arrive.ACK arrive.SYN; decide
  have long20 : (20#usize : Usize) ≤ 20#usize := by decide
  have pureAck : arrive.ACK &&&
      (arrive.SYN ||| arrive.RST ||| arrive.FIN ||| arrive.URG ||| arrive.ECE ||| arrive.CWR |||
        arrive.ACK) = arrive.ACK := by
    unfold arrive.ACK arrive.SYN arrive.RST arrive.FIN arrive.URG arrive.ECE arrive.CWR
    decide
  rw [TcpEffect.Tcp.take_with_mtu_no_cookie _ _ _ _ _ _ _ _ long wire.byteFlags noSyn cookie,
    TcpLayerTakeWithCe.take_with_ce_eq,
    TcpLayerFlow.take_by_find_for vecTcpStorageLaws.rows ⟨_, count⟩ net
      (by rw [rows]; exact loopback_echo_one_connection distinct listen net)]
  unfold TcpLayerFlow.takeWith TcpLayerFlow.takeAfterClock
  simp only [loopback_step_clock_zero host clock, Std.bind_ok, lift, hSize, long20, ↓reduceIte,
    wire.ports, wire.sourceShift, wire.source, wire.destination, wire.sequence, wire.acknowledgment,
    wire.flagsWindow, wire.offsetShift, wire.flagsShift, wire.offset, wire.flags, wire.window,
    wire.sum, loopback_echo_header_size, pureAck, Bool.true_or, Bool.and_true, Bool.true_and, decide_true]
  unfold TcpLayerFlow.scanPredicted
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [chosen, Std.bind_ok]
  simp only [predicted, Std.bind_ok, Std.uncurry_apply_pair]
  rw [filed, Std.bind_ok, result]
  simp only [written, putEq]

/-- Project the original native row-1 take. -/
theorem loopback_echo_client_take_ack
    {serverPort clientPort : U16} {clientSeq endSeq serverSeq : U64}
    (server client : LoopbackTcpRow) (extra : Option LoopbackTcpRow)
    (cf : LoopbackEchoClientAckRowFields client clientPort serverPort clientSeq endSeq serverSeq)
    (serverLocal : server.incarnation.ends.local_port = serverPort)
    (portsNe : serverPort ≠ clientPort)
    (listen : ∀ r, extra = some r → r.incarnation.state = .Listen)
    (host : AppVecTcpHost) (rows : host.rows = loopbackTcpRowsOf server client extra)
    (clock : host.clock = 0#u64) (cookie : host.cookie_sent_at = none)
    (bytes : Slice U8) (pos ack : U32)
    (posWire : seq.wire serverSeq = ok pos) (ackWire : seq.wire endSeq = ok ack)
    (wire : LoopbackFinalAckWireFields bytes clientPort serverPort pos ack 8186#u16) :
    ∃ (clientAcked : LoopbackTcpRow) (flows : _),
      Tcp.take_with_mtu vecTcpMemory host (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
          bytes .Taken false 0#u64 host.device_mtu =
        ok (.Row 1#usize, { host with
          rows := loopbackTcpRowsOf server clientAcked extra
          flows := flows }) ∧
      (∀ i, Tcp.find_filed vecTcpMemory host (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
          serverPort clientPort = ok (some i) → flows = host.flows) ∧
      clientAcked.owes = false ∧ 0#u64 < clientAcked.incarnation.timers.wake ∧
      clientAcked.incarnation.send.una = endSeq ∧ clientAcked.incarnation.send.next = endSeq ∧
      clientAcked.incarnation.send.max = endSeq ∧ clientAcked.send_buffer.len = 0#usize ∧
      LoopbackEchoReceiveRowFieldsAt clientAcked clientPort serverPort endSeq serverSeq 8186#u16 := by
  obtain ⟨acked, flows, take, same, owes, wake, una, next, max, empty, receive, _⟩ :=
    loopback_echo_client_take_ack_with_reply_fields server client extra cf serverLocal
      portsNe listen host rows clock cookie bytes pos ack posWire ackWire wire
  exact ⟨acked, flows, take, same, owes, wake, una, next, max, empty, receive⟩

#print axioms loopback_echo_client_take_ack_with_reply_fields

#print axioms loopback_echo_client_take_ack

end StackGlue.Poll
