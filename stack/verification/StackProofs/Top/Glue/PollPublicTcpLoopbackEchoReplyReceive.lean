import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoDataReceive
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoReceiveTable
import TcpLayer.Effect.Tcp.TakeWithCe
import TcpLayer.Effect.Tcp.TakeWithMtu

/-! # Native TCP receive of the six echo octets on the client row

After the server echoes the six octets, the native `Tcp.take_with_mtu` at zero
clock consumes the exact 26-octet PSH|ACK the server sends at its SND.NXT,
acknowledging the client's advanced SND.UNA and advertising `window` (8186 on
the reached run), on client row 1 of the two- or three-row loopback table. It
answers `.Row 1` and writes only the client row: RCV.NXT advances by six, the
receive ring holds exactly the six echo octets, the immediate ACK is owed and
the row owes output. The client row is given by its typed post-ACK receive
fields; the server row needs only its local port. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv TcpLayerTopDataRing

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst
private abbrev tcpRows := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- The native TCP receive call on the client row consumes the server's exact
six-byte echo PSH|ACK at the server's SND.NXT, acknowledging the client's
SND.UNA and advertising `window`, and writes only the client row plus the
native flow-table filing; when the table already files the segment's
connection, the flow table is unchanged too. -/
theorem loopback_echo_client_take_reply
    {serverPort clientPort : U16} {serverSeq clientSeq : U64} {window : U16}
    (server client : LoopbackTcpRow) (extra : Option LoopbackTcpRow)
    (rf : LoopbackEchoReceiveRowFieldsAt client clientPort serverPort clientSeq serverSeq window)
    (serverLocal : server.incarnation.ends.local_port = serverPort)
    (portsNe : serverPort ≠ clientPort)
    (listen : ∀ r, extra = some r → r.incarnation.state = .Listen)
    (host : AppVecTcpHost) (rows : host.rows = loopbackTcpRowsOf server client extra)
    (clock : host.clock = 0#u64) (cookie : host.cookie_sent_at = none)
    (bytes : Slice U8) (pos ack : U32)
    (posWire : seq.wire serverSeq = ok pos) (ackWire : seq.wire clientSeq = ok ack)
    (encoded : TcpSegmentRfc.tb bytes.val =
      TcpProtoSpec.WireRoundTrip.encode
        (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
        (loopbackEchoDataSpecWindow serverPort clientPort pos ack window)) :
    ∃ (rx : ring.Ring (alloc.vec.Vec U8)) (next : U64) (wl : U64 × U64) (flows : _),
      next.val = serverSeq.val + 6 ∧
      loopbackEchoWindowLine client.incarnation.send.wl1 client.incarnation.send.wl2
        serverSeq clientSeq = ok wl ∧
      rx.start = 0#usize ∧ rx.len = 6#usize ∧
      ((bufLaw vecTcpStorageLaws).view rx.storage).length = 8192 ∧
      RingWf (bufLaw vecTcpStorageLaws) rx ∧
      ringBytes (bufLaw vecTcpStorageLaws) rx = loopbackEchoPayload.val ∧
      Tcp.take_with_mtu vecTcpMemory host (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
          bytes .Taken false 0#u64 host.device_mtu =
        ok (.Row 1#usize, { host with
          rows := loopbackTcpRowsOf server (loopbackEchoReceivedRowAt client rx next wl window) extra
          flows := flows }) ∧
      (∀ i, Tcp.find_filed vecTcpMemory host (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
          serverPort clientPort = ok (some i) → flows = host.flows) ∧
      ∃ empty : Slice U8, empty.length = 0 ∧
        stream.ready_of bRef bMut eRef eMut (loopbackEchoReceivedRowAt client rx next wl window) =
          ok (loopbackEchoPayload, empty) := by
  let net : fictionet_proto_tcp.segment.Network :=
    .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address
  have est := rf
  obtain ⟨wire⟩ := loopback_echo_data_wire_fields_at serverPort clientPort pos ack window bytes encoded
  obtain ⟨put, selected, putEq⟩ := loopbackTcpRowsOf_row_mut1 server client extra
  rw [← rows] at selected
  obtain ⟨rx, next, wl, nextVal, line, rxStart, rxLen, rxCap, rxWf, rxBytes, predicted⟩ :=
    loopback_echo_predict_data_at client est (by decide) host 1#usize put selected
      bytes pos ack wire posWire ackWire
  obtain ⟨n, count⟩ : ∃ n, tcpRows.count host.rows = ok n := by
    rw [rows]; exact ⟨_, loopbackTcpRowsOf_count _ _ _⟩
  have chosen := loopback_echo_find_client host server client extra rows est.state est.ends
    serverLocal portsNe
  have distinct : server.incarnation.ends ≠ client.incarnation.ends := by
    intro same
    have ports := congrArg conn.Ends.local_port same
    rw [serverLocal, est.ends] at ports
    exact portsNe ports
  let written : AppVecTcpHost :=
    { host with rows := put (some (loopbackEchoReceivedRowAt client rx next wl window)) }
  obtain ⟨host', filed⟩ := TcpLayerFlow.afterPredicted_ok vecTcpStorageLaws.rows count written
    net serverPort clientPort 1#usize (.Row 1#usize)
  have result := TcpLayerFlow.afterPredicted_flows filed
  refine ⟨rx, next, wl, host'.flows, nextVal, line, rxStart, rxLen, rxCap, rxWf, rxBytes, ?_, ?_,
    loopback_echo_ready_of _ rxStart rxLen rxCap rxWf rxBytes⟩
  rotate_left
  · intro i found
    have after := filed
    unfold TcpLayerFlow.afterPredicted at after
    rw [found, Std.bind_ok] at after
    rw [← Result.ok_injective after]
  have size := wire.size
  have hSize : Slice.len bytes = 26#usize :=
    UScalar.eq_of_val_eq (by rw [Slice.len_val, size]; rfl)
  have long : fictionet_proto_tcp.segment.FIXED_LEN ≤ Slice.len bytes := by
    rw [hSize]; unfold fictionet_proto_tcp.segment.FIXED_LEN; decide
  have noSyn : (arrive.ACK ||| arrive.PSH) &&& arrive.SYN = 0#u8 := by
    unfold arrive.ACK arrive.PSH arrive.SYN; decide
  have long20 : (20#usize : Usize) ≤ 26#usize := by decide
  have pureAck : (arrive.ACK ||| arrive.PSH) &&&
      (arrive.SYN ||| arrive.RST ||| arrive.FIN ||| arrive.URG ||| arrive.ECE ||| arrive.CWR |||
        arrive.ACK) = arrive.ACK := by
    unfold arrive.ACK arrive.PSH arrive.SYN arrive.RST arrive.FIN arrive.URG arrive.ECE arrive.CWR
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

#print axioms loopback_echo_client_take_reply

end StackGlue.Poll
