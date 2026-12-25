import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangePureAckSent
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeSynAckRx

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst
private abbrev tcpRows := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

private abbrev loopbackNet : fictionet_proto_tcp.segment.Network :=
  .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address

private theorem loopback_established_ack_window {row : LoopbackTcpRow}
    {serverPort clientPort : U16} {cliIss cliNext srvIss srvNext srvEdge : U64}
    (fields : LoopbackClientEstabFields row serverPort clientPort cliIss cliNext srvIss srvNext srvEdge)
    (edge : srvEdge.val = srvNext.val + 8192) :
    output.Conn.window_field bRef bMut eRef eMut row arrive.ACK = ok 8192#u16 := by
  have kept : conn.Conn.receive_window bRef bMut eRef eMut row = ok 8192#u64 := by
    rw [conn.Conn.receive_window_eq, TcpEffect.sub0_eq, fields.recvNext, fields.recvEdge]
    congr 1
    apply UScalar.eq_of_val_eq
    rw [Library.u64_saturating_sub_val, edge]
    change srvNext.val + 8192 - srvNext.val = 8192
    omega
  have room : conn.Conn.room bRef bMut eRef eMut row = ok 8192#u64 := by
    have read : bRef.as_ref row.recv_buffer.storage = ok row.recv_buffer.storage.slice := rfl
    have roomLen : row.recv_buffer.storage.slice.len = 8192#usize := by
      apply UScalar.eq_of_val_eq
      rw [Slice.len_val, fields.recvBufStorage]
      exact loopback_tcp_buf_len
    have readRoom : ring.Ring.room bRef bMut row.recv_buffer = ok 8192#usize := by
      unfold ring.Ring.room
      rw [read, Std.bind_ok, roomLen, fields.recvBufLen]
      obtain ⟨n, run, value⟩ := TableProofs.ok_of_spec
        (Usize.sub_spec (x := 8192#usize) (y := 0#usize) (by decide))
      have same : n = 8192#usize := UScalar.eq_of_val_eq (by simpa using value)
      simpa only [same] using run
    rw [conn.Conn.room_eq, readRoom, Std.bind_ok]
    congr 1
    exact UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; decide)
  have offered : conn.Conn.window_offered bRef bMut eRef eMut row = ok 8192#u64 := by
    rw [conn.Conn.window_offered_eq, kept, Std.bind_ok, room, Std.bind_ok]
    simp
  have shifted : (8192#u64 : U64) >>> row.incarnation.agreed.receive_shift = ok 8192#u64 := by
    rw [fields.receiveShift]
    obtain ⟨v, run, value, _⟩ := TableProofs.ok_of_spec
      (U64.ShiftRight_spec 8192#u64 0#u8 (by decide))
    rw [show v = 8192#u64 from UScalar.eq_of_val_eq (by rw [value]; decide)] at run
    exact run
  have clamped : seq.min64 8192#u64 65535#u64 = ok 8192#u64 := by
    obtain ⟨v, run, value⟩ := TcpEffect.min64_exists 8192#u64 65535#u64
    rw [show v = 8192#u64 from UScalar.eq_of_val_eq (by rw [value]; decide)] at run
    exact run
  have noSyn : (arrive.ACK &&& arrive.SYN) = 0#u8 := by rw [arrive.ACK_eq, arrive.SYN_eq]; decide
  exact (TcpEffect.window_field_effect bRef bMut eRef eMut row arrive.ACK 8192#u16).mpr
    (.scaled noSyn offered shifted clamped)

variable {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
  {id : U32} {tcpKey udpKey : Array U8 32#usize}
  {f : BareIpLoopbackTcpPairFixture sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
  {serverPort clientPort : U16} {hPortsNe : serverPort ≠ clientPort}
  {opened : BareIpLoopbackTcpOpenedState f serverPort clientPort}
  {p1 : BareIpLoopbackPoll1SynOutcome opened}

/-- Preserve the received client's checked fields and the exact built
window with its native ACK plan and write. -/
theorem bare_ip_loopback_client_pure_ack_with_fields
    (p2 : BareIpLoopbackPoll2SynAckOutcome hPortsNe p1)
    (bytes out : Slice U8) (payload : bytes.val = p2.synAckFrame.val.drop 20)
    (outLength : out.length = 20) :
    ∃ (host : AppVecTcpHost) (client : LoopbackTcpRow) (built : output.Built)
      (written : Slice U8) (seg : TcpProtoSpec.Segment),
      Tcp.take_with_mtu vecTcpMemory p2.ss2.tcp.host loopbackNet bytes .Taken false
        0#u64 1500#u32 = ok (.Row 1#usize, host) ∧
      tcpRows.row host.rows 1#usize = ok (some client) ∧
      tcpRows.row host.rows 0#usize = ok (some p2.synAckTx.serverAfter) ∧
      output.Conn.plan bRef bMut eRef eMut client = ok (.Segment (TcpEffect.ackPlan client)) ∧
      output.Conn.build bRef bMut eRef eMut client (TcpEffect.ackPlan client) = ok (some built) ∧
      output.Conn.write bRef bMut eRef eMut client built out = ok (true, written) ∧
      written.length = 20 ∧ TcpProtoSpec.decode (TcpSegmentRfc.netOf loopbackNet)
        (TcpSegmentRfc.tb written.val) = .ok seg ∧
      seg.header.seq = UInt32.ofNat p1.synTx.next64.val ∧
      seg.header.ack = UInt32.ofNat p2.synAckTx.srvNext64.val ∧
      seg.header.flags.ack = true ∧ seg.header.flags.syn = false ∧
      seg.header.flags.fin = false ∧ seg.data = [] ∧ built.window = 8192#u16 ∧
      ∃ recvEdge : U64, recvEdge.val = p2.synAckTx.srvNext64.val + 8192 ∧
        LoopbackClientEstabFields client serverPort clientPort p1.synTx.iss64 p1.synTx.next64
          p2.synAckTx.srvIss64 p2.synAckTx.srvNext64 recvEdge := by
  have receivedLen : bytes.length = 32 := by
    change bytes.val.length = 32
    rw [payload, List.length_drop]
    exact congrArg (fun n : Nat => n - 20) p2.frameLen
  have receivedBytes : TcpSegmentRfc.tb bytes.val =
      TcpProtoSpec.WireRoundTrip.encode (TcpSegmentRfc.netOf loopbackNet)
        (loopbackSynAckSpec serverPort clientPort p2.synAckTx.srvIss32 p2.synAckTx.cliAck32) := by
    rw [payload, ipv4_encodes_drop20_eq_payload p2.synAckFrame p2.ipDatagram
      p2.ipv4Encodes p2.ipIhl, p2.ipPayloadSynAck]
  obtain ⟨host, client, take, clientRow, serverRow, state, owed, una, next, recv, fin, empty,
    iss, max, ends, _⟩ := bare_ip_loopback_take_syn_ack_with_output_fields p2 bytes payload
  obtain ⟨other, edge, _, edgeEq, sameTake, fields⟩ :=
    bare_ip_loopback_tcp_syn_ack_rx hPortsNe p2 bytes receivedLen receivedBytes
  rw [p2.ss2TcpHost, sameTake] at take
  have hostEq := (Prod.mk.inj (Result.ok_injective take)).2
  have sameRow : client = other := by
    rw [← hostEq, loopback_row_at] at clientRow
    exact (Option.some.inj (Result.ok_injective clientRow)).symm
  subst other
  have actualTake : Tcp.take_with_mtu vecTcpMemory p2.ss2.tcp.host loopbackNet bytes .Taken false
      0#u64 1500#u32 = ok (.Row 1#usize, host) := by
    rw [p2.ss2TcpHost]
    exact sameTake.trans take
  have past : client.incarnation.send.next ≠ client.incarnation.send.iss := by
    rw [next, iss]
    intro equal
    have value := congrArg UScalar.val equal
    rw [p1.synTx.nextVal] at value
    omega
  have plan := loopback_native_pure_ack_plan client state owed past
    empty fin fields.keepAliveOwed fields.resend fields.retryEnd
  have netEq : client.incarnation.ends.network = loopbackNet := by rw [ends]
  have checksum : TcpLayerTopInv.TxChecksumAndMtuOk client := by
    unfold TcpLayerTopInv.TxChecksumAndMtuOk
    change (∃ pc, fictionet_proto_tcp.segment.pseudo_const client.incarnation.ends.network = ok pc ∧
        client.incarnation.tx_base_sum.val =
          pc.val + client.incarnation.ends.local_port.val + client.incarnation.ends.remote_port.val) ∧
      fictionet_proto_tcp.segment.max_segment_len client.incarnation.ends.network =
        ok client.incarnation.tx_max_len
    rw [ends, fields.txMaxLen]
    exact ⟨fields.txBaseSum, rfl⟩
  have expectedWindow := loopback_established_ack_window fields edgeEq
  obtain ⟨built, written, seg, _, _, build, write, length, decoded, seq, ack,
    ackSet, synClear, finClear, noData⟩ :=
    loopback_native_pure_ack_write client 8192#u16 out expectedWindow
      fields.coldTxClear fields.stamps netEq checksum (max.trans una.symm) outLength
  rw [netEq] at decoded
  rw [max] at seq
  rw [recv] at ack
  have builtWindow : built.window = 8192#u16 :=
    Result.ok_injective ((TcpEffect.build_window bRef bMut eRef eMut build).symm.trans expectedWindow)
  exact ⟨host, client, built, written, seg, actualTake, clientRow, serverRow, plan,
    build, write, length, decoded, seq, ack, ackSet, synClear, finClear, noData, builtWindow,
    edge, edgeEq, fields⟩

/-- Construct the row-level ACK plan, build and write for the actual client
returned by the native take of the second poll's SYN-ACK frame. -/
theorem bare_ip_loopback_client_pure_ack
    (p2 : BareIpLoopbackPoll2SynAckOutcome hPortsNe p1)
    (bytes out : Slice U8) (payload : bytes.val = p2.synAckFrame.val.drop 20)
    (outLength : out.length = 20) :
    ∃ (host : AppVecTcpHost) (client : LoopbackTcpRow) (built : output.Built)
      (written : Slice U8) (seg : TcpProtoSpec.Segment),
      Tcp.take_with_mtu vecTcpMemory p2.ss2.tcp.host loopbackNet bytes .Taken false
        0#u64 1500#u32 = ok (.Row 1#usize, host) ∧
      tcpRows.row host.rows 1#usize = ok (some client) ∧
      tcpRows.row host.rows 0#usize = ok (some p2.synAckTx.serverAfter) ∧
      output.Conn.plan bRef bMut eRef eMut client = ok (.Segment (TcpEffect.ackPlan client)) ∧
      output.Conn.build bRef bMut eRef eMut client (TcpEffect.ackPlan client) = ok (some built) ∧
      output.Conn.write bRef bMut eRef eMut client built out = ok (true, written) ∧
      written.length = 20 ∧ TcpProtoSpec.decode (TcpSegmentRfc.netOf loopbackNet)
        (TcpSegmentRfc.tb written.val) = .ok seg ∧
      seg.header.seq = UInt32.ofNat p1.synTx.next64.val ∧
      seg.header.ack = UInt32.ofNat p2.synAckTx.srvNext64.val ∧
      seg.header.flags.ack = true ∧ seg.header.flags.syn = false ∧
      seg.header.flags.fin = false ∧ seg.data = [] := by
  obtain ⟨host, client, built, written, seg, take, clientRow, serverRow, plan, build, write,
    length, decode, seq, ack, ackSet, synClear, finClear, noData, _⟩ :=
    bare_ip_loopback_client_pure_ack_with_fields p2 bytes out payload outLength
  exact ⟨host, client, built, written, seg, take, clientRow, serverRow, plan, build,
    write, length, decode, seq, ack, ackSet, synClear, finClear, noData⟩

/-- The ACK written by the actual reached client is recorded as sent on
that same row, with its advertised window and exact decoded wire outcome. -/
theorem bare_ip_loopback_client_pure_ack_sent
    (p2 : BareIpLoopbackPoll2SynAckOutcome hPortsNe p1)
    (bytes out : Slice U8) (payload : bytes.val = p2.synAckFrame.val.drop 20)
    (outLength : out.length = 20) :
    ∃ (host : AppVecTcpHost) (client : LoopbackTcpRow) (built : output.Built)
      (written : Slice U8) (seg : TcpProtoSpec.Segment),
      Tcp.take_with_mtu vecTcpMemory p2.ss2.tcp.host loopbackNet bytes .Taken false
        0#u64 1500#u32 = ok (.Row 1#usize, host) ∧
      tcpRows.row host.rows 1#usize = ok (some client) ∧
      tcpRows.row host.rows 0#usize = ok (some p2.synAckTx.serverAfter) ∧
      output.Conn.plan bRef bMut eRef eMut client = ok (.Segment (TcpEffect.ackPlan client)) ∧
      output.Conn.build bRef bMut eRef eMut client (TcpEffect.ackPlan client) = ok (some built) ∧
      output.Conn.write bRef bMut eRef eMut client built out = ok (true, written) ∧
      built.window = 8192#u16 ∧
      output.Conn.sent bRef bMut eRef eMut client built 0#u64 = ok (loopbackPureAckSentRow client) ∧
      written.length = 20 ∧ TcpProtoSpec.decode (TcpSegmentRfc.netOf loopbackNet)
        (TcpSegmentRfc.tb written.val) = .ok seg ∧
      seg.header.seq = UInt32.ofNat p1.synTx.next64.val ∧
      seg.header.ack = UInt32.ofNat p2.synAckTx.srvNext64.val ∧
      seg.header.flags.ack = true ∧ seg.header.flags.syn = false ∧
      seg.header.flags.fin = false ∧ seg.data = [] := by
  obtain ⟨host, client, built, written, seg, take, clientRow, serverRow, plan, build, write,
    length, decode, seq, ack, ackSet, synClear, finClear, noData, window, edge, edgeEq, fields⟩ :=
    bare_ip_loopback_client_pure_ack_with_fields p2 bytes out payload outLength
  have past : client.incarnation.send.next ≠ client.incarnation.send.iss := by
    rw [fields.sendNext, fields.sendIss]
    intro same
    have value := congrArg UScalar.val same
    rw [p1.synTx.nextVal] at value
    omega
  have windowEdge : client.incarnation.recv.edge.val = client.incarnation.recv.next.val + built.window.val := by
    rw [fields.recvEdge, fields.recvNext, window]
    exact edgeEq
  have sent := loopback_native_pure_ack_sent client built 0#u64
    (TcpEffect.build_plan bRef bMut eRef eMut build) (fields.sendNext.trans fields.sendUna.symm)
    (fields.sendMax.trans fields.sendUna.symm)
    past fields.sendBufLen fields.sendFin fields.keepAliveOwed fields.resend fields.retryEnd fields.reset
    fields.idle (by rw [fields.timers]; unfold conn.Timers.NONE; rfl)
    (by rw [fields.timers]; unfold conn.Timers.NONE; rfl) fields.receiveShift windowEdge
  exact ⟨host, client, built, written, seg, take, clientRow, serverRow, plan,
    build, write, window, sent, length, decode, seq, ack, ackSet, synClear, finClear, noData⟩

#print axioms bare_ip_loopback_client_pure_ack_with_fields
#print axioms bare_ip_loopback_client_pure_ack
#print axioms bare_ip_loopback_client_pure_ack_sent

end StackGlue.Poll
