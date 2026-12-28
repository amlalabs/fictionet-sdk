import StackProofs.Top.Glue.PollPublicTcpLoopbackFinLastAckPredicted
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinFourthPoll
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoReceiveTable
import TcpLayer.Lemmas.Flow.TakeByFindFor
import TcpLayer.Effect.Tcp.TakeWithMtu
import TcpLayer.Effect.Tcp.TakeWithCe
import StackProofs.Lemmas.StandardMessages

/-! # Native predicted receipt of the final close ACK on the released server -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpEffect

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (standardMessages)
private abbrev udpSockMem := vecUdpSocketsMemory .Off
private abbrev tcpRows := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

private theorem loopback_find_last_ack_server (host : AppVecTcpHost) (server client : LoopbackTcpRow)
    (extra : Option LoopbackTcpRow) {serverPort clientPort : U16}
    (rows : host.rows = loopbackTcpRowsOf server client extra)
    (state : server.incarnation.state = .LastAck)
    (ends : server.incarnation.ends =
      { network := .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address,
        local_port := serverPort, remote_port := clientPort }) :
    Tcp.find_for vecTcpMemory host (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
      clientPort serverPort = ok (some 0#usize) := by
  refine (TcpLayerFindFor.find_for_effect (mem := vecTcpMemory) host
    (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) clientPort serverPort
    (some 0#usize)).mpr ?_
  refine ⟨_, by rw [rows]; exact loopbackTcpRowsOf_count _ _ _, ?_⟩
  refine TcpLayerFindFor.Picks.connection (i := 0#usize) (by cases extra <;> simp) ?_ ?_
  · refine Or.inr ⟨server, by rw [rows]; exact loopbackTcpRowsOf_row0 _ _ _, ?_⟩
    rw [TcpEffect.matches_peer_eq, state, Std.bind_ok, Std.uncurry_apply_pair,
      ite_eq_right (by decide : ¬ false = true), ends]
    simp
  · intro j hj
    exact (Nat.not_lt_zero j.val hj).elim

private theorem predict_last_ack_dispatch (host : AppVecTcpHost) (server : LoopbackTcpRow)
    (slot : Usize) (put : Option LoopbackTcpRow → alloc.vec.Vec LoopbackTcpRow)
    (selected : tcpRows.row_mut host.rows slot = ok (some server, put))
    (restore : put (some server) = host.rows)
    (state : server.incarnation.state = .LastAck) (reads : LoopbackFinAckPredictionReads server)
    (ready : LoopbackFinAdvancingAckReady server)
    (bytes : Slice U8) (pos ack : U32) (offsetFlags checksum : U32)
    (seqWire : seq.wire server.incarnation.recv.next = ok pos) :
    Tcp.take_predicted vecTcpMemory host slot bytes pos ack offsetFlags checksum
      5#usize 20#usize arrive.ACK 8185#u16 0#u64 =
        Tcp.take_predicted_state_ack vecTcpMemory host slot bytes 0#u64 := by
  have noWake : seq.reached server.incarnation.timers.wake 0#u64 = ok false :=
    TcpLayerTier1.reached_false (fun h => Nat.not_le_of_lt reads.wake h.1)
  have same : ({ server with
      incarnation.state := .LastAck
      incarnation.idle := .Off
      incarnation.send.fin := .Sent server.incarnation.send.una } : LoopbackTcpRow) = server := by
    rw [← state, ← reads.idle, ← ready.fin]
  have hostSame : ({ host with rows := put (some server) } : AppVecTcpHost) = host := by rw [restore]
  rw [TcpEffect.Tcp.take_predicted_eq, selected, Std.bind_ok]
  simp only [Std.uncurry_apply_pair, state, ready.fin, reads.idle, Std.bind_ok, seqWire, noWake,
    Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, same, hostSame]

/-- Read the final ACK and write the original server into its native Closed
row with a pending Normal report. The native flow and other slots stay visible. -/
theorem loopback_native_take_final_fin_ack_with_row_frame (host : AppVecTcpHost) (server client : LoopbackTcpRow)
    (extra : Option LoopbackTcpRow) (serverPort clientPort : U16)
    (rows : host.rows = loopbackTcpRowsOf server client extra)
    (state : server.incarnation.state = .LastAck)
    (ends : server.incarnation.ends =
      { network := loopbackFinalAckNet, local_port := serverPort, remote_port := clientPort })
    (clientLocal : client.incarnation.ends.local_port = clientPort) (portsNe : serverPort ≠ clientPort)
    (listener : ∀ spare, extra = some spare → spare.incarnation.state = .Listen)
    (reads : LoopbackFinAckPredictionReads server) (ready : LoopbackFinAdvancingAckReady server)
    (empty : server.send_buffer.len = 0#usize)
    (clock : host.clock = 0#u64) (cookie : host.cookie_sent_at = none)
    (bytes : Slice U8) (pos ack : U32) (wire : LoopbackFinalAckWireFields bytes serverPort clientPort pos ack 8185#u16)
    (seqWire : seq.wire server.incarnation.recv.next = ok pos)
    (seqLift : seq.lift_seq server.incarnation.recv.next pos = ok server.incarnation.recv.next)
    (ackLift : seq.lift_seq server.incarnation.send.una ack = ok server.incarnation.send.max) :
    ∃ (after : LoopbackTcpRow) (flows : _),
      after.incarnation.state = .Closed ∧ after.incarnation.send.fin = .None ∧
      after.reports.pending = true ∧ after.reports.close = .Normal ∧ after.incarnation.ack_owed = false ∧
      LoopbackLastAckRowReadback server after ∧
      Tcp.take_with_mtu vecTcpMemory host loopbackFinalAckNet bytes .Taken false 0#u64 host.device_mtu =
        ok (.Row 0#usize, { host with
          rows := loopbackTcpRowsOf after client extra
          reports_owed := true
          flows }) := by
  let net := loopbackFinalAckNet
  obtain ⟨put, selected, putEq⟩ := loopbackTcpRowsOf_row_mut0 server client extra
  rw [← rows] at selected
  have dispatch := predict_last_ack_dispatch host server 0#usize put selected ((putEq server).trans rows.symm)
    state reads ready bytes pos ack wire.offsetFlagsWindowWord wire.checksumWord seqWire
  obtain ⟨after, closed, fin, report, normal, noAck, rowFrame, native⟩ :=
    loopback_native_predict_server_final_fin_ack_with_row_frame host server 0#usize put selected serverPort clientPort ends
      state ready reads empty bytes pos ack wire seqWire seqLift ackLift
  let written : AppVecTcpHost := { host with
    rows := put (some after)
    reports_owed := true }
  have predicted : Tcp.take_predicted vecTcpMemory host 0#usize bytes pos ack wire.offsetFlagsWindowWord
      wire.checksumWord 5#usize 20#usize arrive.ACK 8185#u16 0#u64 =
        ok (some (.Row 0#usize), written) := dispatch.trans native
  obtain ⟨n, count⟩ : ∃ n, tcpRows.count host.rows = ok n := by
    rw [rows]; exact ⟨_, loopbackTcpRowsOf_count _ _ _⟩
  have chosen := loopback_find_last_ack_server host server client extra rows state ends
  have distinct : server.incarnation.ends ≠ client.incarnation.ends := by
    intro same
    have ports := congrArg conn.Ends.local_port same
    rw [ends, clientLocal] at ports
    exact portsNe ports
  obtain ⟨host', filed⟩ := TcpLayerFlow.afterPredicted_ok vecTcpStorageLaws.rows count written
    net clientPort serverPort 0#usize (.Row 0#usize)
  have result := TcpLayerFlow.afterPredicted_flows filed
  refine ⟨after, host'.flows, closed, fin, report, normal, noAck, rowFrame, ?_⟩
  have hSize : Slice.len bytes = 20#usize := UScalar.eq_of_val_eq (by rw [Slice.len_val, wire.size]; rfl)
  have long : fictionet_proto_tcp.segment.FIXED_LEN ≤ Slice.len bytes := by
    rw [hSize]; unfold fictionet_proto_tcp.segment.FIXED_LEN; decide
  have noSyn : arrive.ACK &&& arrive.SYN = 0#u8 := by rw [arrive.ACK_eq, arrive.SYN_eq]; decide
  have pureAck : arrive.ACK &&& (arrive.SYN ||| arrive.RST ||| arrive.FIN ||| arrive.URG |||
      arrive.ECE ||| arrive.CWR ||| arrive.ACK) = arrive.ACK := by
    rw [arrive.ACK_eq, arrive.SYN_eq, arrive.RST_eq, arrive.FIN_eq, arrive.URG_eq, arrive.ECE_eq, arrive.CWR_eq]
    decide
  rw [TcpEffect.Tcp.take_with_mtu_no_cookie _ _ _ _ _ _ _ _ long wire.byteFlags noSyn cookie,
    TcpLayerTakeWithCe.take_with_ce_eq, TcpLayerFlow.take_by_find_for vecTcpStorageLaws.rows ⟨_, count⟩ net
      (by rw [rows]; exact loopback_echo_one_connection distinct listener net)]
  unfold TcpLayerFlow.takeWith TcpLayerFlow.takeAfterClock
  simp only [loopback_step_clock_zero host clock, Std.bind_ok, lift, hSize, le_refl, ↓reduceIte,
    wire.ports, wire.sourceShift, wire.source, wire.destination, wire.sequence, wire.acknowledgment,
    wire.flagsWindow, wire.offsetShift, wire.flagsShift, wire.offset, wire.flags, wire.window, wire.sum,
    loopback_echo_header_size, pureAck, Bool.true_or, Bool.and_true, Bool.true_and, decide_true]
  unfold TcpLayerFlow.scanPredicted
  rw [chosen, Std.bind_ok]
  simp only [predicted, Std.bind_ok, Std.uncurry_apply_pair]
  rw [filed, Std.bind_ok, result]
  simp only [written, putEq, Bool.false_eq_true, ↓reduceIte]

/-- Take the exact final ACK emitted by the native TimeWait client and
write the released server's Closed row awaiting its real Normal report. -/
theorem bare_ip_loopback_tcp_last_ack_ingress_with_row_frame
    {ifc : iface.InterfaceOf R0 MB0} {ss : AppVecSockets} {packet : Slice U8}
    {server receiver : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    (fourth : LoopbackTcpFourthClosePoll ifc ss packet server receiver extra)
    (serverPort clientPort : U16)
    (clientPortAt : receiver.incarnation.ends.local_port = clientPort)
    (serverPortAt : receiver.incarnation.ends.remote_port = serverPort)
    (network : receiver.incarnation.ends.network = loopbackFinalAckNet)
    (state : server.incarnation.state = .LastAck)
    (ends : server.incarnation.ends =
      { network := loopbackFinalAckNet, local_port := serverPort, remote_port := clientPort })
    (portsNe : serverPort ≠ clientPort)
    (listener : ∀ spare, extra = some spare → spare.incarnation.state = .Listen)
    (reads : LoopbackFinAckPredictionReads server) (ready : LoopbackFinAdvancingAckReady server)
    (empty : server.send_buffer.len = 0#usize)
    (clock : fourth.socketsAfter.tcp.host.clock = 0#u64)
    (cookie : fourth.socketsAfter.tcp.host.cookie_sent_at = none)
    (count : fourth.socketsAfter.tcp.count ≠ 0#usize)
    (sequence : seq.wire server.incarnation.recv.next = ok fourth.sequence)
    (seqLift : seq.lift_seq server.incarnation.recv.next fourth.sequence = ok server.incarnation.recv.next)
    (ackLift : seq.lift_seq server.incarnation.send.una fourth.acknowledgment = ok server.incarnation.send.max) :
    ∃ (after : LoopbackTcpRow) (flows : _),
      after.incarnation.state = .Closed ∧ after.incarnation.send.fin = .None ∧
      after.reports.pending = true ∧ after.reports.close = .Normal ∧ after.incarnation.ack_owed = false ∧
      LoopbackLastAckRowReadback server after ∧
      let hostAfter : AppVecTcpHost := { fourth.socketsAfter.tcp.host with
        rows := loopbackTcpRowsOf after (loopbackPureAckSentRow receiver) extra
        reports_owed := true
        flows }
      iface.ingress.InterfaceOf.receive_frames true false bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
        fourth.ifcAfter loopbackZeroInstant ⟨[fourth.frame], none⟩ (tableClocked fourth.socketsAfter 0#u64) =
          ok (true, fourth.ifcAfter, ⟨[], none⟩, loopbackPeerFinReceivedSockets fourth.socketsAfter hostAfter) := by
  have bound : (fourth.frame.val.drop 20).length ≤ Usize.max :=
    Nat.le_trans (by rw [List.length_drop]; omega) fourth.frame.length_ineq
  let bytes : Slice U8 := Slice.from (fourth.frame.val.drop 20) bound
  have view : bytes.val = fourth.frame.val.drop 20 := Slice.from_val _ _
  have length : bytes.length = 20 := by
    change bytes.val.length = 20
    rw [view, List.length_drop, show fourth.frame.val.length = 40 from fourth.frameLength]
  have encoded := loopback_take_from_frame fourth.frame fourth.datagram _ fourth.ipv4 fourth.ihl fourth.payload bytes view
  unfold loopbackEchoAckOutgoing at encoded
  rw [network, clientPortAt, serverPortAt] at encoded
  obtain ⟨wire⟩ := loopback_ack_wire_fields_window serverPort clientPort fourth.sequence fourth.acknowledgment
    8185#u16 bytes length encoded
  obtain ⟨after, flows, closed, fin, report, normal, noAck, rowFrame, takes⟩ := loopback_native_take_final_fin_ack_with_row_frame
    fourth.socketsAfter.tcp.host server (loopbackPureAckSentRow receiver) extra serverPort clientPort
    fourth.rows state ends clientPortAt portsNe listener reads ready empty clock cookie bytes fourth.sequence
    fourth.acknowledgment wire sequence seqLift ackLift
  refine ⟨after, flows, closed, fin, report, normal, noAck, rowFrame, ?_⟩
  apply bare_ip_loopback_receive_one_tcp_frame fourth.ifcAfter (tableClocked fourth.socketsAfter 0#u64) fourth.frame fourth.datagram
    (.Row 0#usize) _ fourth.quiet count (by rw [fourth.frameLength]; decide) (by rw [fourth.frameLength]; decide)
    fourth.ipv4 fourth.ihl (fourth.total.trans fourth.frameLength.symm) fourth.tos fourth.mf fourth.offset
    fourth.protocol fourth.source fourth.destination
  intro seg val
  have same : seg = bytes := by
    apply Slice.ext
    exact val.trans view.symm
  rwa [same]

theorem loopback_native_take_final_fin_ack (host : AppVecTcpHost) (server client : LoopbackTcpRow)
    (extra : Option LoopbackTcpRow) (serverPort clientPort : U16)
    (rows : host.rows = loopbackTcpRowsOf server client extra)
    (state : server.incarnation.state = .LastAck)
    (ends : server.incarnation.ends =
      { network := loopbackFinalAckNet, local_port := serverPort, remote_port := clientPort })
    (clientLocal : client.incarnation.ends.local_port = clientPort) (portsNe : serverPort ≠ clientPort)
    (listener : ∀ spare, extra = some spare → spare.incarnation.state = .Listen)
    (reads : LoopbackFinAckPredictionReads server) (ready : LoopbackFinAdvancingAckReady server)
    (empty : server.send_buffer.len = 0#usize)
    (clock : host.clock = 0#u64) (cookie : host.cookie_sent_at = none)
    (bytes : Slice U8) (pos ack : U32) (wire : LoopbackFinalAckWireFields bytes serverPort clientPort pos ack 8185#u16)
    (seqWire : seq.wire server.incarnation.recv.next = ok pos)
    (seqLift : seq.lift_seq server.incarnation.recv.next pos = ok server.incarnation.recv.next)
    (ackLift : seq.lift_seq server.incarnation.send.una ack = ok server.incarnation.send.max) :
    ∃ (after : LoopbackTcpRow) (flows : _),
      after.incarnation.state = .Closed ∧ after.incarnation.send.fin = .None ∧
      after.reports.pending = true ∧ after.reports.close = .Normal ∧ after.incarnation.ack_owed = false ∧
      Tcp.take_with_mtu vecTcpMemory host loopbackFinalAckNet bytes .Taken false 0#u64 host.device_mtu =
        ok (.Row 0#usize, { host with
          rows := loopbackTcpRowsOf after client extra
          reports_owed := true
          flows }) := by
  obtain ⟨after, flows, closed, fin, report, normal, noAck, _, takes⟩ :=
    loopback_native_take_final_fin_ack_with_row_frame host server client extra serverPort clientPort
      rows state ends clientLocal portsNe listener reads ready empty clock cookie bytes pos ack wire
      seqWire seqLift ackLift
  exact ⟨after, flows, closed, fin, report, normal, noAck, takes⟩

theorem bare_ip_loopback_tcp_last_ack_ingress
    {ifc : iface.InterfaceOf R0 MB0} {ss : AppVecSockets} {packet : Slice U8}
    {server receiver : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    (fourth : LoopbackTcpFourthClosePoll ifc ss packet server receiver extra)
    (serverPort clientPort : U16)
    (clientPortAt : receiver.incarnation.ends.local_port = clientPort)
    (serverPortAt : receiver.incarnation.ends.remote_port = serverPort)
    (network : receiver.incarnation.ends.network = loopbackFinalAckNet)
    (state : server.incarnation.state = .LastAck)
    (ends : server.incarnation.ends =
      { network := loopbackFinalAckNet, local_port := serverPort, remote_port := clientPort })
    (portsNe : serverPort ≠ clientPort)
    (listener : ∀ spare, extra = some spare → spare.incarnation.state = .Listen)
    (reads : LoopbackFinAckPredictionReads server) (ready : LoopbackFinAdvancingAckReady server)
    (empty : server.send_buffer.len = 0#usize)
    (clock : fourth.socketsAfter.tcp.host.clock = 0#u64)
    (cookie : fourth.socketsAfter.tcp.host.cookie_sent_at = none)
    (count : fourth.socketsAfter.tcp.count ≠ 0#usize)
    (sequence : seq.wire server.incarnation.recv.next = ok fourth.sequence)
    (seqLift : seq.lift_seq server.incarnation.recv.next fourth.sequence = ok server.incarnation.recv.next)
    (ackLift : seq.lift_seq server.incarnation.send.una fourth.acknowledgment = ok server.incarnation.send.max) :
    ∃ (after : LoopbackTcpRow) (flows : _),
      after.incarnation.state = .Closed ∧ after.incarnation.send.fin = .None ∧
      after.reports.pending = true ∧ after.reports.close = .Normal ∧ after.incarnation.ack_owed = false ∧
      let hostAfter : AppVecTcpHost := { fourth.socketsAfter.tcp.host with
        rows := loopbackTcpRowsOf after (loopbackPureAckSentRow receiver) extra
        reports_owed := true
        flows }
      iface.ingress.InterfaceOf.receive_frames true false bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
        fourth.ifcAfter loopbackZeroInstant ⟨[fourth.frame], none⟩ (tableClocked fourth.socketsAfter 0#u64) =
          ok (true, fourth.ifcAfter, ⟨[], none⟩, loopbackPeerFinReceivedSockets fourth.socketsAfter hostAfter) := by
  obtain ⟨after, flows, closed, fin, report, normal, noAck, _, arrived⟩ :=
    bare_ip_loopback_tcp_last_ack_ingress_with_row_frame fourth serverPort clientPort clientPortAt
      serverPortAt network state ends portsNe listener reads ready empty clock cookie count sequence seqLift ackLift
  exact ⟨after, flows, closed, fin, report, normal, noAck, arrived⟩

#print axioms loopback_native_take_final_fin_ack_with_row_frame
#print axioms bare_ip_loopback_tcp_last_ack_ingress_with_row_frame
#print axioms loopback_native_take_final_fin_ack
#print axioms bare_ip_loopback_tcp_last_ack_ingress

end StackGlue.Poll
