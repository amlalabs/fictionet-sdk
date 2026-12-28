import StackProofs.Top.Glue.PollPublicTcpLoopbackFinAckPredictedTake
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoReceiveTable
import TcpLayer.Lemmas.Flow.TakeByFindFor
import TcpLayer.Effect.Tcp.TakeWithMtu
import TcpLayer.Effect.Tcp.TakeWithCe
import StackProofs.Lemmas.StandardMessages

/-! # Native predicted receipt of the first close ACK on the original client -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpEffect

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (standardMessages)
private abbrev udpSockMem := vecUdpSocketsMemory .Off
private abbrev tcpRows := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

private theorem loopback_fin_find_client (host : AppVecTcpHost) (server client : LoopbackTcpRow)
    (extra : Option LoopbackTcpRow) {serverPort clientPort : U16}
    (rows : host.rows = loopbackTcpRowsOf server client extra)
    (state : client.incarnation.state = .FinWait1)
    (ends : client.incarnation.ends =
      { network := .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address,
        local_port := clientPort, remote_port := serverPort })
    (serverLocal : server.incarnation.ends.local_port = serverPort)
    (portsNe : serverPort ≠ clientPort) :
    Tcp.find_for vecTcpMemory host (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
      serverPort clientPort = ok (some 1#usize) := by
  refine (TcpLayerFindFor.find_for_effect (mem := vecTcpMemory) host
    (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) serverPort clientPort
    (some 1#usize)).mpr ?_
  refine ⟨_, by rw [rows]; exact loopbackTcpRowsOf_count _ _ _, ?_⟩
  refine TcpLayerFindFor.Picks.connection (i := 1#usize) (by cases extra <;> simp) ?_ ?_
  · refine Or.inr ⟨client, by rw [rows]; exact loopbackTcpRowsOf_row1 _ _ _, ?_⟩
    rw [TcpEffect.matches_peer_eq, state, Std.bind_ok, Std.uncurry_apply_pair,
      ite_eq_right (by decide : ¬ false = true), ends]
    simp
  · intro j hj
    have zero : j = 0#usize := UScalar.eq_of_val_eq (by change j.val < 1 at hj; change j.val = 0; omega)
    subst zero
    obtain ⟨m, run, conn, listen⟩ := TcpLayerTopHandshakeSpecs.matches_peer_spec server
      (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) serverPort clientPort
    have other : server.incarnation.ends.local_port ≠ clientPort := by rw [serverLocal]; exact portsNe
    have none : m = .No := by
      cases m with
      | Connection => exact absurd (conn.mp rfl).2.1 other
      | Listener => exact absurd (listen.mp rfl).2.1 other
      | No => rfl
    exact Or.inr (Or.inr ⟨server, by rw [rows]; exact loopbackTcpRowsOf_row0 _ _ _, by rw [run, none]⟩)

private theorem predict_fin_ack_dispatch (host : AppVecTcpHost) (client : LoopbackTcpRow)
    (slot : Usize) (put : Option LoopbackTcpRow → alloc.vec.Vec LoopbackTcpRow)
    (selected : tcpRows.row_mut host.rows slot = ok (some client, put))
    (restore : put (some client) = host.rows)
    (state : client.incarnation.state = .FinWait1) (reads : LoopbackFinAckPredictionReads client)
    (ready : LoopbackFinAdvancingAckReady client)
    (bytes : Slice U8) (pos ack : U32) (offsetFlags checksum : U32) (window : U16)
    (seqWire : seq.wire client.incarnation.recv.next = ok pos) :
    Tcp.take_predicted vecTcpMemory host slot bytes pos ack offsetFlags checksum
      5#usize 20#usize arrive.ACK window 0#u64 =
        Tcp.take_predicted_state_ack vecTcpMemory host slot bytes 0#u64 := by
  have noWake : seq.reached client.incarnation.timers.wake 0#u64 = ok false :=
    TcpLayerTier1.reached_false (fun h => Nat.not_le_of_lt reads.wake h.1)
  have same : ({ client with
      incarnation.state := .FinWait1
      incarnation.idle := .Off
      incarnation.send.fin := .Sent client.incarnation.send.una } : LoopbackTcpRow) = client := by
    rw [← state, ← reads.idle, ← ready.fin]
  have hostSame : ({ host with rows := put (some client) } : AppVecTcpHost) = host := by rw [restore]
  rw [TcpEffect.Tcp.take_predicted_eq, selected, Std.bind_ok]
  simp only [Std.uncurry_apply_pair, state, ready.fin, reads.idle, Std.bind_ok, seqWire, noWake,
    Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, same, hostSame]

/-- Read the actual transmitted pure ACK and update only native client row
one together with the flow cache and reports bit of the actual take call. -/
theorem loopback_native_take_first_fin_ack_with_quiet (host : AppVecTcpHost) (server client : LoopbackTcpRow)
    (extra : Option LoopbackTcpRow) (clientPort serverPort : U16)
    (rows : host.rows = loopbackTcpRowsOf server client extra)
    (state : client.incarnation.state = .FinWait1)
    (ends : client.incarnation.ends =
      { network := loopbackFinalAckNet, local_port := clientPort, remote_port := serverPort })
    (serverLocal : server.incarnation.ends.local_port = serverPort) (portsNe : serverPort ≠ clientPort)
    (listener : ∀ spare, extra = some spare → spare.incarnation.state = .Listen)
    (reads : LoopbackFinAckPredictionReads client) (ready : LoopbackFinAdvancingAckReady client)
    (empty : client.send_buffer.len = 0#usize)
    (clock : host.clock = 0#u64) (cookie : host.cookie_sent_at = none)
    (bytes : Slice U8) (pos ack : U32) {window : U16}
    (wire : LoopbackFinalAckWireFields bytes clientPort serverPort pos ack window)
    (seqWire : seq.wire client.incarnation.recv.next = ok pos)
    (seqLift : seq.lift_seq client.incarnation.recv.next pos = ok client.incarnation.recv.next)
    (ackLift : seq.lift_seq client.incarnation.send.una ack = ok client.incarnation.send.max)
    (opened : 0 < window.val := by decide) :
    ∃ (after : LoopbackTcpRow) (flows : _),
      after.incarnation.state = .FinWait2 ∧ after.incarnation.send.una = client.incarnation.send.max ∧
      after.incarnation.send.next = client.incarnation.send.max ∧
      after.incarnation.send.fin = client.incarnation.send.fin ∧ after.send_buffer.len = 0#usize ∧
      (LoopbackFinQuietAckInput client window → LoopbackFinWaitTwoAckReadback client after window) ∧
      let out : LoopbackTcpRow := { after with owes := true }
      Tcp.take_with_mtu vecTcpMemory host loopbackFinalAckNet bytes .Taken false 0#u64 host.device_mtu =
        ok (.Row 1#usize, { host with
          rows := loopbackTcpRowsOf server out extra
          reports_owed := host.reports_owed || out.reports.pending
          flows }) := by
  let net := loopbackFinalAckNet
  obtain ⟨put, selected, putEq⟩ := loopbackTcpRowsOf_row_mut1 server client extra
  rw [← rows] at selected
  have dispatch := predict_fin_ack_dispatch host client 1#usize put selected ((putEq client).trans rows.symm)
    state reads ready bytes pos ack wire.offsetFlagsWindowWord wire.checksumWord window seqWire
  obtain ⟨after, moved, una, next, fin, length, readback, native⟩ :=
    loopback_native_predict_client_fin_ack_with_quiet host client 1#usize put selected clientPort serverPort ends
      state ready reads empty bytes pos ack wire seqWire seqLift ackLift opened
  let out : LoopbackTcpRow := { after with owes := true }
  let written : AppVecTcpHost := { host with
    rows := put (some out)
    reports_owed := host.reports_owed || out.reports.pending }
  have predicted : Tcp.take_predicted vecTcpMemory host 1#usize bytes pos ack wire.offsetFlagsWindowWord
      wire.checksumWord 5#usize 20#usize arrive.ACK window 0#u64 =
        ok (some (.Row 1#usize), written) := dispatch.trans native
  obtain ⟨n, count⟩ : ∃ n, tcpRows.count host.rows = ok n := by
    rw [rows]; exact ⟨_, loopbackTcpRowsOf_count _ _ _⟩
  have chosen := loopback_fin_find_client host server client extra rows state ends serverLocal portsNe
  have distinct : server.incarnation.ends ≠ client.incarnation.ends := by
    intro same
    have ports := congrArg conn.Ends.local_port same
    rw [serverLocal, ends] at ports
    exact portsNe ports
  obtain ⟨host', filed⟩ := TcpLayerFlow.afterPredicted_ok vecTcpStorageLaws.rows count written
    net serverPort clientPort 1#usize (.Row 1#usize)
  have result := TcpLayerFlow.afterPredicted_flows filed
  refine ⟨after, host'.flows, moved, una, next, fin, length, readback, ?_⟩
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
  rfl

theorem loopback_native_take_first_fin_ack (host : AppVecTcpHost) (server client : LoopbackTcpRow)
    (extra : Option LoopbackTcpRow) (clientPort serverPort : U16)
    (rows : host.rows = loopbackTcpRowsOf server client extra)
    (state : client.incarnation.state = .FinWait1)
    (ends : client.incarnation.ends =
      { network := loopbackFinalAckNet, local_port := clientPort, remote_port := serverPort })
    (serverLocal : server.incarnation.ends.local_port = serverPort) (portsNe : serverPort ≠ clientPort)
    (listener : ∀ spare, extra = some spare → spare.incarnation.state = .Listen)
    (reads : LoopbackFinAckPredictionReads client) (ready : LoopbackFinAdvancingAckReady client)
    (empty : client.send_buffer.len = 0#usize)
    (clock : host.clock = 0#u64) (cookie : host.cookie_sent_at = none)
    (bytes : Slice U8) (pos ack : U32) {window : U16}
    (wire : LoopbackFinalAckWireFields bytes clientPort serverPort pos ack window)
    (seqWire : seq.wire client.incarnation.recv.next = ok pos)
    (seqLift : seq.lift_seq client.incarnation.recv.next pos = ok client.incarnation.recv.next)
    (ackLift : seq.lift_seq client.incarnation.send.una ack = ok client.incarnation.send.max)
    (opened : 0 < window.val := by decide) :
    ∃ (after : LoopbackTcpRow) (flows : _),
      after.incarnation.state = .FinWait2 ∧ after.incarnation.send.una = client.incarnation.send.max ∧
      after.incarnation.send.next = client.incarnation.send.max ∧
      after.incarnation.send.fin = client.incarnation.send.fin ∧ after.send_buffer.len = 0#usize ∧
      let out : LoopbackTcpRow := { after with owes := true }
      Tcp.take_with_mtu vecTcpMemory host loopbackFinalAckNet bytes .Taken false 0#u64 host.device_mtu =
        ok (.Row 1#usize, { host with
          rows := loopbackTcpRowsOf server out extra
          reports_owed := host.reports_owed || out.reports.pending
          flows }) := by
  obtain ⟨after, flows, status, una, next, fin, length, _, run⟩ :=
    loopback_native_take_first_fin_ack_with_quiet host server client extra clientPort serverPort rows state ends
      serverLocal portsNe listener reads ready empty clock cookie bytes pos ack wire seqWire seqLift ackLift opened
  exact ⟨after, flows, status, una, next, fin, length, run⟩

/-- Public ingress consumes the exact ACK from close poll two on the
native caller's socket set, including the case with accepted-server release. -/
theorem bare_ip_loopback_tcp_first_fin_ack_ingress_of_sockets_with_quiet
    {ifc : iface.InterfaceOf R0 MB0} {ss : AppVecSockets} {pkt : Slice U8}
    {receiver client : LoopbackTcpRow} {extra : Option LoopbackTcpRow} {window : U16}
    (second : LoopbackTcpSecondClosePoll ifc ss pkt receiver client extra window)
    (closed : AppVecSockets) (queued : LoopbackTcpRow) (clientPort serverPort : U16)
    (rows : closed.tcp.host.rows = loopbackTcpRowsOf queued client extra)
    (queuedPort : queued.incarnation.ends.local_port = serverPort)
    (serverPortAt : receiver.incarnation.ends.local_port = serverPort)
    (clientPortAt : receiver.incarnation.ends.remote_port = clientPort)
    (network : receiver.incarnation.ends.network = loopbackFinalAckNet)
    (state : client.incarnation.state = .FinWait1)
    (ends : client.incarnation.ends =
      { network := loopbackFinalAckNet, local_port := clientPort, remote_port := serverPort })
    (portsNe : serverPort ≠ clientPort)
    (listener : ∀ spare, extra = some spare → spare.incarnation.state = .Listen)
    (reads : LoopbackFinAckPredictionReads client) (ready : LoopbackFinAdvancingAckReady client)
    (empty : client.send_buffer.len = 0#usize)
    (clock : closed.tcp.host.clock = 0#u64)
    (cookie : closed.tcp.host.cookie_sent_at = none)
    (count : closed.tcp.count ≠ 0#usize)
    (sequence : seq.wire client.incarnation.recv.next = ok second.sequence)
    (seqLift : seq.lift_seq client.incarnation.recv.next second.sequence = ok client.incarnation.recv.next)
    (ackLift : seq.lift_seq client.incarnation.send.una second.acknowledgment = ok client.incarnation.send.max)
    (opened : 0 < window.val := by decide) :
    ∃ (after : LoopbackTcpRow) (flows : _),
      after.incarnation.state = .FinWait2 ∧ after.incarnation.send.una = client.incarnation.send.max ∧
      after.incarnation.send.next = client.incarnation.send.max ∧
      after.incarnation.send.fin = client.incarnation.send.fin ∧ after.send_buffer.len = 0#usize ∧
      (LoopbackFinQuietAckInput client window → LoopbackFinWaitTwoAckReadback client after window) ∧
      let out : LoopbackTcpRow := { after with owes := true }
      let receivedHost : AppVecTcpHost := { closed.tcp.host with
        rows := loopbackTcpRowsOf queued out extra
        reports_owed := closed.tcp.host.reports_owed || out.reports.pending
        flows }
      iface.ingress.InterfaceOf.receive_frames true false bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
        second.ifcAfter loopbackZeroInstant ⟨[second.frame], none⟩ (tableClocked closed 0#u64) =
          ok (true, second.ifcAfter, ⟨[], none⟩, loopbackPeerFinReceivedSockets closed receivedHost) := by
  have bound : (second.frame.val.drop 20).length ≤ Usize.max :=
    Nat.le_trans (by rw [List.length_drop]; omega) second.frame.length_ineq
  let bytes : Slice U8 := Slice.from (second.frame.val.drop 20) bound
  have view : bytes.val = second.frame.val.drop 20 := Slice.from_val _ _
  obtain ⟨wire⟩ := second.wireFields network bytes view
  have wireAt : LoopbackFinalAckWireFields bytes clientPort serverPort second.sequence second.acknowledgment window := by
    rwa [clientPortAt, serverPortAt] at wire
  obtain ⟨after, flows, moved, una, next, fin, sendLen, readback, takes⟩ :=
    loopback_native_take_first_fin_ack_with_quiet closed.tcp.host queued client extra clientPort serverPort rows state
      ends queuedPort portsNe listener reads ready empty clock cookie bytes second.sequence second.acknowledgment
      wireAt sequence seqLift ackLift opened
  refine ⟨after, flows, moved, una, next, fin, sendLen, readback, ?_⟩
  apply bare_ip_loopback_receive_one_tcp_frame second.ifcAfter (tableClocked closed 0#u64) second.frame second.datagram
    (.Row 1#usize) _ second.quiet count (by rw [second.packetLength]; decide) (by rw [second.packetLength]; decide)
    second.ipv4 second.ihl (second.total.trans second.packetLength.symm) second.tos second.mf second.offset
    second.protocol second.source second.destination
  intro seg val
  have same : seg = bytes := by
    apply Slice.ext
    exact val.trans view.symm
  rwa [same]

theorem bare_ip_loopback_tcp_first_fin_ack_ingress_of_sockets
    {ifc : iface.InterfaceOf R0 MB0} {ss : AppVecSockets} {pkt : Slice U8}
    {receiver client : LoopbackTcpRow} {extra : Option LoopbackTcpRow} {window : U16}
    (second : LoopbackTcpSecondClosePoll ifc ss pkt receiver client extra window)
    (closed : AppVecSockets) (queued : LoopbackTcpRow) (clientPort serverPort : U16)
    (rows : closed.tcp.host.rows = loopbackTcpRowsOf queued client extra)
    (queuedPort : queued.incarnation.ends.local_port = serverPort)
    (serverPortAt : receiver.incarnation.ends.local_port = serverPort)
    (clientPortAt : receiver.incarnation.ends.remote_port = clientPort)
    (network : receiver.incarnation.ends.network = loopbackFinalAckNet)
    (state : client.incarnation.state = .FinWait1)
    (ends : client.incarnation.ends =
      { network := loopbackFinalAckNet, local_port := clientPort, remote_port := serverPort })
    (portsNe : serverPort ≠ clientPort)
    (listener : ∀ spare, extra = some spare → spare.incarnation.state = .Listen)
    (reads : LoopbackFinAckPredictionReads client) (ready : LoopbackFinAdvancingAckReady client)
    (empty : client.send_buffer.len = 0#usize)
    (clock : closed.tcp.host.clock = 0#u64)
    (cookie : closed.tcp.host.cookie_sent_at = none)
    (count : closed.tcp.count ≠ 0#usize)
    (sequence : seq.wire client.incarnation.recv.next = ok second.sequence)
    (seqLift : seq.lift_seq client.incarnation.recv.next second.sequence = ok client.incarnation.recv.next)
    (ackLift : seq.lift_seq client.incarnation.send.una second.acknowledgment = ok client.incarnation.send.max)
    (opened : 0 < window.val := by decide) :
    ∃ (after : LoopbackTcpRow) (flows : _),
      after.incarnation.state = .FinWait2 ∧ after.incarnation.send.una = client.incarnation.send.max ∧
      after.incarnation.send.next = client.incarnation.send.max ∧
      after.incarnation.send.fin = client.incarnation.send.fin ∧ after.send_buffer.len = 0#usize ∧
      let out : LoopbackTcpRow := { after with owes := true }
      let receivedHost : AppVecTcpHost := { closed.tcp.host with
        rows := loopbackTcpRowsOf queued out extra
        reports_owed := closed.tcp.host.reports_owed || out.reports.pending
        flows }
      iface.ingress.InterfaceOf.receive_frames true false bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
        second.ifcAfter loopbackZeroInstant ⟨[second.frame], none⟩ (tableClocked closed 0#u64) =
          ok (true, second.ifcAfter, ⟨[], none⟩, loopbackPeerFinReceivedSockets closed receivedHost) := by
  obtain ⟨after, flows, status, una, next, fin, length, _, run⟩ :=
    bare_ip_loopback_tcp_first_fin_ack_ingress_of_sockets_with_quiet second closed queued clientPort serverPort
      rows queuedPort serverPortAt clientPortAt network state ends portsNe listener reads ready empty clock cookie
      count sequence seqLift ackLift opened
  exact ⟨after, flows, status, una, next, fin, length, run⟩

/-- The public ingress consumes the exact ACK from close poll two on the
socket set returned by the accepted server's native close. -/
theorem bare_ip_loopback_tcp_first_fin_ack_ingress
    {ifc : iface.InterfaceOf R0 MB0} {ss : AppVecSockets} {pkt : Slice U8}
    {receiver client : LoopbackTcpRow} {extra : Option LoopbackTcpRow} {window : U16}
    (second : LoopbackTcpSecondClosePoll ifc ss pkt receiver client extra window)
    (entry : sockets.TcpEntry) (clientPort serverPort : U16)
    (serverPortAt : receiver.incarnation.ends.local_port = serverPort)
    (clientPortAt : receiver.incarnation.ends.remote_port = clientPort)
    (network : receiver.incarnation.ends.network = loopbackFinalAckNet)
    (state : client.incarnation.state = .FinWait1)
    (ends : client.incarnation.ends =
      { network := loopbackFinalAckNet, local_port := clientPort, remote_port := serverPort })
    (portsNe : serverPort ≠ clientPort)
    (listener : ∀ spare, extra = some spare → spare.incarnation.state = .Listen)
    (reads : LoopbackFinAckPredictionReads client) (ready : LoopbackFinAdvancingAckReady client)
    (empty : client.send_buffer.len = 0#usize)
    (clock : second.socketsAfter.tcp.host.clock = 0#u64)
    (cookie : second.socketsAfter.tcp.host.cookie_sent_at = none)
    (count : second.socketsAfter.tcp.count ≠ 0#usize)
    (sequence : seq.wire client.incarnation.recv.next = ok second.sequence)
    (seqLift : seq.lift_seq client.incarnation.recv.next second.sequence = ok client.incarnation.recv.next)
    (ackLift : seq.lift_seq client.incarnation.send.una second.acknowledgment = ok client.incarnation.send.max)
    (opened : 0 < window.val := by decide) :
    let server := loopbackPureAckSentRow receiver
    let queued := loopbackServerCloseRow server
    let closed := loopbackServerCloseSockets second.socketsAfter server client extra entry
    ∃ (after : LoopbackTcpRow) (flows : _),
      after.incarnation.state = .FinWait2 ∧ after.incarnation.send.una = client.incarnation.send.max ∧
      after.incarnation.send.next = client.incarnation.send.max ∧
      after.incarnation.send.fin = client.incarnation.send.fin ∧ after.send_buffer.len = 0#usize ∧
      let out : LoopbackTcpRow := { after with owes := true }
      let receivedHost : AppVecTcpHost := { closed.tcp.host with
        rows := loopbackTcpRowsOf queued out extra
        reports_owed := closed.tcp.host.reports_owed || out.reports.pending
        flows }
      iface.ingress.InterfaceOf.receive_frames true false bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
        second.ifcAfter loopbackZeroInstant ⟨[second.frame], none⟩ (tableClocked closed 0#u64) =
          ok (true, second.ifcAfter, ⟨[], none⟩, loopbackPeerFinReceivedSockets closed receivedHost) := by
  let server := loopbackPureAckSentRow receiver
  let queued := loopbackServerCloseRow server
  let closed := loopbackServerCloseSockets second.socketsAfter server client extra entry
  exact bare_ip_loopback_tcp_first_fin_ack_ingress_of_sockets second closed queued clientPort serverPort
    rfl serverPortAt serverPortAt clientPortAt network state ends portsNe listener reads ready empty clock cookie count
    sequence seqLift ackLift opened

#print axioms loopback_native_take_first_fin_ack_with_quiet
#print axioms loopback_native_take_first_fin_ack
#print axioms bare_ip_loopback_tcp_first_fin_ack_ingress_of_sockets_with_quiet
#print axioms bare_ip_loopback_tcp_first_fin_ack_ingress_of_sockets
#print axioms bare_ip_loopback_tcp_first_fin_ack_ingress

end StackGlue.Poll
