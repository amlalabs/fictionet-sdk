import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycleSecondSendRows
import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycleEcho

/-! # The client's second send after the echo

Three public polls: the client's segment with `hello`, the server's ACK of it, which offers six
octets less than before, and the client's receipt of that ACK. The server reads nothing. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv TcpLayerTopDataRing

set_option autoImplicit false

namespace StackGlue.Poll.TcpLoopback

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

/-- The octets behind an emitted frame's IPv4 header, as a slice. -/
private def segmentOf (frame : Slice U8) : Slice U8 :=
  Slice.from (frame.val.drop 20) (by
    rw [List.length_drop]
    exact Nat.le_trans (Nat.sub_le _ _) frame.length_ineq)

variable {server client : sockets.TcpHandle} {serverPort clientPort : U16}
  {spare : Option (LoopbackTcpRow × sockets.TcpEntry)} {i : Net.Iface} {ss : Net.Sockets}

theorem second_send (distinct : serverPort ≠ clientPort)
    (e : AfterEcho server client serverPort clientPort spare i ss) :
    ∃ i₃ s₃, Nonempty (SecondSend client i ss i₃ s₃) ∧
      Nonempty (AfterSend server client serverPort clientPort spare i₃ s₃) := by
  let extra := spare.map Prod.fst
  have t := e.table
  have spareQuiet : ∀ row, extra = some row → 0#u64 < row.incarnation.timers.wake ∧ row.owes = false := by
    intro row here
    obtain ⟨⟨_, entry⟩, some_, rfl⟩ := Option.map_eq_some_iff.mp here
    obtain ⟨_, owes, wake, _⟩ := t.spareQuiet _ entry some_
    exact ⟨wake, owes⟩
  have listens : ∀ row, extra = some row → row.incarnation.state = .Listen := by
    intro row here
    obtain ⟨⟨_, entry⟩, some_, rfl⟩ := Option.map_eq_some_iff.mp here
    exact (t.spareQuiet _ entry some_).1
  have count : ss.tcp.count ≠ 0#usize := by
    intro zero
    have size := t.count
    rw [zero] at size
    change 0 = _ at size
    omega
  have lookup : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ss.tcp client = ok (.Ok 1#usize) := by
    refine row_of_named_entry ss.tcp client 1#usize e.clientEntry ?_ ?_ t.clientTag
    · rw [t.clientSlot]
      exact UScalar.eq_of_val_eq (by scalar_tac)
    · change ss.tcp.entries.val[1]? = _
      rw [t.entries]
      cases spare <;> rfl
  -- what the client's mask says of rare features
  have hotTx : e.clientRow.incarnation.cold_mask.val &&& conn.COLD_TX.val = 0 := by
    have hot := e.clientHot
    rw [Nat.and_or_distrib_left] at hot
    exact (Nat.or_eq_zero_iff.mp hot).1
  have warm : e.clientRow.incarnation.cold_mask &&& conn.COLD_TX = 0#u8 :=
    UScalar.eq_of_val_eq (by rw [UScalar.val_and]; exact hotTx)
  have plain : e.clientRow.incarnation.cold_mask.val &&& 25 = 0 := by
    have limited := e.client.limited
    have initial := e.again.initialClear
    have tx := hotTx
    rw [conn.COLD_LIMITED_val] at limited
    rw [conn.COLD_IW_val] at initial
    rw [conn.COLD_TX_val] at tx
    rw [show (25 : Nat) = 1 ||| 8 ||| 16 by decide, Nat.and_or_distrib_left, Nat.and_or_distrib_left, tx, initial, limited]
    rfl
  have planned (tx : ring.Ring (alloc.vec.Vec U8)) (length : tx.len = 6#usize) :=
    loopback_echo_six_bytes_plan_warm (sendSeq := e.clientSeq) e.client.state e.client.sendNext e.client.sendUna
      (by rw [e.client.sendWindow.1]; decide) e.again.cwnd e.client.sendMss e.clientFin.1 (by
        intro equal
        have past : e.clientRow.incarnation.send.iss.val < e.clientRow.incarnation.send.una.val := e.client.pastIss
        rw [e.client.sendUna, ← e.client.sendNext, equal] at past
        omega) e.client.resend e.client.retry
      (UScalar.eq_of_val_eq (by rw [UScalar.val_and, TcpEffect.planNewColdMask_eq]; exact plain)) tx length
  have build (tx : ring.Ring (alloc.vec.Vec U8)) :=
    loopback_echo_six_bytes_build_window (row := e.clientRow) 8186#u16 e.clientSeq e.client.stamps warm tx
      (loopback_receive_window_field { e.clientRow with owes := true, send_buffer := tx }
        (arrive.ACK ||| arrive.PSH) 8186#u16 0#usize e.client.recvCapacity e.clientEmpty.2 (by
          change e.clientRow.incarnation.recv.edge.val = e.clientRow.incarnation.recv.next.val + 8186
          rw [e.client.received]
          exact e.client.recvEdge)
        e.client.sendMss e.client.receiveShift (by unfold arrive.ACK arrive.PSH arrive.SYN; decide) (by decide) (by decide))
  obtain ⟨first⟩ := bare_ip_loopback_tcp_echo_send_poll i ss client e.serverRow e.clientRow extra clientPort serverPort
    e.clientSeq e.serverSeq 8186#u16
    (e.client.sends e.clientFin.1 e.clientEmpty.2 e.clientWake warm (by have := e.clientBound; omega) e.again.cwnd)
    e.client.owned planned
    (fun rare => absurd (UScalar.eq_of_val_eq (by
      rw [UScalar.val_and, show TcpEffect.sentColdPayloadMask.val = 25 by
        unfold TcpEffect.sentColdPayloadMask
        rw [UScalar.val_or, UScalar.val_or, conn.COLD_TX_val, conn.COLD_IW_val, conn.COLD_LIMITED_val]
        decide]
      exact plain)) rare)
    build t.quiet t.ifaceNow t.unchanged t.config t.udpError t.noUdp t.pending t.room t.rows lookup t.owed t.deferred
    t.reportsOwed t.clock t.micros t.tableNow t.turn t.mtu e.again.sendStart e.client.sendEmpty
    ((loopback_ring_view_length e.clientRow.send_buffer).symm.trans e.again.sendCapacity)
    (by
      have past : e.clientRow.incarnation.send.iss.val < e.clientRow.incarnation.send.una.val := e.client.pastIss
      rwa [e.client.sendUna] at past)
    (by rw [e.clientWaits]; exact far_positive) (by rw [e.client.idleTimer]; exact far_positive) e.client.rto
    e.server.wake e.server.owes spareQuiet
  -- the server takes the octets
  have cookie : first.socketsAfter.tcp.host.cookie_sent_at = none := first.readback.hostCookie.trans t.cookie
  have different : e.serverRow.incarnation.ends ≠ first.sent.incarnation.ends := by
    rw [e.server.ends, first.sentPreserved.ends, e.client.ends]
    intro equal
    exact distinct (congrArg conn.Ends.local_port equal)
  obtain ⟨rx, next, line, flows, advance, _, start, length, capacity, ring, octets, taken, _, _⟩ :=
    loopback_echo_server_take_data_at e.serverRow first.sent extra
      (e.server.receives e.serverFin.1 e.serverEmpty (by have := e.clientBound; omega)) (by decide) listens different
      first.socketsAfter.tcp.host first.rows first.hostClock cookie (segmentOf first.frame) first.pos first.ack
      first.clientSeqWire first.serverSeqWire
      (loopback_take_from_frame first.frame first.datagram _ first.ipv4 first.ihl first.payload _ (Slice.from_val _ _))
  let receiver := loopbackEchoReceivedRowAt e.serverRow rx next line 8186#u16
  have owing : LoopbackTcpEchoAckFields receiver 8180#u16 :=
    e.server.acknowledges e.serverFin.1 e.serverWake e.serverHot rx next line length capacity advance
  let hostRx : AppVecTcpHost := { first.socketsAfter.tcp.host with
    rows := loopbackTcpRowsOf receiver first.sent extra, flows := flows }
  have takeData (seg : Slice U8) (fromFrame : seg.val = first.frame.val.drop 20) :
      Tcp.take_with_mtu vecTcpMemory first.socketsAfter.tcp.host
        (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) seg .Taken false 0#u64
        first.socketsAfter.tcp.host.device_mtu = ok (.Row 0#usize, hostRx) := by
    rw [show seg = segmentOf first.frame from Slice.ext _ _ (fromFrame.trans (Slice.from_val _ _).symm)]
    exact taken
  obtain ⟨second⟩ := bare_ip_loopback_tcp_echo_ack_poll first.ifcAfter first.socketsAfter first.frame first.datagram
    false hostRx receiver first.sent extra first.dataFrame takeData owing first.quiet
    (first.readback.now.trans t.ifaceNow) (first.readback.changed.trans t.unchanged)
    (first.readback.socketConfig.trans (t.config.trans first.readback.stackConfig.symm))
    (by rw [first.readback.udp]; exact t.udpError) (by rw [first.readback.udp]; exact t.noUdp)
    (by rwa [first.readback.tcpCount]) (first.readback.pending.trans t.pending) first.readback.room
    rfl first.hostOwed first.hostDeferred first.hostReports first.hostReports first.hostClock
    first.readback.hostMicros first.readback.hostMicros first.hostTurn first.hostMtu
    first.sentQuiet.1 first.sentQuiet.2 spareQuiet
  -- the client takes the ACK
  have nextEnd : next = first.endSeq := UScalar.eq_of_val_eq (advance.trans first.sentEnd.symm)
  have waiting := e.client.awaits e.clientWaits e.clientEmpty e.clientHot e.clientCalm
    (by have := e.clientBound; omega) e.serverBound first.sentPreserved first.sentState first.sentUna first.sentNext
    first.sentMax first.sentEnd first.sentTxLen first.sentTxWf first.sentFlight first.sentAckOwed first.sentAckTimer
    first.sentPersist first.sentQuiet e.clientFin.1
  obtain ⟨wire⟩ := second.wireFields owing.network (segmentOf second.frame) (Slice.from_val _ _)
  have ends : receiver.incarnation.ends =
      { network := .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address, local_port := serverPort
        remote_port := clientPort } := e.server.ends
  rw [ends] at wire
  have posWire : seq.wire e.serverSeq = ok second.sequence :=
    (congrArg seq.wire e.server.sendMax).symm.trans second.seqWire
  have ackWire : seq.wire first.endSeq = ok second.acknowledgment :=
    (congrArg seq.wire nextEnd).symm.trans second.ackWire
  have received : second.receivedHost = hostRx :=
    congrArg Prod.snd (Result.ok_injective ((second.received (segmentOf first.frame) (Slice.from_val _ _)).symm.trans
      (takeData _ (Slice.from_val _ _))))
  have cookie₂ : second.socketsAfter.tcp.host.cookie_sent_at = none := by
    rw [second.readback.hostCookie, received]
    exact cookie
  obtain ⟨acked, ackFlows, took, una, sentNext, max, empty, buffer, recv, owes, wake, read⟩ :=
    loopback_echo_client_take_final_ack_with_readback (loopbackPureAckSentRow receiver) first.sent extra waiting
      (congrArg conn.Ends.local_port e.server.ends) distinct listens second.socketsAfter.tcp.host second.rows second.clock
      cookie₂ (segmentOf second.frame) second.sequence second.acknowledgment posWire ackWire wire 8180#u64 (by decide)
      (by decide) (by decide)
  let hostLast : AppVecTcpHost := { second.socketsAfter.tcp.host with
    rows := loopbackTcpRowsOf (loopbackPureAckSentRow receiver) acked extra, flows := ackFlows }
  have holding := e.server.holding rx next line capacity advance
  have again := e.client.again first.sentPreserved first.sentState read e.again first.sentEnd una sentNext max empty buffer recv
    hotTx owes wake
  have udp : second.socketsAfter.udp = ss.udp := second.readback.udp.trans first.readback.udp
  obtain ⟨third⟩ := bare_ip_loopback_tcp_echo_quiet_poll second second.socketsAfter 1#usize hostLast
    (loopbackPureAckSentRow receiver) acked (by
      intro seg fromFrame
      rw [show seg = segmentOf second.frame from Slice.ext _ _ (fromFrame.trans (Slice.from_val _ _).symm)]
      exact took)
    rfl second.owed second.deferred second.reports second.reports second.clock
    second.readback.hostMicros second.readback.hostMicros second.turn second.readback.hostPrepared
    (second.readback.now.trans (first.readback.now.trans t.ifaceNow))
    (second.readback.changed.trans (first.readback.changed.trans t.unchanged))
    (second.readback.socketConfig.trans (first.readback.socketConfig.trans
      (t.config.trans (second.readback.stackConfig.trans first.readback.stackConfig).symm)))
    (by rw [udp]; exact t.udpError) (by rw [udp]; exact t.noUdp)
    (by rwa [second.readback.tcpCount, first.readback.tcpCount])
    (second.readback.pending.trans (first.readback.pending.trans t.pending)) second.readback.room
    holding.wake holding.owes wake owes spareQuiet
  have udp₃ : third.socketsAfter.udp = ss.udp := third.readback.udp.trans udp
  have entries : third.socketsAfter.tcp.entries = ss.tcp.entries :=
    third.readback.tcpEntries.trans (second.readback.tcpEntries.trans first.readback.tcpEntries)
  have set : third.socketsAfter.tcp.set = ss.tcp.set :=
    third.readback.tcpSet.trans (second.readback.tcpSet.trans first.readback.tcpSet)
  refine ⟨{ second.ifcAfter with local_turns := 0#u8 }, third.socketsAfter, ⟨{
    iface1 := first.ifcAfter, iface2 := second.ifcAfter, s₁ := first.socketsAfter, s₂ := second.socketsAfter
    queued := first.queued.tcp, sent := first.frame, seen := second.frame, count := 6#usize
    send := first.sendSlice, poll₁ := Polled.from first.queuedSockets first.poll, poll₂ := second.poll, poll₃ := third.poll
    all := loopbackEchoPayload_len.symm
    carries := data_octets (data := hello) (first.frameLength.trans (congrArg (40 + ·) loopbackEchoPayload_len.symm))
      first.ipv4 first.ihl rfl first.payload }⟩, ⟨{
    serverRow := loopbackPureAckSentRow receiver, clientRow := acked
    serverEntry := e.serverEntry, clientEntry := e.clientEntry, serverSeq := e.serverSeq, clientSeq := first.endSeq
    table := ?_
    serverBound := e.serverBound, clientBound := by rw [first.sentEnd]; exact e.clientBound
    server := nextEnd ▸ holding
    serverFin := e.serverFin, serverReports := e.serverReports, serverWaits := e.serverWaits
    serverSends := e.serverSends
    holds := ⟨start, length, ring, octets⟩
    client := again
    clientFin := ⟨read.fin.trans (first.sentPreserved.sendFin.trans e.clientFin.1),
      by rw [recv]; exact first.sentPreserved.receiveFin.trans e.clientFin.2⟩
    clientWaits := read.timeWait
    clientEmpty := by rw [buffer, first.sentPreserved.receiveRing]; exact e.clientEmpty.2
    clientHot := read.hot (by rw [first.sentPreserved.coldMask]; exact hotTx)
    clientCalm := read.recovery }⟩⟩
  exact {
    quiet := second.quiet
    ifaceNow := second.readback.now.trans (first.readback.now.trans t.ifaceNow)
    unchanged := second.readback.changed.trans (first.readback.changed.trans t.unchanged)
    config := third.readback.socketConfig.trans (second.readback.socketConfig.trans (first.readback.socketConfig.trans
      (t.config.trans (second.readback.stackConfig.trans first.readback.stackConfig).symm)))
    udpError := by rw [udp₃]; exact t.udpError
    noUdp := by rw [udp₃]; exact t.noUdp
    rows := third.rows
    entries := by rw [entries]; exact t.entries
    count := by rw [third.readback.tcpCount, second.readback.tcpCount, first.readback.tcpCount]; exact t.count
    clock := by rw [third.host]; exact second.clock
    micros := third.readback.hostMicros
    turn := by rw [third.host]; exact second.turn
    mtu := by rw [third.host]; exact second.mtu
    owed := by rw [third.host]; exact second.owed
    deferred := by rw [third.host]; exact second.deferred
    prepared := third.readback.hostPrepared
    reportsOwed := by rw [third.host]; exact second.reports
    cookie := by rw [third.host]; exact cookie₂
    tableNow := third.readback.tcpNow
    input := third.readback.input
    touched := third.readback.touched
    called := third.readback.called
    reported := third.readback.reported
    pending := third.readback.pending.trans (second.readback.pending.trans (first.readback.pending.trans t.pending))
    room := third.readback.room
    serverSlot := t.serverSlot, serverMinted := t.serverMinted, serverNamed := t.serverNamed, serverTag := t.serverTag
    serverOpened := t.serverOpened, serverGeneration := t.serverGeneration
    serverMint := by rw [set]; exact t.serverMint
    clientSlot := t.clientSlot, clientMinted := t.clientMinted, clientNamed := t.clientNamed, clientTag := t.clientTag
    clientOpened := t.clientOpened.trans (congrArg some (read.generation.trans first.sentPreserved.rowGeneration).symm)
    spareQuiet := t.spareQuiet }

#print axioms second_send

end StackGlue.Poll.TcpLoopback
