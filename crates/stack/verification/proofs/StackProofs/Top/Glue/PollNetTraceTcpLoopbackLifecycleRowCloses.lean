import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycleRowClosesReady
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinServerPoll
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinFourthPoll
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinLastAckIngress
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinLastPoll
import StackProofs.Top.Glue.PollPublicTcpLoopbackCloseSpec
import TcpLayer.Top.Wake.Far

/-! # From the server's close to CLOSED, with octets unread

The server closes and keeps its handle. One poll sends its FIN, the next answers it from the
client's row in TIME-WAIT, and the third takes that ACK. The server's row is CLOSED then, still named
by its handle, and its six octets are still unread. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv

set_option autoImplicit false

namespace StackGlue.Poll.TcpLoopback

theorem row_closes_runs : RowClosesRuns := by
  intro server client serverPort clientPort spare i ss distinct a
  have table := a.table
  have limit := seq.LIMIT_val
  obtain ⟨serverSpace, clientSpace⟩ := a.seqSpace
  have serverBound := a.serverBound
  have clientBound := a.clientBound
  have far : 0#u64 < seq.FAR := by
    change 0 < seq.FAR.val
    rw [TcpLayerTop.far_eq]
    decide
  have spareRow : ∀ row, spare.map Prod.fst = some row → row.incarnation.state = .Listen ∧ row.owes = false ∧
      0#u64 < row.incarnation.timers.wake ∧ row.reports.pending = false := by
    intro row found
    cases spare with
    | none => cases found
    | some both =>
      obtain ⟨row', entry⟩ := both
      cases found
      obtain ⟨listens, owes, wake, reports, _⟩ := table.spareQuiet _ _ rfl
      exact ⟨listens, owes, wake, reports⟩
  have spareQuiet : ∀ row, spare.map Prod.fst = some row → 0#u64 < row.incarnation.timers.wake ∧ row.owes = false :=
    fun row found => ⟨(spareRow row found).2.2.1, (spareRow row found).2.1⟩
  have entryAt : ss.tcp.entries.val[0]? = some a.serverEntry := by
    rw [table.entries]
    cases spare <;> rfl
  have slot : UScalar.cast .Usize server.row = 0#usize :=
    UScalar.eq_of_val_eq (by rw [U32.cast_Usize_val_eq, table.serverSlot]; rfl)
  have lookup := row_of_at_entry slot entryAt table.serverTag.symm
  have noReports : a.serverRow.reports.pending = false := by rw [a.serverReports, conn.Reports.EMPTY_eq]
  have clientReports : a.clientRow.reports.pending = false := a.client.reports
  -- the close
  have close := loopback_native_server_close ss a.serverRow a.clientRow (spare.map Prod.fst) server a.serverEntry
    table.rows entryAt lookup a.server.state a.server.owned a.serverReady.sendOpen.1 a.serverFin.1 a.server.sendEmpty noReports
    table.clock table.tableNow a.server.now
  let closedSockets := loopbackServerCloseSockets ss a.serverRow a.clientRow (spare.map Prod.fst) a.serverEntry
  -- the FIN
  obtain ⟨third⟩ := bare_ip_loopback_tcp_server_fin_poll i closedSockets a.serverRow a.clientRow (spare.map Prod.fst)
    a.serverReady (by decide) (by decide) rfl rfl table.quiet table.clock table.micros table.turn table.owed table.deferred
    table.reportsOwed a.client.wake a.client.owes spareQuiet a.server.retransmitTimer
    (by rw [a.serverWaits]; exact far) (by rw [a.server.idleTimer]; exact far) a.server.rto table.pending table.room
    table.ifaceNow table.unchanged table.config table.udpError table.noUdp
  have sentRead := third.readback
  have keeps {α : Type} (read : LoopbackTcpRow → α) : read third.sent = read { loopbackServerCloseRow a.serverRow with
      incarnation := { (loopbackServerCloseRow a.serverRow).incarnation with
        wait_v6 := 0#u128
        state := third.sent.incarnation.state
        ack_owed := false
        last_ack_sent := (loopbackServerCloseRow a.serverRow).incarnation.recv.next
        send := { (loopbackServerCloseRow a.serverRow).incarnation.send with
          next := third.sent.incarnation.send.next
          max := third.sent.incarnation.send.max
          fin := third.sent.incarnation.send.fin }
        recv := { (loopbackServerCloseRow a.serverRow).incarnation.recv with unacknowledged := 0#u8 }
        timers := third.sent.incarnation.timers
        retrans := third.sent.incarnation.retrans
        karn := third.sent.incarnation.karn }
      flight := third.sent.flight
      owes := false } := congrArg read sentRead.row
  have sentEnds : third.sent.incarnation.ends = a.serverRow.incarnation.ends := keeps (·.incarnation.ends)
  have sentRecv : third.sent.incarnation.recv.next = a.clientSeq :=
    (keeps (·.incarnation.recv.next)).trans a.server.received
  have sentState : third.sent.incarnation.state = .LastAck := sentRead.state
  have sentMax : third.sent.incarnation.send.max.val = a.serverSeq.val + 1 :=
    sentRead.step.trans (congrArg (fun at_ : U64 => at_.val + 1) a.server.sendNext)
  have sentUna : third.sent.incarnation.send.una = a.serverSeq := sentRead.una.trans a.server.sendUna
  have thirdCount : third.socketsAfter.tcp.count ≠ 0#usize := by
    intro zero
    have live := table.count
    rw [show ss.tcp.count = 0#usize from third.count.symm.trans zero] at live
    change 0 = _ at live
    omega
  -- the client takes it
  obtain ⟨receiver, received, timers, frame, fin, iss, ingress⟩ :=
    bare_ip_loopback_tcp_reverse_fin_ingress_of_sockets_with_frame third.ifcAfter third.socketsAfter third.frame
      third.datagram third.sequence third.acknowledgment a.serverRow third.sent a.clientRow (spare.map Prod.fst)
      third.quiet third.rows third.frameLength third.ipv4 third.ihl third.total third.tos third.mf third.offset
      third.protocol third.source third.destination third.payload a.clientReady a.clientFinAt a.clientFin.1
      third.clock a.client.now a.client.wake (third.cookie.trans table.cookie)
      (congrArg conn.Ends.network a.server.ends) (by rw [a.client.ends, a.server.ends])
      (congrArg conn.Ends.local_port sentEnds) (by rw [a.server.ends]; exact distinct)
      ((congrArg seq.wire (a.client.received.trans a.server.sendNext.symm)).trans third.seqWire)
      ((congrArg seq.wire (a.client.sendUna.trans a.server.received.symm)).trans third.ackWire) thirdCount
  have fields := loopback_reverse_fin_time_wait_ack_fields a.clientReady a.clientInput received timers frame fin iss
  have receiverReports : receiver.reports.pending = false :=
    (congrArg conn.Reports.pending received.reports).trans clientReports
  -- and answers from TIME-WAIT
  obtain ⟨fourth⟩ := bare_ip_loopback_tcp_fourth_close_poll_of_sockets third.ifcAfter third.socketsAfter third.frame
    third.sent a.clientRow (spare.map Prod.fst) third.quiet third.turn sentState third.sentWake third.sentOwes
    receiver received.state received.ack fields ingress a.client.now third.hostMicros third.owed third.deferred
        third.reports
    clientReports receiverReports third.room (.inl third.pending) third.now third.changed third.config
    ((congrArg (fun u => u.udp.send_error) third.udp).trans table.udpError)
    ((congrArg NoUdpSocket third.udp).mpr table.noUdp) third.udpQuiet spareQuiet
  -- the server takes the last ACK
  have last := loopback_last_ack_server_inputs_of_native_fin a.serverReady a.serverBeforeFin sentRead third.sentWake
  have receiverEnds : receiver.incarnation.ends = a.clientRow.incarnation.ends := frame.ends
  have sequence : seq.wire third.sent.incarnation.recv.next = ok fourth.sequence := by
    rw [sentRecv, ← a.client.sendMax, ← received.sendMax]
    exact fourth.seqWire
  have seqLift := loopback_lift_same third.sent.incarnation.recv.next fourth.sequence
    (by rw [sentRecv]; omega) (by rw [sentRecv]; omega) sequence
  have next : receiver.incarnation.recv.next = third.sent.incarnation.send.max :=
    UScalar.eq_of_val_eq (by rw [received.next, a.client.received, sentMax])
  have ackLift := loopback_lift_next third.sent.incarnation.send.una third.sent.incarnation.send.max
    fourth.acknowledgment (by rw [sentUna]; omega) (by rw [sentUna]; exact sentMax)
    ((congrArg seq.wire next.symm).trans fourth.ackWire)
  have fourthCount : fourth.socketsAfter.tcp.count ≠ 0#usize := fourth.count.symm ▸ thirdCount
  obtain ⟨closed, flows, closedState, closedFin, _, _, _, kept, arrived⟩ :=
    bare_ip_loopback_tcp_last_ack_ingress_with_row_frame fourth serverPort clientPort
      (by rw [receiverEnds, a.client.ends]) (by rw [receiverEnds, a.client.ends]) (by rw [receiverEnds, a.client.ends])
      sentState (sentEnds.trans a.server.ends) distinct (fun row found => (spareRow row found).1)
      last.prediction last.advancing last.empty fourth.hostClock
      (fourth.cookie.trans (third.cookie.trans table.cookie)) fourthCount sequence seqLift ackLift
  have report := kept.soleNormalReport last.urgent last.icmp last.r1 last.abandoned
  have quiet := kept.drainedQuiet last.reset
  have entries : fourth.socketsAfter.tcp.entries.val =
      loopbackEntriesList { a.serverEntry with room := 0#usize } a.clientEntry (spare.map Prod.snd) := by
    rw [fourth.entries, third.entries]
    change (ss.tcp.entries.slice.set_opt 0#usize (some { a.serverEntry with room := 0#usize })).val = _
    rw [Slice.set_opt_val_eq, list_set_opt_some, show ss.tcp.entries.slice.val = _ from table.entries]
    cases spare <;> rfl
  have lastEntry : fourth.socketsAfter.tcp.entries.val[0]? = some { a.serverEntry with room := 0#usize } := by
    rw [entries]
    cases spare <;> rfl
  have closedOwes : closed.owes = false := quiet.2.2.2
  have poll := bare_ip_loopback_tcp_last_ack_poll fourth closed flows _ lastEntry report
    (by rw [show closed.incarnation.timers.wake = seq.FAR from quiet.2.2.1]; exact far) closedOwes
    receiverReports fields.wake
    (fun row found => ⟨(spareRow row found).2.2.2, (spareRow row found).2.2.1, (spareRow row found).2.1⟩)
    (fourth.pending.trans third.pending)
    ((congrArg (fun u => u.udp.send_error) (fourth.udp.trans third.udp)).trans table.udpError)
    ((congrArg NoUdpSocket (fourth.udp.trans third.udp)).mpr table.noUdp) arrived
  have serverRing : closed.recv_buffer = a.serverRow.recv_buffer := kept.recvRing.trans (keeps (·.recv_buffer))
  refine ⟨{ fourth.ifcAfter with local_turns := 0#u8 }, _, ⟨{
    iface7 := third.ifcAfter, iface8 := fourth.ifcAfter, s₇ := third.socketsAfter, s₈ := fourth.socketsAfter
    serverClosed := closedSockets.tcp, lastFin := third.frame, lastAck := fourth.frame
    closeServer := close, poll₇ := third.poll, poll₈ := fourth.poll, poll₉ := poll }⟩, ⟨{
    serverRow := loopbackNormalReportDrainedRow closed
    clientRow := loopbackPureAckSentRow receiver
    serverEntry := { a.serverEntry with room := 0#usize }
    clientEntry := a.clientEntry
    table := {
      quiet := fourth.quiet
      ifaceNow := fourth.now
      unchanged := fourth.changed
      config := fourth.config
      udpError := (congrArg (fun u => u.udp.send_error) (fourth.udp.trans third.udp)).trans table.udpError
      noUdp := (congrArg NoUdpSocket (fourth.udp.trans third.udp)).mpr table.noUdp
      rows := rfl
      entries
      count := (congrArg UScalar.val (fourth.count.trans third.count)).trans table.count
      clock := fourth.hostClock
      micros := fourth.hostMicros
      turn := fourth.hostTurn
      mtu := fourth.mtu.trans (third.mtu.trans table.mtu)
      owed := fourth.owed
      deferred := fourth.deferred
      prepared := fourth.prepared
      reportsOwed := rfl
      cookie := fourth.cookie.trans (third.cookie.trans table.cookie)
      tableNow := rfl
      input := rfl
      touched := rfl
      called := rfl
      reported := rfl
      pending := fourth.pending.trans third.pending
      room := fourth.room
      serverSlot := table.serverSlot
      serverMinted := table.serverMinted
      serverNamed := table.serverNamed
      serverTag := table.serverTag
      serverOpened := table.serverOpened.trans (congrArg some (kept.generation.trans (keeps (·.generation))).symm)
      serverGeneration := table.serverGeneration
      serverMint := by
        rw [show (loopbackLastAckPolledSockets fourth.socketsAfter closed receiver (spare.map Prod.fst) flows).tcp.set =
          ss.tcp.set from fourth.tcpSet.trans third.tcpSet]
        exact table.serverMint
      clientSlot := table.clientSlot
      clientMinted := table.clientMinted
      clientNamed := table.clientNamed
      clientTag := table.clientTag
      clientOpened := table.clientOpened.trans (congrArg some received.generation.symm)
      spareQuiet := table.spareQuiet }
    closed := closedState
    owned := (kept.ownership.trans (keeps (·.orphaned))).trans a.server.owned
    finished := (kept.recvFin.trans (keeps (·.incarnation.recv.fin))).trans a.serverFin.2
    serverSends := kept.sendCapacity (keeps (·.send_buffer) ▸ a.serverSends)
    serverRuns := kept.early.trans (keeps (·.early)) ▸ a.serverRuns
    holds := {
      start := (congrArg ring.Ring.start serverRing).trans a.holds.start
      length := (congrArg ring.Ring.len serverRing).trans a.holds.length
      ring := by rw [show (loopbackNormalReportDrainedRow closed).recv_buffer = _ from serverRing]; exact a.holds.ring
      octets := by rw [show (loopbackNormalReportDrainedRow closed).recv_buffer = _ from serverRing]; exact a.holds.octets }
    recvCapacity := by
      rw [show (loopbackNormalReportDrainedRow closed).recv_buffer = _ from serverRing]
      exact a.server.recvCapacity
    serverNow := (kept.now.trans (keeps (·.now))).trans a.server.now
    serverOwes := closedOwes
    serverReset := quiet.1
    serverReports := rfl
    serverSent := closedFin
    sendEmpty := kept.sendEmpty
    sendRing := kept.sendRing
    clientWaits := received.state
    clientRing := by
      rw [show (loopbackPureAckSentRow receiver).send_buffer = _ from received.sendRing]
      exact a.client.sendRing }⟩⟩

#print axioms row_closes_runs

end StackGlue.Poll.TcpLoopback
