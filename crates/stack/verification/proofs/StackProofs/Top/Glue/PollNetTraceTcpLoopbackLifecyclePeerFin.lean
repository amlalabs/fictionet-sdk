import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecyclePeerFinClient
import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecyclePeerFinServer
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinAckTakenPoll
import StackProofs.Top.Glue.PollPublicTcpLoopbackLift
import TcpLayer.Top.Wake.Far

/-! # The client closes while six octets lie unread at the server

Three public polls on the loopback. The first sends the client's FIN. In the second the server
takes it behind the unread octets, goes to CLOSE-WAIT and acknowledges it. In the third the client
takes that ACK and goes to FIN-WAIT-2, and nothing is sent. The octets stay where they were. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv TcpLayerTopDataRing TcpEffect

set_option autoImplicit false

namespace StackGlue.Poll.TcpLoopback

/-- A settled row has sent its SYN, so what it sends next is past the first cycle of numbers. -/
private theorem RowBetween.past_first_cycle {row : LoopbackTcpRow} {state : conn.State} {localPort remotePort : U16}
    {una recvNext : U64} {window room : Nat} (r : RowBetween row state localPort remotePort una recvNext window room) :
    2 ^ 32 ≤ una.val := by
  have cycle := r.issCycle
  have past := r.pastIss
  change row.incarnation.send.iss.val < row.incarnation.send.una.val at past
  rw [seq.CYCLE_val] at cycle
  rw [r.sendUna] at past
  omega

/-- The close empties the room mark of the client's entry and leaves the others. -/
private theorem entries_after_close (entries : alloc.vec.Vec sockets.TcpEntry) (server client changed : sockets.TcpEntry)
    (extra : Option sockets.TcpEntry) (before : entries.val = loopbackEntriesList server client extra) :
    (alloc.vec.Vec.mk (entries.slice.set_opt 1#usize (some changed))).val =
      loopbackEntriesList server changed extra := by
  change (entries.slice.set_opt 1#usize (some changed)).val = _
  rw [Slice.set_opt_val_eq]
  change (entries.val.set_opt 1 (some changed)) = _
  rw [before]
  cases extra <;> rfl

/-- The client's FIN behind six unread octets, on two rows and on three. -/
theorem peer_fin_runs : PeerFinRuns := by
  intro server client serverPort clientPort spare i ss distinct a
  have t := a.table
  have s := a.server
  have c := a.client
  have spareQuiet : ∀ row, spare.map Prod.fst = some row → 0#u64 < row.incarnation.timers.wake ∧ row.owes = false := by
    intro row at_
    cases spare with
    | none => cases at_
    | some pair =>
      have quiet := t.spareQuiet pair.1 pair.2 rfl
      cases at_
      exact ⟨quiet.2.2.1, quiet.2.1⟩
  have listens : ∀ row, spare.map Prod.fst = some row → row.incarnation.state = .Listen := by
    intro row at_
    cases spare with
    | none => cases at_
    | some pair =>
      cases at_
      exact (t.spareQuiet pair.1 pair.2 rfl).1
  have far : 0#u64 < seq.FAR := by
    change 0 < seq.FAR.val
    rw [TcpLayerTop.far_eq]
    decide
  have entryAt : ss.tcp.entries.val[1]? = some a.clientEntry := by
    rw [t.entries]
    cases spare <;> rfl
  have lookup : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ss.tcp client = ok (.Ok 1#usize) :=
    row_of_named_entry ss.tcp client 1#usize a.clientEntry
      (by rw [t.clientSlot]; exact UScalar.eq_of_val_eq (by scalar_tac)) entryAt t.clientTag
  -- the close and the poll that sends the FIN
  obtain ⟨first⟩ := bare_ip_loopback_tcp_client_close_poll ss t.quiet t.rows t.room client a.clientEntry entryAt lookup
    c.state c.owned a.clientFin.1 c.reports (c.fin_ready (by decide) a.clientBound a.clientEmpty a.clientHot) t.clock t.micros t.tableNow
    (.inr t.turn) t.owed t.deferred t.reportsOwed c.retransmitTimer (a.clientWaits ▸ far) (c.idleTimer ▸ far) c.rto
    s.wake s.owes spareQuiet t.pending t.ifaceNow t.unchanged t.config t.udpError t.noUdp
  have frame := first.sentReadback
  -- the server takes it and acknowledges it
  have clientCycle := c.past_first_cycle
  have serverCycle := s.past_first_cycle
  have count : ss.tcp.count ≠ 0#usize := by
    intro zero
    have two := t.count
    rw [zero] at two
    change 0 = _ at two
    omega
  have serverEnds : a.serverRow.incarnation.ends =
      { network := loopbackFinalAckNet
        local_port := a.clientRow.incarnation.ends.remote_port
        remote_port := a.clientRow.incarnation.ends.local_port } := by
    rw [c.ends]
    exact s.ends
  obtain ⟨receiver, received, readback, ⟨second⟩⟩ :=
    bare_ip_loopback_tcp_second_close_poll_from_first first
      (s.fin_receive_ready a.serverFin.1 a.serverFin.2 a.serverBound clientCycle a.clientBound) (s.before_fin a.serverFin.1 a.holds)
      first.clock (first.cookie.trans t.cookie) (congrArg conn.Ends.network c.ends) serverEnds
      ((congrArg seq.wire (s.received.trans c.sendNext.symm)).trans first.sequenceWire)
      ((congrArg seq.wire (s.sendUna.trans c.received.symm)).trans first.acknowledgmentWire)
      (by rw [first.count]; exact count) first.turn first.reports s.reports first.now first.changed first.config
      (by rw [first.udp]; exact t.udpError) (by rw [first.udp]; exact t.noUdp) spareQuiet 8179#u16
  -- the client takes the ACK
  have sentAt : first.sent.incarnation.send.max.val = a.clientSeq.val + 1 :=
    frame.step.trans (congrArg (fun position : U64 => position.val + 1) c.sendNext)
  have sentUna : first.sent.incarnation.send.una = a.clientSeq := frame.una.trans c.sendUna
  have sentRecv : first.sent.incarnation.recv.next = a.serverSeq := by rw [frame.row]; exact c.received
  have nextAt : receiver.incarnation.recv.next = first.sent.incarnation.send.max :=
    UScalar.eq_of_val_eq (received.next.trans (by rw [s.received, sentAt]))
  have sequence : seq.wire first.sent.incarnation.recv.next = ok second.sequence := by
    rw [sentRecv, ← s.sendMax, ← received.sendMax]
    exact second.seqWire
  have acknowledgment : seq.wire first.sent.incarnation.send.max = ok second.acknowledgment := by
    rw [← nextAt]
    exact second.ackWire
  have receiverEnds := readback.arrival.ends.trans s.ends
  have clientEnds : first.sent.incarnation.ends =
      { network := loopbackFinalAckNet, local_port := clientPort, remote_port := serverPort } := by
    rw [frame.row]
    exact c.ends
  obtain ⟨after, flows, _, _, _, _, _, ack, ingress⟩ :=
    bare_ip_loopback_tcp_first_fin_ack_ingress_of_sockets_with_quiet second second.socketsAfter
      (loopbackPureAckSentRow receiver) clientPort serverPort second.rows
      (congrArg conn.Ends.local_port receiverEnds) (congrArg conn.Ends.local_port receiverEnds)
      (congrArg conn.Ends.remote_port receiverEnds) (congrArg conn.Ends.network receiverEnds)
      frame.state clientEnds distinct listens (c.prediction frame first.sentWake (by decide))
      (c.advancing frame a.clientBound a.serverBound) (by rw [frame.row]; exact c.sendEmpty) second.clock
      (second.cookie.trans (first.cookie.trans t.cookie)) (by rw [second.count, first.count]; exact count)
      sequence
      (loopback_lift_same _ _ (by rw [sentRecv]; exact serverCycle) (by rw [sentRecv]; have := a.serverBound; omega) sequence)
      (loopback_lift_next _ _ _ (by rw [sentUna]; have := a.clientBound; omega) (by rw [sentUna]; exact sentAt)
        acknowledgment)
  have ack := ack (c.quiet_input frame rfl a.clientHot a.clientWaits a.clientCalm first.sentWake)
  have serverAfter := s.close_wait received readback first.sent.incarnation.send.max (by rw [sentAt])
  have clientAfter := c.fin_wait_two frame ack first.sent.incarnation.send.max rfl
  have quiet := ack.quiet
  obtain ⟨last⟩ := bare_ip_loopback_tcp_fin_ack_taken_poll _ ingress rfl second.clock second.hostMicros second.hostTurn
      second.owed
    second.deferred (by change (second.socketsAfter.tcp.host.reports_owed || after.reports.pending) = false
                        rw [second.reports, ack.noReports]; rfl) second.prepared
    { quiet with }
    serverAfter.wake serverAfter.owes spareQuiet second.quiet second.pending second.room second.now second.changed
    second.config second.hostMicros
        (by rw [second.udp, first.udp]; exact t.udpError) (by rw [second.udp, first.udp]; exact t.noUdp)
    second.reports second.udpQuiet
  refine ⟨{ second.ifcAfter with local_turns := 0#u8 }, last.socketsAfter, ⟨{
    iface4 := first.ifcAfter
    iface5 := second.ifcAfter
    s₄ := first.socketsAfter
    s₅ := second.socketsAfter
    clientClosed := first.closed.tcp
    fin := first.frame
    finAck := second.frame
    closeClient := first.close
    poll₄ := by
      have run := first.poll
      rw [first.closedSockets] at run
      exact run
    poll₅ := second.poll
    poll₆ := last.poll }⟩, ⟨{
    serverRow := loopbackPureAckSentRow receiver
    clientRow := { after with owes := false }
    serverEntry := a.serverEntry
    clientEntry := { a.clientEntry with room := 0#usize }
    serverSeq := a.serverSeq
    clientSeq := first.sent.incarnation.send.max
    clientFinAt := a.clientSeq
    table := ?_
    serverBound := a.serverBound
    clientBound := by rw [sentAt]; have := a.clientBound; omega
    finAt := sentAt
    server := serverAfter
    serverReports := received.reports.trans a.serverReports
    serverFin := ⟨readback.fin.trans a.serverFin.1, received.fin⟩
    serverWaits := (congrArg conn.Timers.time_wait readback.arrival.timers).trans a.serverWaits
    serverHot := readback.arrival.coldClear s.early s.warm
    serverSends := received.sendRing ▸ a.serverSends
    serverRuns := ⟨readback.arrival.early, readback.arrival.runs ▸ a.serverRuns.stored⟩
    holds := a.holds.close_wait received
    client := clientAfter
    clientFin := ⟨ack.fin.trans (frame.fin.trans (congrArg conn.Fin.Sent c.sendNext)),
      (congrArg conn.Receiving.fin ack.recv).trans (by rw [frame.row]; exact a.clientFin.2)⟩
    clientWaits := ack.timeWait
    clientEmpty := (congrArg (fun ring => ring.len) ack.recvRing).trans (by rw [frame.row]; exact a.clientEmpty) }⟩⟩
  have set_ := last.readback.tcpSet.trans (second.tcpSet.trans first.tcpSet)
  exact {
    quiet := last.quiet
    ifaceNow := second.now
    unchanged := second.changed
    config := last.readback.socketConfig.trans second.config
    udpError := by rw [last.readback.udp, second.udp, first.udp]; exact t.udpError
    noUdp := by rw [last.readback.udp, second.udp, first.udp]; exact t.noUdp
    rows := last.rows
    entries := by
      rw [last.readback.tcpEntries, second.entries, first.entriesWriteback]
      have same : first.clientEntry = a.clientEntry := Option.some.inj (first.clientEntryAt.symm.trans entryAt)
      rw [same]
      exact entries_after_close _ _ _ _ _ t.entries
    count := by rw [last.readback.tcpCount, second.count, first.count]; exact t.count
    clock := by rw [last.host]; exact second.clock
    micros := by rw [last.host]; exact second.hostMicros
    turn := by rw [last.host]; exact second.hostTurn
    mtu := by rw [last.host]; exact second.mtu.trans (first.mtu.trans t.mtu)
    owed := by rw [last.host]; exact second.owed
    deferred := by rw [last.host]; exact second.deferred
    prepared := last.readback.hostPrepared
    reportsOwed := by
      rw [last.host]
      change (second.socketsAfter.tcp.host.reports_owed || after.reports.pending) = false
      rw [second.reports, ack.noReports]
      rfl
    cookie := by rw [last.host]; exact second.cookie.trans (first.cookie.trans t.cookie)
    tableNow := last.readback.tcpNow
    input := last.readback.input
    touched := last.readback.touched
    called := last.readback.called
    reported := last.readback.reported
    pending := last.readback.pending.trans second.pending
    room := last.readback.room
    serverSlot := t.serverSlot
    serverMinted := t.serverMinted
    serverNamed := t.serverNamed
    serverTag := t.serverTag
    serverOpened := t.serverOpened.trans (congrArg some received.generation.symm)
    serverGeneration := t.serverGeneration
    serverMint := by rw [set_]; exact t.serverMint
    clientSlot := t.clientSlot
    clientMinted := t.clientMinted
    clientNamed := t.clientNamed
    clientTag := t.clientTag
    clientOpened := t.clientOpened.trans (congrArg some (ack.generation.trans (by rw [frame.row]; rfl)).symm)
    spareQuiet := t.spareQuiet }

#print axioms peer_fin_runs

end StackGlue.Poll.TcpLoopback
