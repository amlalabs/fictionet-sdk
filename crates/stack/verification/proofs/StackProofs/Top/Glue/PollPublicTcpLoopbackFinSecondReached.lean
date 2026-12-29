import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinSecondPoll
import StackProofs.Lemmas.StandardMessages

/-! # Compose the first native FIN receive with its actual public ACK -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => standardMessages

/-- The ACK planner, timer, and native checksum facts at the established
server before the client's first close frame arrives. -/
structure LoopbackFinPeerBeforeFields (row : LoopbackTcpRow) (unread : Usize := 0#usize) : Prop where
  past : row.incarnation.send.next ≠ row.incarnation.send.iss
  drained : row.incarnation.send.next = row.incarnation.send.una
  fin : row.incarnation.send.fin = .None
  keepAlive : row.incarnation.keep_alive_owed = .No
  resend : row.incarnation.resend = .No
  retry : row.flight.retry_end = 0#u64
  reset : row.reset = .None
  ackTimer : row.incarnation.timers.ack = seq.FAR
  persistTimer : row.incarnation.timers.persist = seq.FAR
  wake : 0#u64 < row.incarnation.timers.wake
  receiveShift : row.incarnation.agreed.receive_shift = 0#u8
  recvCap : row.recv_buffer.storage.val.length = 8192
  recvLen : row.recv_buffer.len = unread
  sendMss : row.incarnation.agreed.send_mss = 1460#u64
  warm : TcpLayerTopInv.coldTx row = false
  network : row.incarnation.ends.network = .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address
  checksum : TcpLayerTopInv.TxChecksumAndMtuOk row
  now : row.now = 0#u64

/-- Recover the exact native pure ACK inputs from the row returned by receive. -/
theorem loopback_fin_peer_ack_fields_of_receive {before after : LoopbackTcpRow}
    {room : Nat} {unread : Usize} (ready : LoopbackFinReceiveReady before room) (original : LoopbackFinPeerBeforeFields before unread)
    (received : LoopbackFinReceived before after) (readback : LoopbackFinOpenReadback before after)
    (window : U16 := 8185#u16) (edgeAt : room = window.val + 1 := by decide) :
    LoopbackFinPeerAckFields after window unread := by
  have arrival := readback.arrival
  have edge : after.incarnation.recv.edge.val = after.incarnation.recv.next.val + window.val := by
    rw [received.edge, received.next, ready.recvEdge, edgeAt]
    omega
  refine {
    state := received.state
    ackOwed := received.ack
    owes := received.owes
    past := by rw [received.sendNext, readback.iss]; exact original.past
    drained := by rw [received.sendNext, received.sendUna]; exact original.drained
    allAcked := by rw [received.sendMax, received.sendUna]; exact ready.sendDrained
    empty := by rw [received.sendRing]; exact ready.sendEmpty
    fin := readback.fin.trans original.fin
    keepAlive := arrival.keepAlive.trans original.keepAlive
    resend := arrival.resend.trans original.resend
    retry := by rw [arrival.flight]; exact original.retry
    reset := received.reset.trans original.reset
    idle := arrival.idle.trans ready.idle
    ackTimer := by rw [arrival.timers]; exact original.ackTimer
    persistTimer := by rw [arrival.timers]; exact original.persistTimer
    wake := by rw [arrival.timers]; exact original.wake
    receiveShift := by rw [received.agreed]; exact original.receiveShift
    edge := edge
    recvCap := by rw [received.recvRing]; exact original.recvCap
    recvLen := by rw [received.recvRing]; exact original.recvLen
    sendMss := by rw [received.agreed]; exact original.sendMss
    coldClear := arrival.coldClear original.warm
    stamps := by rw [received.agreed]; exact ready.stamps
    network := by rw [arrival.ends]; exact original.network
    checksum := arrival.checksum original.checksum
    now := arrival.now.trans original.now }

/-- The next public poll consumes the sole exact first FIN and emits the native
ACK. All ACK-ready fields come from the same reached native receive row. -/
theorem bare_ip_loopback_tcp_second_close_poll_from_first
    {ifc : ifaceOn! lm R0 MB0} {ss : AppVecSockets} {handle : sockets.TcpHandle}
    {server client : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    (first : LoopbackTcpFirstClosePoll ifc ss handle server client extra)
    {room : Nat} {unread : Usize}
    (ready : LoopbackFinReceiveReady server room) (original : LoopbackFinPeerBeforeFields server unread)
    (clock : first.socketsAfter.tcp.host.clock = 0#u64)
    (cookie : first.socketsAfter.tcp.host.cookie_sent_at = none)
    (net : client.incarnation.ends.network = loopbackFinalAckNet)
    (ends : server.incarnation.ends =
      { network := loopbackFinalAckNet
        local_port := client.incarnation.ends.remote_port
        remote_port := client.incarnation.ends.local_port })
    (sequenceAt : seq.wire server.incarnation.recv.next = ok first.sequence)
    (acknowledgmentAt : seq.wire server.incarnation.send.una = ok first.acknowledgment)
    (count : first.socketsAfter.tcp.count ≠ 0#usize)
    (turn : first.socketsAfter.tcp.host.turn = loopbackEchoClientTurn extra)
    (reportsBefore : first.socketsAfter.tcp.host.reports_owed = false)
    (serverReports : server.reports.pending = false)
    (now : first.ifcAfter.now = loopbackZeroInstant)
    (unchanged : first.ifcAfter.changed = false)
    (synced : first.socketsAfter.config_gen = first.ifcAfter.stack.config_gen)
    (udpErr : first.socketsAfter.udp.udp.send_error = none) (udpCount : first.socketsAfter.udp.count = 0#usize)
    (spareQuiet : ∀ spare, extra = some spare → 0#u64 < spare.incarnation.timers.wake ∧ spare.owes = false)
    (window : U16 := 8185#u16) (edgeAt : room = window.val + 1 := by decide)
    (fits : unread.val ≤ 8192 := by decide) (small : 8192 - unread.val < window.val + 1460 := by decide) :
    ∃ receiver, LoopbackFinReceived server receiver ∧ LoopbackFinOpenReadback server receiver ∧
      Nonempty (LoopbackTcpSecondClosePoll first.ifcAfter first.socketsAfter first.frame receiver first.sent extra window) := by
  obtain ⟨receiver, received, readback, receive⟩ :=
    bare_ip_loopback_tcp_peer_fin_ingress_with_readback first ready original.fin clock original.now
      original.wake cookie net ends sequenceAt acknowledgmentAt count
  have fields := loopback_fin_peer_ack_fields_of_receive ready original received readback window edgeAt
  have receiverReports : receiver.reports.pending = false := by rw [received.reports]; exact serverReports
  exact ⟨receiver, received, readback,
    bare_ip_loopback_tcp_second_close_poll first receiver receive fields turn original.now
      reportsBefore serverReports receiverReports now unchanged synced udpErr udpCount spareQuiet fits small⟩

#print axioms loopback_fin_peer_ack_fields_of_receive
#print axioms bare_ip_loopback_tcp_second_close_poll_from_first

end StackGlue.Poll
