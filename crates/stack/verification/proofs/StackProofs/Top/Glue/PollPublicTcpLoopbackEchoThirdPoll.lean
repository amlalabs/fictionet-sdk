import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoServerApplication
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoAckWire
import StackProofs.Lemmas.StandardMessages

/-! # The public echo reply after the native ACK advances the client's send sequence -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv TcpLayerTopDataRing TcpEffect

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => standardMessages
private abbrev udpSockMem := vecUdpSocketsMemory .Off

/-- Actual reply egress, with the exact first-window segment and the unchanged
client row returned by the native advancing ACK. -/
structure LoopbackTcpEchoThirdPoll (ifc : ifaceOn! lm R0 MB0) (ss : AppVecSockets) (pkt : Slice U8)
    (hostRx : AppVecTcpHost) (server client : LoopbackTcpRow) (extra : Option LoopbackTcpRow)
    (serverPort clientPort : U16) (serverSeq clientSeq : U64) where
  ifcAfter : ifaceOn! lm R0 MB0
  socketsAfter : AppVecSockets
  frame : Slice U8
  datagram : FictionetSpec.Ip.Ipv4Datagram
  pos : U32
  acknowledgment : U32
  tx : ring.Ring (alloc.vec.Vec U8)
  sent : LoopbackTcpRow
  endSeq : U64
  poll : iface.InterfaceOf.poll lm.mem bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
    ifc loopbackZeroInstant ⟨[pkt], none⟩ ss = ok (.SocketStateChanged, ifcAfter, ⟨[frame], none⟩, socketsAfter)
  quiet : BareIpLoopbackStackQuiet ifcAfter.stack
  readback : LoopbackTcpEchoPollReadback ifc ifcAfter ss socketsAfter hostRx
  rows : socketsAfter.tcp.host.rows = loopbackTcpRowsOf sent client extra
  turn : socketsAfter.tcp.host.turn = 1#usize
  owed : socketsAfter.tcp.host.owed_len = 0#usize
  deferred : socketsAfter.tcp.host.deferred_mask = 0#u8
  reports : socketsAfter.tcp.host.reports_owed = false
  mtu : socketsAfter.tcp.host.device_mtu = 1500#u32
  clock : socketsAfter.tcp.host.clock = 0#u64
  seqWire : seq.wire serverSeq = ok pos
  ackWire : seq.wire clientSeq = ok acknowledgment
  endPosition : endSeq.val = serverSeq.val + 6
  sentNext : sent.incarnation.send.next = endSeq
  sentMax : sent.incarnation.send.max = endSeq
  sentUna : sent.incarnation.send.una = serverSeq
  sentState : sent.incarnation.state = .Established
  sentFlight : RowFlightWf (runsLaw vecTcpStorageLaws) sent ∧ sent.flight.retry_end = 0#u64
  sentRing : sent.send_buffer = tx
  sentTxOrigin : sent.send_buffer.start = 0#usize
  sentTxLen : sent.send_buffer.len = 6#usize
  sentTxCapacity : ((bufLaw vecTcpStorageLaws).view sent.send_buffer.storage).length = 8192
  sentTxWf : RingWf (bufLaw vecTcpStorageLaws) sent.send_buffer
  txPayload : ringBytes (bufLaw vecTcpStorageLaws) tx = loopbackEchoPayload.val
  sentPreserved : LoopbackTcpEchoSentPreserved server sent
  sentAckOwed : sent.incarnation.ack_owed = false
  sentAckTimer : sent.incarnation.timers.ack = seq.FAR
  sentPersist : sent.incarnation.timers.persist = seq.FAR
  sentRetransmit : sent.incarnation.timers.retransmit =
    (if server.incarnation.ecn.timer_hold then seq.FAR else rtoMs server)
  sentQuiet : 0#u64 < sent.incarnation.timers.wake ∧ sent.owes = false
  dataFrame : LoopbackTcpEchoDataFrame frame datagram
  payload : datagram.payload = TcpProtoSpec.WireRoundTrip.encode
    (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
    (TcpSegmentRfc.segOf (loopbackEchoDataOutgoingWindow serverPort clientPort pos acknowledgment 8186#u16)
      [] loopbackEchoPayload.val)

private theorem quiet_at_row (host : AppVecTcpHost) (row : LoopbackTcpRow) (slot : Usize)
    (lookup : host.rows.slice.val[slot.val]? = some row) (clock : host.clock = 0#u64)
    (wake : 0#u64 < row.incarnation.timers.wake) (owes : row.owes = false) :
    Tcp.offer vecTcpMemory host slot 0#u64 = ok (none, host) :=
  loopback_tcp_row_prepare_quiet_at host row slot lookup (loopback_restore_tcp_row host.rows slot row lookup)
    clock wake owes

private theorem quiet_extra_row (host : AppVecTcpHost) (server client : LoopbackTcpRow)
    (extra : Option LoopbackTcpRow) (rows : host.rows = loopbackTcpRowsOf server client extra)
    (clock : host.clock = 0#u64)
    (quiet : ∀ spare, extra = some spare → 0#u64 < spare.incarnation.timers.wake ∧ spare.owes = false)
    (someSpare : extra.isSome = true) : Tcp.offer vecTcpMemory host 2#usize 0#u64 = ok (none, host) := by
  cases extra with
  | none => cases someSpare
  | some spare =>
    have lookup : host.rows.slice.val[(2#usize).val]? = some spare := by rw [rows]; rfl
    exact quiet_at_row host spare 2#usize lookup clock (quiet spare rfl).1 (quiet spare rfl).2

/-- The server's exact native application calls leave the reply queued. The
client's reached advancing ACK take then leads the actual third public poll
through the native reply transmit and a quiet scan at the same clock. -/
theorem bare_ip_loopback_tcp_echo_third_poll_from_take
    {ifc : ifaceOn! lm R0 MB0} {ss : AppVecSockets} {pkt : Slice U8}
    {serverReceive clientSent : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    (prev : LoopbackTcpEchoAckPoll ifc ss pkt false serverReceive clientSent extra)
    (hAccepted : sockets.TcpHandle) (scratch : Slice U8)
    (apps : LoopbackTcpEchoServerApplication prev.socketsAfter hAccepted (loopbackPureAckSentRow serverReceive)
      clientSent extra scratch)
    (hostRx : AppVecTcpHost) (clientAcked : LoopbackTcpRow)
    (take : ∀ seg : Slice U8, seg.val = prev.frame.val.drop 20 →
      Tcp.take_with_mtu vecTcpMemory apps.consumed.tcp.host (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
        seg .Taken false 0#u64 apps.consumed.tcp.host.device_mtu = ok (.Row 1#usize, hostRx))
    (serverPort clientPort : U16) (serverSeq clientSeq : U64)
    (fields : LoopbackTcpEchoInitialFields (loopbackEchoClearedReceive (loopbackPureAckSentRow serverReceive))
      serverPort clientPort serverSeq clientSeq 8186#u16)
    (rows : hostRx.rows = loopbackTcpRowsOf
      { loopbackEchoClearedReceive (loopbackPureAckSentRow serverReceive) with owes := true, send_buffer := apps.tx }
      clientAcked extra)
    (owed : hostRx.owed_len = 0#usize) (deferred : hostRx.deferred_mask = 0#u8)
    (reports : hostRx.reports_owed = false) (clock : hostRx.clock = 0#u64)
    (fine : hostRx.micros = 0#u64) (turn : hostRx.turn = 1#usize) (mtu : hostRx.device_mtu = 1500#u32)
    (now : ifc.now = loopbackZeroInstant) (unchanged : ifc.changed = false)
    (synced : ss.config_gen = ifc.stack.config_gen)
    (udpErr : ss.udp.udp.send_error = none) (udpCount : ss.udp.count = 0#usize)
    (tcpCount : ss.tcp.count ≠ 0#usize) (pending : ss.tcp.pending = false)
    (issEarlier : serverReceive.incarnation.send.iss.val < serverSeq.val)
    (timeWait : 0#u64 < serverReceive.incarnation.timers.time_wait)
    (idle : 0#u64 < serverReceive.incarnation.timers.idle) (rto : 0#u64 < rtoMs serverReceive)
    (clientWake : 0#u64 < clientAcked.incarnation.timers.wake) (clientOwes : clientAcked.owes = false)
    (spareQuiet : ∀ spare, extra = some spare → 0#u64 < spare.incarnation.timers.wake ∧ spare.owes = false) :
    Nonempty (LoopbackTcpEchoThirdPoll prev.ifcAfter apps.consumed prev.frame hostRx
      (loopbackEchoClearedReceive (loopbackPureAckSentRow serverReceive)) clientAcked extra
      serverPort clientPort serverSeq clientSeq) := by
  let server := loopbackEchoClearedReceive (loopbackPureAckSentRow serverReceive)
  let tx := apps.tx
  let queued : LoopbackTcpRow := { server with owes := true, send_buffer := tx }
  let plan : output.Plan := { seq := serverSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }
  let hostPrep : AppVecTcpHost := { hostRx with
    prepared := .Row 0#usize
    built := { plan := plan, header := 20#usize, window := 8186#u16 } }
  have quietClient : Tcp.offer vecTcpMemory hostRx 1#usize 0#u64 = ok (none, hostRx) := by
    apply quiet_at_row hostRx clientAcked 1#usize ?_ clock clientWake clientOwes
    rw [rows]
    cases extra <;> rfl
  have choose (select : Tcp.offer vecTcpMemory hostRx 0#usize 0#u64 = ok (some 26#usize, hostPrep)) :
      Tcp.choose_len vecTcpMemory hostRx 0#u64 = ok (some 26#usize, hostPrep) :=
    loopback_echo_choose_reply hostRx hostPrep queued clientAcked extra rows owed deferred turn quietClient
      (quiet_extra_row hostRx queued clientAcked extra rows clock spareQuiet) select
  have lookup : hostRx.rows.slice.val[(0#usize).val]? = some queued := by rw [rows]; cases extra <;> rfl
  have edge : queued.incarnation.recv.edge.val = queued.incarnation.recv.next.val + 8186 := by
    change server.incarnation.recv.edge.val = server.incarnation.recv.next.val + 8186
    rw [fields.sent.recvNextEq]
    exact fields.sent.recvEdge
  have window := loopback_echo_receive_window_field_8186 queued (arrive.ACK ||| arrive.PSH)
    fields.recvCap (Or.inl fields.recvLen) edge fields.sendMss fields.sent.receiveShift
    (by unfold arrive.ACK arrive.PSH arrive.SYN; decide)
  have build := loopback_echo_six_bytes_build_window 8186#u16 serverSeq fields.stampsOff fields.txWarm tx window
  obtain ⟨endSeq, sent, pos, acknowledgment, prep, posWire, ackWire, endVal, sentNext, sentMax, sentUna, sentState,
      sentFlight, sentRing, ackOwed, _, ackTimer, persist, sentRetrans, sentOwes, sentWake, preserved, nativeEmit⟩ :=
    loopback_echo_initial_data_host_readback hostRx server 0#usize 1#usize serverPort clientPort serverSeq clientSeq
      8186#u16 fields tx apps.txOrigin apps.txLen apps.txCapacity apps.txWf apps.txPayload build clock
      (StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl) lookup choose
  have awake : 0#u64 < sent.incarnation.timers.wake := sentWake timeWait idle (by
    rw [fields.wake]; change 0 < seq.FAR.val; rw [seq.FAR_val]; decide) rto
  have clears : sent.owes = false := by
    rw [sentOwes, decide_eq_false_iff_not]
    intro same
    rw [same] at endVal
    change serverReceive.incarnation.send.iss.val = serverSeq.val + 6 at endVal
    omega
  let hostAfter : AppVecTcpHost := { hostPrep with
    rows := loopbackTcpRowsOf sent clientAcked extra
    turn := 1#usize
    prepared := .Nothing }
  have writtenRows : alloc.vec.Vec.mk (hostRx.rows.slice.set_opt 0#usize (some sent)) = hostAfter.rows := by
    rw [rows]
    cases extra <;> apply alloc.vec.Vec.ext <;> rfl
  have writtenTurn : (if (1#usize : Usize) < hostAfter.rows.slice.len then 1#usize else 0#usize) = hostAfter.turn := by
    cases extra <;> rfl
  let segBytes := TcpProtoSpec.WireRoundTrip.encode
    (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
    (TcpSegmentRfc.segOf (loopbackEchoDataOutgoingWindow serverPort clientPort pos acknowledgment 8186#u16)
      [] loopbackEchoPayload.val)
  have emit (out : Slice U8) (outLen : out.length = (26#usize).val) : ∃ out' : Slice U8,
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit vecTcpMemory hostPrep 0#u64 out =
        ok (hostAfter, out') ∧ out'.length = (26#usize).val ∧ TcpSegmentRfc.tb out'.val = segBytes := by
    obtain ⟨out', run, len, body⟩ := nativeEmit out outLen
    let writeback (reached : alloc.vec.Vec LoopbackTcpRow) : AppVecTcpHost := { hostPrep with
      rows := reached
      turn := if (1#usize : Usize) < reached.slice.len then 1#usize else 0#usize
      prepared := .Nothing }
    have finalWriteback : writeback hostAfter.rows = hostAfter := by unfold writeback; rw [writtenTurn]
    change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit vecTcpMemory hostPrep 0#u64 out =
      ok (writeback (alloc.vec.Vec.mk (hostRx.rows.slice.set_opt 0#usize (some sent))), out') at run
    have result := run.trans (congrArg (fun reached => ok (writeback reached, out')) writtenRows)
    exact ⟨out', result.trans (congrArg (fun reached => ok (reached, out')) finalWriteback), len, body⟩
  have postQuiet : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      vecTcpMemory hostAfter 0#u64 = ok (none, hostAfter) := by
    apply loopback_echo_prepare_after_ack hostAfter sent clientAcked extra false rfl owed deferred rfl rfl
    · apply quiet_at_row hostAfter sent 0#usize ?_ clock awake clears
      cases extra <;> rfl
    · exact quiet_extra_row hostAfter sent clientAcked extra rfl clock spareQuiet
    · apply quiet_at_row hostAfter clientAcked 1#usize ?_ clock clientWake clientOwes
      cases extra <;> rfl
  let received : AppVecSockets := { apps.consumed with
    tcp := { apps.consumed.tcp with host := hostRx, now := 0#u64, due_at := 0#u64, input := true, touched := true }
    arrived_changed := true }
  let pulled : AppVecSockets := { received with udp_quiet := true }
  let beforeFinish : AppVecSockets :=
    { pulled with tcp := { pulled.tcp with host := hostAfter, now := 0#u64, input := false, touched := true } }
  let socketsAfter : AppVecSockets :=
    { beforeFinish with
      tcp := { beforeFinish.tcp with touched := false, called := false, reported := false }
      arrived_changed := false }
  have count : apps.consumed.tcp.count ≠ 0#usize := by
    rw [apps.consumedState]
    exact fun h => tcpCount (prev.readback.tcpCount ▸ h)
  have prePull := bare_ip_loopback_pull_phase_quiet prev.ifcAfter (tableClocked apps.consumed 0#u64) prev.quiet
    (by rw [apps.consumedState]; exact prev.reports)
    (by show apps.consumed.udp.udp.send_error = none; rw [apps.consumedState]; rw [prev.readback.udp]; exact udpErr)
    (by show apps.consumed.udp.count = 0#usize; rw [apps.consumedState]; rw [prev.readback.udp]; exact udpCount)
  have receive := bare_ip_loopback_receive_one_tcp_frame prev.ifcAfter { tableClocked apps.consumed 0#u64 with udp_quiet := true } prev.frame prev.datagram
    (.Row 1#usize) hostRx prev.quiet count (by rw [prev.frameLength]; decide) (by rw [prev.frameLength]; decide)
    prev.ipv4 prev.ihl (by rw [prev.total, prev.frameLength]) prev.tos prev.mf prev.offset prev.protocol
    prev.source prev.destination (ack_frame_answers_at_once prev.ipv4 prev.ihl (encoded_ack prev.payload)) take
  have pull := bare_ip_loopback_pull_phase_quiet prev.ifcAfter { received with udp_quiet := true } prev.quiet reports
    (by show apps.consumed.udp.udp.send_error = none; rw [apps.consumedState]; rw [prev.readback.udp]; exact udpErr)
    (by show apps.consumed.udp.count = 0#usize; rw [apps.consumedState]; rw [prev.readback.udp]; exact udpCount)
  have noRoom : beforeFinish.tcp.room_given = false := by show apps.consumed.tcp.room_given = false; rw [apps.consumedState]
  have noPend : beforeFinish.tcp.pending = false := by show apps.consumed.tcp.pending = false; rw [apps.consumedState]; exact prev.readback.pending.trans pending
  have finish := finish_egress_poll_no_pending beforeFinish rfl noRoom noPend
  obtain ⟨ip, frame, datagram, egress, afterQuiet, frameLen, ipEncoding, ihl, total, tos, _, _, mf,
      offset, _, proto, source, dest, _, payload⟩ :=
    bare_ip_loopback_egress_one_tcp_frame_multi prev.ifcAfter pulled socketsAfter hostPrep hostAfter sent clientAcked extra
      loopbackData26IpSend 26#usize 46#usize segBytes true (beforeFinish.arrived_changed || (beforeFinish.tcp.called || beforeFinish.tcp.reported))
      prev.quiet rfl rfl rfl (by simp [loopbackData26IpSend]) rfl rfl (by decide) (by decide)
      (StackDifftest.usize_add_eq 20#usize 26#usize 46#usize rfl) (by decide) prep emit rfl owed deferred reports postQuiet finish
  let ifcAfter : ifaceOn! lm R0 MB0 := { prev.ifcAfter with stack := { prev.ifcAfter.stack with ip := ip, turn := .Second } }
  have config : apps.consumed.config_gen = prev.ifcAfter.stack.config_gen := by
    rw [apps.consumedState]
    exact prev.readback.socketConfig.trans (synced.trans prev.readback.stackConfig.symm)
  have poll := bare_ip_loopback_poll_synced prev.ifcAfter prev.ifcAfter prev.ifcAfter ifcAfter
    ⟨[prev.frame], none⟩ ⟨[], none⟩ ⟨[frame], none⟩ apps.consumed { tableClocked apps.consumed 0#u64 with udp_quiet := true }
    { received with udp_quiet := true } pulled socketsAfter true true
    .SocketStateChanged prev.quiet (prev.readback.now.trans now) (prev.readback.changed.trans unchanged) config
    (by rw [apps.consumedState]; exact prev.readback.hostMicros) prePull receive pull egress
  exact ⟨{
    ifcAfter := ifcAfter
    socketsAfter := socketsAfter
    frame := frame
    datagram := datagram
    pos := pos
    acknowledgment := acknowledgment
    tx := tx
    sent := sent
    endSeq := endSeq
    poll := poll
    quiet := afterQuiet
    readback := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, noRoom, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        fine⟩
    rows := rfl
    turn := rfl
    owed := owed
    deferred := deferred
    reports := reports
    mtu := mtu
    clock := clock
    seqWire := posWire
    ackWire := ackWire
    endPosition := endVal
    sentNext := sentNext
    sentMax := sentMax
    sentUna := sentUna
    sentState := sentState
    sentFlight := sentFlight
    sentRing := sentRing
    sentTxOrigin := sentRing.symm ▸ apps.txOrigin
    sentTxLen := sentRing.symm ▸ apps.txLen
    sentTxCapacity := sentRing.symm ▸ apps.txCapacity
    sentTxWf := sentRing.symm ▸ apps.txWf
    txPayload := apps.txPayload
    sentPreserved := preserved
    sentAckOwed := ackOwed
    sentAckTimer := ackTimer
    sentPersist := persist
    sentRetransmit := sentRetrans
    sentQuiet := ⟨awake, clears⟩
    dataFrame := ⟨frameLen, ipEncoding, ihl, total, tos, mf, offset, proto, source, dest,
      encoded_ack payload⟩
    payload := payload }⟩

#print axioms bare_ip_loopback_tcp_echo_third_poll_from_take

end StackGlue.Poll
