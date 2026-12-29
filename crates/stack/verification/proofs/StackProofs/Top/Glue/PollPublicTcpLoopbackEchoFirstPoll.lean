import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoDataInitial
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoSchedule
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangePollOps
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeSynRows
import StackProofs.Lemmas.StandardMessages

/-! # The first public echo poll, from native client queueing to one exact frame -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv TcpLayerTopDataRing TcpEffect

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => standardMessages
local notation:max "wireBytes" l:max => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

private abbrev udpSockMem := vecUdpSocketsMemory .Off
private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

/-- Configuration, sockets and TCP host metadata preserved by a loopback echo poll. -/
structure LoopbackTcpEchoPollReadback
    (ifc ifcAfter : ifaceOn! lm R0 MB0) (ss socketsAfter : AppVecSockets)
    (hostAtSend : AppVecTcpHost) : Prop where
  now : ifcAfter.now = ifc.now
  changed : ifcAfter.changed = ifc.changed
  stackConfig : ifcAfter.stack.config_gen = ifc.stack.config_gen
  socketConfig : socketsAfter.config_gen = ss.config_gen
  tcpEntries : socketsAfter.tcp.entries = ss.tcp.entries
  tcpCount : socketsAfter.tcp.count = ss.tcp.count
  tcpNow : socketsAfter.tcp.now = 0#u64
  tcpDue : socketsAfter.tcp.due_at = 0#u64
  pending : socketsAfter.tcp.pending = ss.tcp.pending
  room : socketsAfter.tcp.room_given = false
  input : socketsAfter.tcp.input = false
  touched : socketsAfter.tcp.touched = false
  called : socketsAfter.tcp.called = false
  reported : socketsAfter.tcp.reported = false
  udp : socketsAfter.udp = ss.udp
  udpQuiet : socketsAfter.udp_quiet = true
  hostFlows : socketsAfter.tcp.host.flows = hostAtSend.flows
  hostCookie : socketsAfter.tcp.host.cookie_sent_at = hostAtSend.cookie_sent_at
  hostPrepared : socketsAfter.tcp.host.prepared = .Nothing
  tcpSet : socketsAfter.tcp.set = ss.tcp.set
  hostMicros : socketsAfter.tcp.host.micros = 0#u64

/-- Complete result of queueing the six octets and running the public poll that sends them, with the
window that the segment advertises. -/
structure LoopbackTcpEchoFirstPoll
    (ifc : ifaceOn! lm R0 MB0) (ss : AppVecSockets) (hClient : sockets.TcpHandle)
    (server client : LoopbackTcpRow) (extra : Option LoopbackTcpRow)
    (clientPort serverPort : U16) (clientSeq serverSeq : U64) (window : U16 := 8192#u16) where
  clientLookup : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ss.tcp hClient = ok (.Ok 1#usize)
  queued : AppVecSockets
  tx : ring.Ring (alloc.vec.Vec U8)
  sendSlice : sockets.tcp_data.TcpSockets.send_slice vecTcpSocketsMemory ss.tcp hClient
    loopbackEchoPayload = ok (.Ok 6#usize, queued.tcp)
  queuedSockets : queued = { ss with tcp := queued.tcp }
  queuedRows : queued.tcp.host.rows = loopbackTcpRowsOf server
    { client with owes := true, send_buffer := tx } extra
  queuedBytes : ringBytes (bufLaw vecTcpStorageLaws) tx = loopbackEchoPayload.val
  ifcAfter : ifaceOn! lm R0 MB0
  socketsAfter : AppVecSockets
  frame : Slice U8
  datagram : FictionetSpec.Ip.Ipv4Datagram
  pos : U32
  ack : U32
  endSeq : U64
  sent : LoopbackTcpRow
  poll : iface.InterfaceOf.poll lm.mem bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
    ifc loopbackZeroInstant ⟨[], none⟩ queued =
      ok (.SocketStateChanged, ifcAfter, ⟨[frame], none⟩, socketsAfter)
  quiet : BareIpLoopbackStackQuiet ifcAfter.stack
  readback : LoopbackTcpEchoPollReadback ifc ifcAfter ss socketsAfter ss.tcp.host
  rows : socketsAfter.tcp.host.rows = loopbackTcpRowsOf server sent extra
  hostOwed : socketsAfter.tcp.host.owed_len = 0#usize
  hostDeferred : socketsAfter.tcp.host.deferred_mask = 0#u8
  hostReports : socketsAfter.tcp.host.reports_owed = false
  hostMtu : socketsAfter.tcp.host.device_mtu = 1500#u32
  hostClock : socketsAfter.tcp.host.clock = 0#u64
  hostTurn : socketsAfter.tcp.host.turn = loopbackEchoClientTurn extra
  clientSeqWire : seq.wire clientSeq = ok pos
  serverSeqWire : seq.wire serverSeq = ok ack
  sentEnd : endSeq.val = clientSeq.val + 6
  sentNext : sent.incarnation.send.next = endSeq
  sentMax : sent.incarnation.send.max = endSeq
  sentUna : sent.incarnation.send.una = clientSeq
  sentState : sent.incarnation.state = .Established
  sentFlight : RowFlightWf (runsLaw vecTcpStorageLaws) sent ∧ sent.flight.retry_end = 0#u64
  sentRing : sent.send_buffer = tx
  sentTxOrigin : sent.send_buffer.start = 0#usize
  sentTxLen : sent.send_buffer.len = 6#usize
  sentTxCapacity : ((bufLaw vecTcpStorageLaws).view sent.send_buffer.storage).length = 8192
  sentTxWf : RingWf (bufLaw vecTcpStorageLaws) sent.send_buffer
  sentPreserved : LoopbackTcpEchoSentPreserved client sent
  sentAckOwed : sent.incarnation.ack_owed = false
  sentAckTimer : sent.incarnation.timers.ack = seq.FAR
  sentPersist : sent.incarnation.timers.persist = seq.FAR
  sentRetransmit : sent.incarnation.timers.retransmit =
    (if client.incarnation.ecn.timer_hold then seq.FAR else rtoMs client)
  sentQuiet : 0#u64 < sent.incarnation.timers.wake ∧ sent.owes = false
  frameLength : frame.length = 46
  ipv4 : FictionetSpec.Ip.Ipv4Encodes datagram (wireBytes frame.val)
  ihl : datagram.header.ihl.toNat = 5
  total : datagram.header.totalLength.toNat = 46
  tos : datagram.header.tos.toNat = 0
  id : datagram.header.identification.toNat = 0
  df : datagram.header.df = true
  mf : datagram.header.mf = false
  offset : datagram.header.fragmentOffset.toNat = 0
  ttl : datagram.header.ttl.toNat = 64
  protocol : datagram.header.protocol.toNat = 6
  source : datagram.header.src.toNat = bareIpLoopbackCidr.address.val
  destination : datagram.header.dst.toNat = bareIpLoopbackCidr.address.val
  options : datagram.header.options = []
  payload : datagram.payload = TcpProtoSpec.WireRoundTrip.encode
    (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
    (TcpSegmentRfc.segOf (loopbackEchoDataOutgoingWindow clientPort serverPort pos ack window) [] loopbackEchoPayload.val)

private theorem quiet_row (host : AppVecTcpHost) (row : LoopbackTcpRow) (slot : Usize)
    (lookup : host.rows.slice.val[slot.val]? = some row) (clock : host.clock = 0#u64)
    (wake : 0#u64 < row.incarnation.timers.wake) (owes : row.owes = false) :
    Tcp.offer vecTcpMemory host slot 0#u64 = ok (none, host) :=
  loopback_tcp_row_prepare_quiet_at host row slot lookup (loopback_restore_tcp_row host.rows slot row lookup)
    clock wake owes

private theorem quiet_spare (host : AppVecTcpHost) (server client : LoopbackTcpRow)
    (extra : Option LoopbackTcpRow) (rows : host.rows = loopbackTcpRowsOf server client extra)
    (clock : host.clock = 0#u64)
    (quiet : ∀ spare, extra = some spare → 0#u64 < spare.incarnation.timers.wake ∧ spare.owes = false)
    (someSpare : extra.isSome = true) : Tcp.offer vecTcpMemory host 2#usize 0#u64 = ok (none, host) := by
  cases extra with
  | none => cases someSpare
  | some spare =>
    have lookup : host.rows.slice.val[(2#usize).val]? = some spare := by rw [rows]; rfl
    exact quiet_row host spare 2#usize lookup clock (quiet spare rfl).1 (quiet spare rfl).2

/-- Queue exactly six application bytes on a client whose planner gives them all, then run the real
public poll with an empty receive device. Both table sizes emit one 46-byte frame with exact TCP
payload and leave the reached TCP host quiet at the same poll time. -/
theorem bare_ip_loopback_tcp_echo_send_poll
    (ifc : ifaceOn! lm R0 MB0) (ss : AppVecSockets) (hClient : sockets.TcpHandle)
    (server client : LoopbackTcpRow) (extra : Option LoopbackTcpRow)
    (clientPort serverPort : U16) (clientSeq serverSeq : U64)
    (window : U16) (fields : LoopbackTcpEchoSendFields client clientPort serverPort clientSeq serverSeq window)
    (owned : client.orphaned = false)
    (planned : ∀ tx : ring.Ring (alloc.vec.Vec U8), tx.len = 6#usize →
      output.Conn.plan bRef bMut eRef eMut { client with owes := true, send_buffer := tx } =
        ok (.Segment { seq := clientSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }))
    (fresh : (client.incarnation.cold_mask &&& TcpEffect.sentColdPayloadMask) ≠ 0#u8 →
      (client.incarnation.cold_mask &&& conn.COLD_IW) ≠ 0#u8 ∧
      (client.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8 ∧
      client.incarnation.congestion.cwnd ≥ 1460#u64)
    (build : ∀ tx : ring.Ring (alloc.vec.Vec U8),
      let plan : output.Plan := { seq := clientSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }
      output.Conn.build bRef bMut eRef eMut { client with owes := true, send_buffer := tx } plan =
        ok (some { plan := plan, header := 20#usize, window := window }))
    (quiet : BareIpLoopbackStackQuiet ifc.stack) (now : ifc.now = loopbackZeroInstant)
    (unchanged : ifc.changed = false) (synced : ss.config_gen = ifc.stack.config_gen)
    (udpErr : ss.udp.udp.send_error = none) (udpCount : ss.udp.count = 0#usize)
    (pending : ss.tcp.pending = false) (room : ss.tcp.room_given = false)
    (rows : ss.tcp.host.rows = loopbackTcpRowsOf server client extra)
    (lookup : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ss.tcp hClient = ok (.Ok 1#usize))
    (owed : ss.tcp.host.owed_len = 0#usize) (deferred : ss.tcp.host.deferred_mask = 0#u8)
    (reports : ss.tcp.host.reports_owed = false) (clock : ss.tcp.host.clock = 0#u64)
    (fine : ss.tcp.host.micros = 0#u64)
    (tcpNow : ss.tcp.now = 0#u64)
    (turn : ss.tcp.host.turn = loopbackEchoClientTurn extra) (mtu : ss.tcp.host.device_mtu = 1500#u32)
    (origin : client.send_buffer.start = 0#usize) (empty : client.send_buffer.len = 0#usize)
    (capacity : client.send_buffer.storage.val.length = 8192)
    (issEarlier : client.incarnation.send.iss.val < clientSeq.val)
    (timeWait : 0#u64 < client.incarnation.timers.time_wait)
    (idle : 0#u64 < client.incarnation.timers.idle)
    (rto : 0#u64 < rtoMs client)
    (serverWake : 0#u64 < server.incarnation.timers.wake) (serverOwes : server.owes = false)
    (spareQuiet : ∀ spare, extra = some spare → 0#u64 < spare.incarnation.timers.wake ∧ spare.owes = false) :
    Nonempty (LoopbackTcpEchoFirstPoll ifc ss hClient server client extra clientPort serverPort clientSeq serverSeq window) := by
  have sendBound : client.incarnation.send.una.val + 8192 + 4 + seq.CYCLE.val < seq.LIMIT.val := by
    rw [fields.sent.sendUna]
    exact fields.sent.seqBound
  obtain ⟨tx, sendNative, _, txOrigin, txLen, txCap, txWf, txBytes⟩ :=
    bare_ip_loopback_tcp_echo_client_queue_of_row ss hClient server client extra rows lookup room
      fields.sent.state fields.sent.sendFin owned origin empty capacity sendBound
      (fun closed => absurd fields.windowRoom (by rw [closed]; decide))
  rw [tcpCallClock, effNow_idle (by rw [tcpNow, clock])] at sendNative
  let clientQ : LoopbackTcpRow := { client with owes := true, send_buffer := tx }
  let hostQ : AppVecTcpHost := { ss.tcp.host with
    text_untimed := ss.tcp.host.text_untimed || TcpEffect.textUntimed clientQ
    rows := loopbackTcpRowsOf server clientQ extra }
  let queued : AppVecSockets := { ss with tcp := { ss.tcp with
    host := hostQ, due_at := 0#u64, input := true, touched := true, room_given := false } }
  let plan : output.Plan := { seq := clientSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }
  let hostPrep : AppVecTcpHost := { hostQ with
    prepared := .Row 1#usize
    built := { plan := plan, header := 20#usize, window := window } }
  have quietServerQ : Tcp.offer vecTcpMemory hostQ 0#usize 0#u64 = ok (none, hostQ) := by
    apply quiet_row hostQ server 0#usize ?_ clock serverWake serverOwes
    cases extra <;> rfl
  have choose (select : Tcp.offer vecTcpMemory hostQ 1#usize 0#u64 = ok (some 26#usize, hostPrep)) :
      Tcp.choose_len vecTcpMemory hostQ 0#u64 = ok (some 26#usize, hostPrep) :=
    loopback_echo_choose_client hostQ hostPrep server clientQ extra rfl owed deferred turn quietServerQ
      (quiet_spare hostQ server clientQ extra rfl clock spareQuiet) 26#usize select
  have lookupQ : hostQ.rows.slice.val[(1#usize).val]? = some clientQ := by cases extra <;> rfl
  have issBound : client.incarnation.send.iss.val < U64.max := by
    have hlim := fields.sent.seqBound
    rw [seq.CYCLE_val, seq.LIMIT_val] at hlim
    rw [U64.max_eq]
    omega
  obtain ⟨endSeq, sent, pos, ack, prep, posWire, ackWire, endVal, sentNext, sentMax, sentUna, sentState,
      sentFlight, sentRing, sentAckOwed, _, sentAck, sentPersist, sentRetrans, sentOwes, sentWake, preserved, nativeEmit⟩ :=
    loopback_echo_data_host_readback hostQ client 1#usize 2#usize clientPort serverPort
      clientSeq serverSeq window fields tx txOrigin txLen txCap txWf txBytes (planned tx txLen)
      (fun h => let ⟨a, b, c⟩ := fresh h; ⟨a, b, c, issBound⟩) (build tx) clock
      (StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl) lookupQ choose
  have awake : 0#u64 < sent.incarnation.timers.wake := sentWake timeWait idle (by
    rw [fields.wake]; change 0 < seq.FAR.val; rw [seq.FAR_val]; decide) rto
  have clears : sent.owes = false := by
    rw [sentOwes, decide_eq_false_iff_not]
    intro same
    rw [same] at endVal
    omega
  let hostAfter : AppVecTcpHost := { hostPrep with
    rows := loopbackTcpRowsOf server sent extra
    turn := loopbackEchoClientTurn extra
    prepared := .Nothing }
  have writtenRows : alloc.vec.Vec.mk (hostQ.rows.slice.set_opt 1#usize (some sent)) = hostAfter.rows := by
    cases extra with
    | none => rfl
    | some spare => apply alloc.vec.Vec.ext; rfl
  have writtenTurn : (if (2#usize : Usize) < hostAfter.rows.slice.len then 2#usize else 0#usize) =
      hostAfter.turn := by
    cases extra with
    | none => rfl
    | some spare => rfl
  let segBytes := TcpProtoSpec.WireRoundTrip.encode
    (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
    (TcpSegmentRfc.segOf (loopbackEchoDataOutgoingWindow clientPort serverPort pos ack window) [] loopbackEchoPayload.val)
  have emit (out : Slice U8) (outLen : out.length = (26#usize).val) : ∃ out' : Slice U8,
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit vecTcpMemory hostPrep 0#u64 out =
        ok (hostAfter, out') ∧ out'.length = (26#usize).val ∧ TcpSegmentRfc.tb out'.val = segBytes := by
    obtain ⟨out', run, len, body⟩ := nativeEmit out outLen
    let writeback (reached : alloc.vec.Vec LoopbackTcpRow) : AppVecTcpHost := { hostPrep with
      rows := reached
      turn := if (2#usize : Usize) < reached.slice.len then 2#usize else 0#usize
      prepared := .Nothing }
    have finalWriteback : writeback hostAfter.rows = hostAfter := by
      unfold writeback
      rw [writtenTurn]
    change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit vecTcpMemory hostPrep 0#u64 out =
      ok (writeback (alloc.vec.Vec.mk (hostQ.rows.slice.set_opt 1#usize (some sent))), out') at run
    have result := run.trans (congrArg (fun reached => ok (writeback reached, out')) writtenRows)
    exact ⟨out', result.trans (congrArg (fun reached => ok (reached, out')) finalWriteback), len, body⟩
  have postQuiet : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      vecTcpMemory hostAfter 0#u64 = ok (none, hostAfter) := by
    apply loopback_echo_prepare_after_client hostAfter server sent extra rfl owed deferred rfl rfl
    · apply quiet_row hostAfter server 0#usize ?_ clock serverWake serverOwes
      cases extra <;> rfl
    · exact quiet_spare hostAfter server sent extra rfl clock spareQuiet
    · apply quiet_row hostAfter sent 1#usize ?_ clock awake clears
      cases extra <;> rfl
  let pulled : AppVecSockets := { tableClocked queued 0#u64 with udp_quiet := true }
  let beforeFinish : AppVecSockets :=
    { pulled with tcp := { pulled.tcp with host := hostAfter, now := 0#u64, input := false, touched := true } }
  let socketsAfter : AppVecSockets :=
    { beforeFinish with
      tcp := { beforeFinish.tcp with touched := false, called := false, reported := false }
      arrived_changed := false }
  have pull := bare_ip_loopback_pull_phase_quiet ifc (tableClocked queued 0#u64) quiet reports udpErr udpCount
  have pull2 := bare_ip_loopback_pull_phase_quiet ifc pulled quiet reports udpErr udpCount
  have finish := finish_egress_poll_no_pending beforeFinish rfl rfl pending
  obtain ⟨ip, frame, datagram, egress, afterQuiet, frameLen, ipEncoding, ihl, total, tos, id, df, mf,
      offset, ttl, proto, source, dest, options, payload⟩ :=
    bare_ip_loopback_egress_one_tcp_frame_multi ifc pulled socketsAfter hostPrep hostAfter server sent extra
      loopbackData26IpSend 26#usize 46#usize segBytes false
      (beforeFinish.arrived_changed || (beforeFinish.tcp.called || beforeFinish.tcp.reported))
      quiet rfl rfl rfl (by simp [loopbackData26IpSend]) rfl rfl (by decide) (by decide)
      (StackDifftest.usize_add_eq 20#usize 26#usize 46#usize rfl) (by decide) prep emit rfl owed deferred reports postQuiet finish
  let ifcAfter : ifaceOn! lm R0 MB0 := { ifc with stack := { ifc.stack with ip := ip, turn := .Second } }
  have poll := bare_ip_loopback_poll_synced ifc ifc ifc ifcAfter ⟨[], none⟩ ⟨[], none⟩ ⟨[frame], none⟩
    queued pulled pulled pulled socketsAfter false true .SocketStateChanged quiet now unchanged synced fine
    pull (bare_ip_loopback_receive_empty ifc pulled) pull2 egress
  exact ⟨{
    clientLookup := lookup
    queued := queued
    tx := tx
    sendSlice := sendNative
    queuedSockets := rfl
    queuedRows := rfl
    queuedBytes := txBytes
    ifcAfter := ifcAfter
    socketsAfter := socketsAfter
    frame := frame
    datagram := datagram
    pos := pos
    ack := ack
    endSeq := endSeq
    sent := sent
    poll := poll
    quiet := afterQuiet
    readback := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        fine⟩
    rows := rfl
    hostOwed := owed
    hostDeferred := deferred
    hostReports := reports
    hostMtu := mtu
    hostClock := clock
    hostTurn := rfl
    clientSeqWire := posWire
    serverSeqWire := ackWire
    sentEnd := endVal
    sentNext := sentNext
    sentMax := sentMax
    sentUna := sentUna
    sentState := sentState
    sentFlight := sentFlight
    sentRing := sentRing
    sentTxOrigin := sentRing.symm ▸ txOrigin
    sentTxLen := sentRing.symm ▸ txLen
    sentTxCapacity := sentRing.symm ▸ txCap
    sentTxWf := sentRing.symm ▸ txWf
    sentPreserved := preserved
    sentAckOwed := sentAckOwed
    sentAckTimer := sentAck
    sentPersist := sentPersist
    sentRetransmit := sentRetrans
    sentQuiet := And.intro awake clears
    frameLength := frameLen
    ipv4 := ipEncoding
    ihl := ihl
    total := total
    tos := tos
    id := id
    df := df
    mf := mf
    offset := offset
    ttl := ttl
    protocol := proto
    source := source
    destination := dest
    options := options
    payload := payload }⟩

/-- Queue exactly six application bytes, then run the real public poll with an
empty receive device. Both table sizes emit one 46-byte frame with exact TCP
payload and leave the reached TCP host quiet at the same poll time. -/
theorem bare_ip_loopback_tcp_echo_first_poll
    (ifc : ifaceOn! lm R0 MB0) (ss : AppVecSockets) (hClient : sockets.TcpHandle)
    (server client : LoopbackTcpRow) (extra : Option LoopbackTcpRow)
    (clientPort serverPort : U16) (clientSeq serverSeq : U64)
    (fields : LoopbackTcpEchoInitialFields client clientPort serverPort clientSeq serverSeq)
    (owned : client.orphaned = false)
    (quiet : BareIpLoopbackStackQuiet ifc.stack) (now : ifc.now = loopbackZeroInstant)
    (unchanged : ifc.changed = false) (synced : ss.config_gen = ifc.stack.config_gen)
    (udpErr : ss.udp.udp.send_error = none) (udpCount : ss.udp.count = 0#usize)
    (pending : ss.tcp.pending = false) (room : ss.tcp.room_given = false)
    (rows : ss.tcp.host.rows = loopbackTcpRowsOf server client extra)
    (lookup : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ss.tcp hClient = ok (.Ok 1#usize))
    (owed : ss.tcp.host.owed_len = 0#usize) (deferred : ss.tcp.host.deferred_mask = 0#u8)
    (reports : ss.tcp.host.reports_owed = false) (clock : ss.tcp.host.clock = 0#u64)
    (fine : ss.tcp.host.micros = 0#u64)
    (tcpNow : ss.tcp.now = 0#u64)
    (turn : ss.tcp.host.turn = loopbackEchoClientTurn extra) (mtu : ss.tcp.host.device_mtu = 1500#u32)
    (origin : client.send_buffer.start = 0#usize) (empty : client.send_buffer.len = 0#usize)
    (capacity : client.send_buffer.storage.val.length = 8192)
    (issEarlier : client.incarnation.send.iss.val < clientSeq.val)
    (timeWait : 0#u64 < client.incarnation.timers.time_wait)
    (idle : 0#u64 < client.incarnation.timers.idle)
    (rto : 0#u64 < rtoMs client)
    (serverWake : 0#u64 < server.incarnation.timers.wake) (serverOwes : server.owes = false)
    (spareQuiet : ∀ spare, extra = some spare → 0#u64 < spare.incarnation.timers.wake ∧ spare.owes = false) :
    Nonempty (LoopbackTcpEchoFirstPoll ifc ss hClient server client extra clientPort serverPort clientSeq serverSeq) :=
  bare_ip_loopback_tcp_echo_send_poll ifc ss hClient server client extra clientPort serverPort clientSeq serverSeq
    8192#u16 fields.toLoopbackTcpEchoSendFields owned fields.planned
    (fun _ => ⟨fields.initial, fields.txWarm, fields.cwnd⟩)
    (loopback_echo_six_bytes_build_fast (sendSeq := clientSeq) fields.recvCap fields.recvLen fields.sent.recvEdge
      fields.sent.recvNextEq fields.sent.receiveShift fields.stampsOff fields.txWarm) quiet now
    unchanged synced udpErr udpCount pending room rows lookup owed deferred reports clock fine tcpNow turn mtu origin
    empty capacity issEarlier timeWait idle rto serverWake serverOwes spareQuiet

#print axioms bare_ip_loopback_tcp_echo_send_poll
#print axioms bare_ip_loopback_tcp_echo_first_poll

end StackGlue.Poll
