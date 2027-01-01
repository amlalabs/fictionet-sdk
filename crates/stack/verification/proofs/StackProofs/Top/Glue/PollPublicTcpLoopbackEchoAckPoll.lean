import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoAckHost
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoFirstPoll
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoSchedule
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeSynIngress
import TcpLayer.Top.Wake.Far

/-! # Public echo data arrival and exact pure ACK emission in the same poll -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpEffect

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {im : _root_.Ip.Calls.IpMemory}

namespace StackGlue.Poll

local notation:max "wireBytes" l:max => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

private abbrev udpSockMem := vecUdpSocketsMemory .Off

/-- The incoming data frame for either side of the loopback echo. -/
structure LoopbackTcpEchoDataFrame (pkt : Slice U8) (datagram : FictionetSpec.Ip.Ipv4Datagram) : Prop where
  length : pkt.length = 46
  encoding : FictionetSpec.Ip.Ipv4Encodes datagram (wireBytes pkt.val)
  ihl : datagram.header.ihl.toNat = 5
  total : datagram.header.totalLength.toNat = 46
  tos : datagram.header.tos.toNat = 0
  mf : datagram.header.mf = false
  offset : datagram.header.fragmentOffset.toNat = 0
  protocol : datagram.header.protocol.toNat = 6
  source : datagram.header.src.toNat = bareIpLoopbackCidr.address.val
  destination : datagram.header.dst.toNat = bareIpLoopbackCidr.address.val
  ack : (TcpProtoSpec.parseHeader datagram.payload).flags.ack = true

/-- The first poll's emitted frame supplies every exact IPv4 data input field. -/
theorem LoopbackTcpEchoFirstPoll.dataFrame
    {ifc : ifaceOn! lm im} {ss : AppVecSockets} {hClient : sockets.TcpHandle}
    {server client : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    {clientPort serverPort : U16} {clientSeq serverSeq : U64} {window : U16}
    (first : LoopbackTcpEchoFirstPoll ifc ss hClient server client extra clientPort serverPort clientSeq serverSeq window) :
    LoopbackTcpEchoDataFrame first.frame first.datagram :=
  ⟨first.frameLength, first.ipv4, first.ihl, first.total, first.tos, first.mf,
    first.offset, first.protocol, first.source, first.destination, encoded_ack first.payload⟩

/-- Receive-side row order shared by the server and client ACK polls. -/
def loopbackEchoAckRows (clientAck : Bool) (receiver peer : LoopbackTcpRow) (extra : Option LoopbackTcpRow) :=
  if clientAck then loopbackTcpRowsOf peer receiver extra else loopbackTcpRowsOf receiver peer extra

/-- The public data-arrival poll emits a single IPv4 pure ACK and reaches the
actual rows issued by TCP receive and sent bookkeeping. -/
structure LoopbackTcpEchoAckPoll
    (ifc : ifaceOn! lm im) (ss : AppVecSockets) (pkt : Slice U8)
    (clientAck : Bool) (receiver peer : LoopbackTcpRow) (extra : Option LoopbackTcpRow) (window : U16 := 8186#u16) where
  ifcAfter : ifaceOn! lm im
  socketsAfter : AppVecSockets
  frame : Slice U8
  datagram : FictionetSpec.Ip.Ipv4Datagram
  sequence : U32
  acknowledgment : U32
  poll : iface.InterfaceOf.poll lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
    ifc loopbackZeroInstant ⟨[pkt], none⟩ ss =
      ok (.SocketStateChanged, ifcAfter, ⟨[frame], none⟩, socketsAfter)
  quiet : BareIpLoopbackStackQuiet ifcAfter.stack
  /-- Nothing went inside the host in this poll. -/
  turns : ifcAfter.local_turns = 0#u8
  receivedHost : AppVecTcpHost
  received : ∀ seg : Slice U8, seg.val = pkt.val.drop 20 →
    Tcp.take vecTcpMemory ss.tcp.host (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
      seg .Taken 0#u8 0#u64 ss.tcp.host.device_mtu = ok (.Row (loopbackEchoAckSlot clientAck), receivedHost)
  readback : LoopbackTcpEchoPollReadback ifc ifcAfter ss socketsAfter receivedHost
  rows : socketsAfter.tcp.host.rows = loopbackEchoAckRows clientAck (loopbackPureAckSentRow receiver) peer extra
  owed : socketsAfter.tcp.host.owed_len = 0#usize
  deferred : socketsAfter.tcp.host.deferred_mask = 0#u8
  reports : socketsAfter.tcp.host.reports_owed = false
  mtu : socketsAfter.tcp.host.device_mtu = 1500#u32
  clock : socketsAfter.tcp.host.clock = 0#u64
  turn : socketsAfter.tcp.host.turn = loopbackEchoAfterAckTurn clientAck extra
  seqWire : seq.wire receiver.incarnation.send.max = ok sequence
  ackWire : seq.wire receiver.incarnation.recv.next = ok acknowledgment
  frameLength : frame.length = 40
  ipv4 : FictionetSpec.Ip.Ipv4Encodes datagram (wireBytes frame.val)
  ihl : datagram.header.ihl.toNat = 5
  total : datagram.header.totalLength.toNat = 40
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
    (TcpSegmentRfc.netOf receiver.incarnation.ends.network)
    (TcpSegmentRfc.segOf (loopbackEchoAckOutgoing receiver sequence acknowledgment window) [] [])

private theorem quiet_at (host : AppVecTcpHost) (row : LoopbackTcpRow) (slot : Usize)
    (lookup : host.rows.slice.val[slot.val]? = some row) (clock : host.clock = 0#u64)
    (wake : 0#u64 < row.incarnation.timers.wake) (owes : row.owes = false) :
    Tcp.offer vecTcpMemory host slot 0#u64 = ok (none, host) :=
  loopback_tcp_row_prepare_quiet_at host row slot lookup (loopback_restore_tcp_row host.rows slot row lookup)
    clock wake owes

private theorem quiet_third_row (host : AppVecTcpHost) (clientAck : Bool) (receiver peer : LoopbackTcpRow)
    (extra : Option LoopbackTcpRow) (rows : host.rows = loopbackEchoAckRows clientAck receiver peer extra)
    (clock : host.clock = 0#u64)
    (quiet : ∀ spare, extra = some spare → 0#u64 < spare.incarnation.timers.wake ∧ spare.owes = false)
    (someSpare : extra.isSome = true) : Tcp.offer vecTcpMemory host 2#usize 0#u64 = ok (none, host) := by
  cases extra with
  | none => cases someSpare
  | some spare =>
    have lookup : host.rows.slice.val[(2#usize).val]? = some spare := by rw [rows]; cases clientAck <;> rfl
    exact quiet_at host spare 2#usize lookup clock (quiet spare rfl).1 (quiet spare rfl).2

/-- Poll 2 (`clientAck = false`) and poll 4 (`clientAck = true`) share the same
public receive, quiet pull, selected native ACK write and egress path. -/
theorem bare_ip_loopback_tcp_echo_ack_poll {window : U16}
    (ifc : ifaceOn! lm im) (ss : AppVecSockets) (pkt : Slice U8)
    (datagram : FictionetSpec.Ip.Ipv4Datagram) (clientAck : Bool) (hostRx : AppVecTcpHost)
    (receiver peer : LoopbackTcpRow) (extra : Option LoopbackTcpRow)
    (incoming : LoopbackTcpEchoDataFrame pkt datagram)
    (take : ∀ seg : Slice U8, seg.val = pkt.val.drop 20 →
      Tcp.take vecTcpMemory ss.tcp.host (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
        seg .Taken 0#u8 0#u64 ss.tcp.host.device_mtu = ok (.Row (loopbackEchoAckSlot clientAck), hostRx))
    (fields : LoopbackTcpEchoAckFields receiver window)
    (quiet : BareIpLoopbackStackQuiet ifc.stack) (now : ifc.now = loopbackZeroInstant)
    (unchanged : ifc.changed = false) (synced : ss.config_gen = ifc.stack.config_gen)
    (udpErr : ss.udp.udp.send_error = none) (noUdp : NoUdpSocket ss.udp) (tcpCount : ss.tcp.count ≠ 0#usize)
    (pending : ss.tcp.pending = false) (room : ss.tcp.room_given = false)
    (rows : hostRx.rows = loopbackEchoAckRows clientAck receiver peer extra)
    (owed : hostRx.owed_len = 0#usize) (deferred : hostRx.deferred_mask = 0#u8)
    (reports : hostRx.reports_owed = false) (reportsBefore : ss.tcp.host.reports_owed = false) (clock : hostRx.clock = 0#u64)
    (fine : ss.tcp.host.micros = 0#u64) (fineRx : hostRx.micros = 0#u64)
    (turn : hostRx.turn = loopbackEchoAckTurn clientAck extra) (mtu : hostRx.device_mtu = 1500#u32)
    (peerWake : 0#u64 < peer.incarnation.timers.wake) (peerOwes : peer.owes = false)
    (spareQuiet : ∀ spare, extra = some spare → 0#u64 < spare.incarnation.timers.wake ∧ spare.owes = false)
    (cookie : ss.tcp.host.cookie_sent_at = none) :
    Nonempty (LoopbackTcpEchoAckPoll ifc ss pkt clientAck receiver peer extra window) := by
  let slot := loopbackEchoAckSlot clientAck
  let next := if clientAck then 2#usize else 1#usize
  let hostPrep := loopbackEchoAckPrepared hostRx receiver slot window
  have inc : slot + 1#usize = ok next := by
    cases clientAck with
    | false => exact StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl
    | true => exact StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl
  have lookup : hostRx.rows.slice.val[slot.val]? = some receiver := by
    rw [rows]
    cases clientAck <;> cases extra <;> rfl
  have choose (select : Tcp.offer vecTcpMemory hostRx slot 0#u64 = ok (some 20#usize, hostPrep)) :
      Tcp.choose_len vecTcpMemory hostRx 0#u64 = ok (some 20#usize, hostPrep) := by
    have third := quiet_third_row hostRx clientAck receiver peer extra rows clock spareQuiet
    cases clientAck with
    | false => exact loopback_echo_choose_ack hostRx hostPrep receiver peer extra false rows owed deferred turn third select
    | true => exact loopback_echo_choose_ack hostRx hostPrep peer receiver extra true rows owed deferred turn third select
  obtain ⟨sequence, acknowledgment, seqWire, ackWire, prep, nativeEmit⟩ :=
    loopback_echo_ack_host hostRx receiver slot next fields clock lookup inc choose
  let sent := loopbackPureAckSentRow receiver
  let serverAfter := if clientAck then peer else sent
  let clientAfter := if clientAck then sent else peer
  let hostAfter : AppVecTcpHost := { hostPrep with
    rows := loopbackTcpRowsOf serverAfter clientAfter extra
    turn := loopbackEchoAfterAckTurn clientAck extra
    prepared := .Nothing }
  have afterLayout : hostAfter.rows = loopbackEchoAckRows clientAck sent peer extra := by cases clientAck <;> rfl
  have nativeRows : alloc.vec.Vec.mk (hostRx.rows.slice.set_opt slot (some sent)) = hostAfter.rows := by
    rw [rows]
    cases clientAck <;> cases extra <;> apply alloc.vec.Vec.ext <;> rfl
  have nativeTurn : (if next < hostAfter.rows.slice.len then next else 0#usize) = hostAfter.turn := by
    cases clientAck <;> cases extra <;> rfl
  let segBytes := TcpProtoSpec.WireRoundTrip.encode (TcpSegmentRfc.netOf receiver.incarnation.ends.network)
    (TcpSegmentRfc.segOf (loopbackEchoAckOutgoing receiver sequence acknowledgment window) [] [])
  have emit (out : Slice U8) (outLen : out.length = (20#usize).val) : ∃ out' : Slice U8,
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit vecTcpMemory hostPrep 0#u64 out =
        ok (hostAfter, out') ∧ out'.length = (20#usize).val ∧ TcpSegmentRfc.tb out'.val = segBytes := by
    obtain ⟨out', run, len, body⟩ := nativeEmit out outLen
    let writeback (reached : alloc.vec.Vec LoopbackTcpRow) : AppVecTcpHost := { hostPrep with
      rows := reached
      turn := if next < reached.slice.len then next else 0#usize
      prepared := .Nothing }
    have finalWriteback : writeback hostAfter.rows = hostAfter := by unfold writeback; rw [nativeTurn]
    change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit vecTcpMemory hostPrep 0#u64 out =
      ok (writeback (alloc.vec.Vec.mk (hostRx.rows.slice.set_opt slot (some sent))), out') at run
    have result := run.trans (congrArg (fun reached => ok (writeback reached, out')) nativeRows)
    exact ⟨out', result.trans (congrArg (fun reached => ok (reached, out')) finalWriteback), len, body⟩
  have sentWake : 0#u64 < sent.incarnation.timers.wake := by
    change 0#u64 < receiver.incarnation.timers.wake
    rw [fields.wake]
    change 0 < seq.FAR.val
    rw [TcpLayerTop.far_eq]
    decide
  have sentOwes : sent.owes = false := rfl
  have postQuiet : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare
      vecTcpMemory hostAfter 0#u64 = ok (none, hostAfter) := by
    apply loopback_echo_prepare_after_ack hostAfter serverAfter clientAfter extra clientAck rfl owed deferred rfl rfl
    · have read : hostAfter.rows.slice.val[(0#usize).val]? = some serverAfter := by cases extra <;> rfl
      apply quiet_at hostAfter serverAfter 0#usize read clock
      · cases clientAck <;> assumption
      · cases clientAck <;> assumption
    · exact quiet_third_row hostAfter clientAck sent peer extra afterLayout clock spareQuiet
    · have read : hostAfter.rows.slice.val[(1#usize).val]? = some clientAfter := by cases extra <;> rfl
      apply quiet_at hostAfter clientAfter 1#usize read clock
      · cases clientAck <;> assumption
      · cases clientAck <;> assumption
  let received : AppVecSockets := { ss with
    tcp := { ss.tcp with host := hostRx, now := 0#u64, due_at := 0#u64, input := true, touched := true }
    arrived_changed := true }
  let pulled : AppVecSockets := { received with udp_quiet := true }
  let beforeFinish (due : U64) : AppVecSockets :=
    { pulled with tcp := { pulled.tcp with host := hostAfter, now := 0#u64, due_at := due, input := false, touched := true } }
  let socketsAfter (due : U64) : AppVecSockets :=
    { beforeFinish due with
      tcp := { (beforeFinish due).tcp with touched := false, called := false, reported := false }
      arrived_changed := false }
  have prePull := bare_ip_loopback_pull_phase_quiet ifc (tableClocked ss 0#u64) quiet reportsBefore udpErr noUdp
  have receive := bare_ip_loopback_receive_one_tcp_frame ifc { tableClocked ss 0#u64 with udp_quiet := true } pkt datagram (.Row slot) hostRx quiet tcpCount
    (by rw [incoming.length]; decide) (by rw [incoming.length]; decide) incoming.encoding incoming.ihl
    (by rw [incoming.total, incoming.length]) incoming.tos incoming.mf incoming.offset incoming.protocol
    incoming.source incoming.destination (ack_frame_answers_at_once incoming.encoding incoming.ihl incoming.ack cookie) take
  have pull := bare_ip_loopback_pull_phase_quiet ifc { received with udp_quiet := true } quiet reports udpErr noUdp
  have finish (due : U64) := finish_egress_poll_no_pending (beforeFinish due) rfl room pending noUdp.leaving
  obtain ⟨due, ip, frame, ackIp, egress, afterQuiet, frameLen, ipEncoding, ihl, total, tos, id, df, mf,
      offset, ttl, proto, source, dest, options, payload⟩ :=
    bare_ip_loopback_egress_one_tcp_frame ifc pulled socketsAfter hostPrep hostAfter
      loopbackHdr20IpSend 20#usize 40#usize segBytes true
      quiet rfl rfl rfl (by simp [loopbackHdr20IpSend]) rfl rfl (by decide) (by decide)
      (StackDifftest.usize_add_eq 20#usize 20#usize 40#usize rfl) (by decide) prep emit deferred reports postQuiet
      fun due => ⟨_, finish due⟩
  let ifcAfter : ifaceOn! lm im := { ifc with local_turns := 0#u8, stack := { ifc.stack with ip := ip, turn := .Second } }
  have poll := bare_ip_loopback_poll_synced ifc ifc ifc ifcAfter ⟨[pkt], none⟩ ⟨[], none⟩ ⟨[frame], none⟩
    ss { tableClocked ss 0#u64 with udp_quiet := true } { received with udp_quiet := true } pulled (socketsAfter due) true true
    .SocketStateChanged quiet now unchanged synced fine prePull receive pull egress
  exact ⟨{
    ifcAfter := ifcAfter
    socketsAfter := socketsAfter due
    frame := frame
    datagram := ackIp
    sequence := sequence
    acknowledgment := acknowledgment
    poll := poll
    quiet := afterQuiet
    turns := rfl
    receivedHost := hostRx
    received := take
    readback := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, room, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        fineRx⟩
    rows := afterLayout
    owed := owed
    deferred := deferred
    reports := reports
    mtu := mtu
    clock := clock
    turn := rfl
    seqWire := seqWire
    ackWire := ackWire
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

#print axioms LoopbackTcpEchoFirstPoll.dataFrame
#print axioms bare_ip_loopback_tcp_echo_ack_poll

end StackGlue.Poll
