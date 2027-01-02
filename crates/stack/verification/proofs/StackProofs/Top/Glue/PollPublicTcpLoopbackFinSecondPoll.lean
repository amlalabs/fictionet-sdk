import StackProofs.Top.Glue.PollPublicTcpLoopbackFinPeerAck

/-! # Actual public receipt and ACK of the first FIN -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {im : _root_.Ip.Calls.IpMemory}

namespace StackGlue.Poll

local notation:max "wireBytes" l:max => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l
private abbrev udpSockMem := vecUdpSocketsMemory .Off

/-- The exact intermediate sockets returned by actual FIN ingress inside a poll,
which has set the table's clock to the stack's. -/
def loopbackPeerFinReceivedSockets (ss : AppVecSockets) (host : AppVecTcpHost) : AppVecSockets :=
  { ss with
    tcp := { ss.tcp with host, now := 0#u64, due_at := 0#u64, input := true, touched := true }
    arrived_changed := true }

/-- The public FIN receive poll and its matching native pure ACK. -/
structure LoopbackTcpSecondClosePoll (ifc : ifaceOn! lm im) (ss : AppVecSockets) (pkt : Slice U8)
    (receiver client : LoopbackTcpRow) (extra : Option LoopbackTcpRow) (window : U16 := 8185#u16) where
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
  rows : socketsAfter.tcp.host.rows = loopbackTcpRowsOf (loopbackPureAckSentRow receiver) client extra
  hostTurn : socketsAfter.tcp.host.turn = 1#usize
  entries : socketsAfter.tcp.entries = ss.tcp.entries
  tcpSet : socketsAfter.tcp.set = ss.tcp.set
  count : socketsAfter.tcp.count = ss.tcp.count
  clock : socketsAfter.tcp.host.clock = 0#u64
  tcpNow : socketsAfter.tcp.now = 0#u64
  cookie : socketsAfter.tcp.host.cookie_sent_at = ss.tcp.host.cookie_sent_at
  hostMicros : socketsAfter.tcp.host.micros = 0#u64
  mtu : socketsAfter.tcp.host.device_mtu = ss.tcp.host.device_mtu
  owed : socketsAfter.tcp.host.owed_len = 0#usize
  deferred : socketsAfter.tcp.host.deferred_mask = 0#u8
  prepared : socketsAfter.tcp.host.prepared = .Nothing
  reports : socketsAfter.tcp.host.reports_owed = false
  pending : socketsAfter.tcp.pending = false
  room : socketsAfter.tcp.room_given = false
  now : ifcAfter.now = loopbackZeroInstant
  changed : ifcAfter.changed = false
  config : socketsAfter.config_gen = ifcAfter.stack.config_gen
  udp : socketsAfter.udp = ss.udp
  udpQuiet : socketsAfter.udp_quiet = true
  seqWire : seq.wire receiver.incarnation.send.max = ok sequence
  ackWire : seq.wire receiver.incarnation.recv.next = ok acknowledgment
  packetLength : frame.length = 40
  ipv4 : FictionetSpec.Ip.Ipv4Encodes datagram (wireBytes frame.val)
  ihl : datagram.header.ihl.toNat = 5
  total : datagram.header.totalLength.toNat = 40
  tos : datagram.header.tos.toNat = 0
  mf : datagram.header.mf = false
  offset : datagram.header.fragmentOffset.toNat = 0
  protocol : datagram.header.protocol.toNat = 6
  source : datagram.header.src.toNat = bareIpLoopbackCidr.address.val
  destination : datagram.header.dst.toNat = bareIpLoopbackCidr.address.val
  payload : datagram.payload = TcpProtoSpec.WireRoundTrip.encode
    (TcpSegmentRfc.netOf receiver.incarnation.ends.network)
    (TcpSegmentRfc.segOf (loopbackEchoAckOutgoing receiver sequence acknowledgment window) [] [])

/-- Complete the real second public close poll once the exact receive has
returned its CloseWait row. It emits one pure ACK with the retained
window, with the client and optional listener unchanged. -/
theorem bare_ip_loopback_tcp_second_close_poll
    {ifc : ifaceOn! lm im} {ss : AppVecSockets} {handle : sockets.TcpHandle}
    {server client : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    (first : LoopbackTcpFirstClosePoll ifc ss handle server client extra)
    (receiver : LoopbackTcpRow)
    (receive : iface.ingress.InterfaceOf.receive_frames true false lm.mem im.mem bareIpLoopbackDevice
      vecTcpSocketsMemory udpSockMem first.ifcAfter loopbackZeroInstant ⟨[first.frame], none⟩ (tableClocked first.socketsAfter 0#u64) =
      ok (true, first.ifcAfter, ⟨[], none⟩,
        loopbackPeerFinReceivedSockets first.socketsAfter
          (loopbackPeerFinHost first.socketsAfter.tcp.host server receiver first.sent extra)))
    {window : U16} {unread : Usize} (fields : LoopbackFinPeerAckFields receiver window unread)
    (turn : first.socketsAfter.tcp.host.turn = loopbackEchoClientTurn extra)
    (clock : server.now = 0#u64)
    (reportsBefore : first.socketsAfter.tcp.host.reports_owed = false)
    (serverReports : server.reports.pending = false) (receivedReports : receiver.reports.pending = false)
    (now : first.ifcAfter.now = loopbackZeroInstant)
    (unchanged : first.ifcAfter.changed = false)
    (synced : first.socketsAfter.config_gen = first.ifcAfter.stack.config_gen)
    (udpErr : first.socketsAfter.udp.udp.send_error = none) (noUdp : NoUdpSocket first.socketsAfter.udp)
    (spareQuiet : ∀ spare, extra = some spare → 0#u64 < spare.incarnation.timers.wake ∧ spare.owes = false)
    (fits : unread.val ≤ 8192 := by decide) (small : 8192 - unread.val < window.val + 1460 := by decide) :
    Nonempty (LoopbackTcpSecondClosePoll first.ifcAfter first.socketsAfter first.frame receiver first.sent extra window) := by
  let hostRx := loopbackPeerFinHost first.socketsAfter.tcp.host server receiver first.sent extra
  let chosen := loopbackPeerFinAckPrepared hostRx receiver 0#usize window
  have row0 : hostRx.rows.slice.val[(0#usize).val]? = some receiver := by cases extra <;> rfl
  have quietExtra : extra.isSome = true → Tcp.offer vecTcpMemory hostRx 2#usize 0#u64 = ok (none, hostRx) := by
    cases extra with
    | none => intro impossible; cases impossible
    | some spare =>
      intro _
      have at2 : hostRx.rows.slice.val[(2#usize).val]? = some spare := rfl
      exact loopback_tcp_row_prepare_quiet_at hostRx spare 2#usize at2
        (loopback_restore_tcp_row hostRx.rows 2#usize spare at2) clock
        (spareQuiet spare rfl).1 (spareQuiet spare rfl).2
  have choose (select : Tcp.offer vecTcpMemory hostRx 0#usize 0#u64 = ok (some 20#usize, chosen)) :
      Tcp.choose_len vecTcpMemory hostRx 0#u64 = ok (some 20#usize, chosen) :=
    loopback_echo_choose_ack hostRx chosen receiver first.sent extra false rfl first.owed first.deferred
      turn quietExtra select
  obtain ⟨sequence, acknowledgment, seqWire, ackWire, prepare, emitRaw⟩ :=
    loopback_peer_fin_ack_host hostRx receiver 0#usize 1#usize fields clock row0
      (StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl) choose fits small
  let sent := loopbackPureAckSentRow receiver
  let hostAfter : AppVecTcpHost := { chosen with
    rows := loopbackTcpRowsOf sent first.sent extra
    turn := 1#usize
    reply_last := false
    prepared := .Nothing }
  let bytes := TcpProtoSpec.WireRoundTrip.encode (TcpSegmentRfc.netOf receiver.incarnation.ends.network)
    (TcpSegmentRfc.segOf (loopbackEchoAckOutgoing receiver sequence acknowledgment window) [] [])
  have emit (out : Slice U8) (len : out.length = 20) :
      ∃ out', Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit
        vecTcpMemory chosen 0#u64 out = ok (hostAfter, out') ∧
        out'.length = 20 ∧ TcpSegmentRfc.tb out'.val = bytes := by
    obtain ⟨out', run, length, raw⟩ := emitRaw out len
    refine ⟨out', ?_, length, raw⟩
    dsimp only at run
    cases extra <;> exact run
  have after0 : hostAfter.rows.slice.val[(0#usize).val]? = some sent := by cases extra <;> rfl
  have after1 : hostAfter.rows.slice.val[(1#usize).val]? = some first.sent := by cases extra <;> rfl
  have quiet0 := loopback_tcp_row_prepare_quiet_at hostAfter sent 0#usize after0
    (loopback_restore_tcp_row hostAfter.rows 0#usize sent after0) clock fields.wake rfl
  have quiet1 := loopback_tcp_row_prepare_quiet_at hostAfter first.sent 1#usize after1
    (loopback_restore_tcp_row hostAfter.rows 1#usize first.sent after1) clock first.sentWake first.sentOwes
  have afterSpare : extra.isSome = true → Tcp.offer vecTcpMemory hostAfter 2#usize 0#u64 = ok (none, hostAfter) := by
    cases extra with
    | none => intro impossible; cases impossible
    | some spare =>
      intro _
      have at2 : hostAfter.rows.slice.val[(2#usize).val]? = some spare := rfl
      exact loopback_tcp_row_prepare_quiet_at hostAfter spare 2#usize at2
        (loopback_restore_tcp_row hostAfter.rows 2#usize spare at2) clock
        (spareQuiet spare rfl).1 (spareQuiet spare rfl).2
  have quiet := loopback_echo_prepare_after_ack hostAfter sent first.sent extra false rfl
    first.owed first.deferred rfl rfl quiet0 afterSpare quiet1
  let received := loopbackPeerFinReceivedSockets first.socketsAfter hostRx
  let pulled : AppVecSockets := { received with udp_quiet := true }
  let beforeFinish (due : U64) : AppVecSockets := { pulled with tcp := { pulled.tcp with
    host := hostAfter, now := 0#u64, due_at := due, input := false, touched := true } }
  let socketsAfter (due : U64) : AppVecSockets :=
    { beforeFinish due with
      tcp := { (beforeFinish due).tcp with touched := false, called := false, reported := false }
      arrived_changed := false }
  have reports : hostRx.reports_owed = false := by
    unfold hostRx loopbackPeerFinHost
    rw [reportsBefore, serverReports, receivedReports]
    rfl
  have pull := bare_ip_loopback_pull_phase_quiet first.ifcAfter received first.quiet reports udpErr noUdp
  have finish (due : U64) := finish_egress_poll_no_pending (beforeFinish due) rfl first.room first.pending noUdp.leaving
  obtain ⟨due, ip, frame, arp, egress, afterQuiet, frameLen, encoding, ihl, total, tos, _, _, mf, off, _, proto,
    source, dest, _, payload⟩ :=
    bare_ip_loopback_egress_one_tcp_frame first.ifcAfter pulled socketsAfter chosen hostAfter
      loopbackHdr20IpSend 20#usize 40#usize bytes true
      first.quiet rfl rfl rfl rfl rfl rfl (by decide) (by decide)
      (StackDifftest.usize_add_eq 20#usize 20#usize 40#usize rfl) (by decide)
      prepare emit first.deferred reports quiet
      fun due => ⟨_, finish due⟩
  let ifcAfter : ifaceOn! lm im := { first.ifcAfter with local_turns := 0#u8, stack :=
      { first.ifcAfter.stack with ip, turn := .Second, sent := true } }
  have prePull : iface.InterfaceOf.pull_phase lm.mem im.mem vecTcpSocketsMemory udpSockMem first.ifcAfter
      (tableClocked first.socketsAfter 0#u64) =
      ok (true, first.ifcAfter, tableClocked first.socketsAfter 0#u64) := by
    have hEq : { tableClocked first.socketsAfter 0#u64 with udp_quiet := true } =
        tableClocked first.socketsAfter 0#u64 :=
      (show ∀ s : AppVecSockets, s.udp_quiet = true → { s with udp_quiet := true } = s from
        fun s h => by cases s; dsimp only at h; subst h; rfl) (tableClocked first.socketsAfter 0#u64) first.udpQuiet
    have h := bare_ip_loopback_pull_phase_quiet first.ifcAfter (tableClocked first.socketsAfter 0#u64) first.quiet
      reportsBefore udpErr noUdp
    rwa [hEq] at h
  have poll := bare_ip_loopback_poll_synced first.ifcAfter first.ifcAfter first.ifcAfter ifcAfter
    ⟨[first.frame], none⟩ ⟨[], none⟩ ⟨[frame], none⟩ first.socketsAfter _ received pulled (socketsAfter due)
    true true .SocketStateChanged first.quiet now unchanged synced first.hostMicros prePull receive pull egress
  exact ⟨{
    ifcAfter, socketsAfter := socketsAfter due, frame, datagram := arp, sequence, acknowledgment, poll, quiet := afterQuiet
    rows := rfl, hostTurn := rfl, entries := rfl, tcpSet := rfl, count := rfl
    clock, tcpNow := rfl, cookie := rfl, hostMicros := first.hostMicros, mtu := rfl
    owed := first.owed, deferred := first.deferred, prepared := rfl, reports
    pending := first.pending, room := first.room, now, changed := unchanged, config := synced, udp := rfl, udpQuiet := rfl
    seqWire, ackWire
    packetLength := frameLen, ipv4 := encoding, ihl, total, tos, mf, offset := off, protocol := proto
    source, destination := dest, payload }⟩

#print axioms bare_ip_loopback_tcp_second_close_poll

end StackGlue.Poll
