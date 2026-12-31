import StackProofs.Top.Glue.PollPublicTcpLoopbackPollRunners
import StackProofs.Top.Glue.ClockedSocketsSelf

/-! # First native bare-IP TCP poll with three allocated arena rows -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}
  {im : IpMemory} {ipArenas : im.Arenas}

namespace StackGlue.Poll

local notation:max "wireBytes" l:max => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

private abbrev udpSockMem := vecUdpSocketsMemory .Off

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

private theorem thenOk2 {α β γ : Type} {run : Result (α × β)} {a : α} {b : β}
    {f : α → β → Result γ} {target : Result γ}
    (first : run = ok (a, b)) (rest : f a b = target) :
    (do let (x, y) ← run; f x y) = target := by
  rw [first, Std.bind_ok]; exact rest

private theorem thenOk3 {α β γ δ : Type} {run : Result (α × β × γ)} {a : α} {b : β} {c : γ}
    {f : α → β → γ → Result δ} {target : Result δ}
    (first : run = ok (a, b, c)) (rest : f a b c = target) :
    (do let (x, y, z) ← run; f x y z) = target := by
  rw [first, Std.bind_ok]; exact rest

private theorem thenOk4 {α β γ δ ε : Type} {run : Result (α × β × γ × δ)} {a : α} {b : β} {c : γ}
    {d : δ} {f : α → β → γ → δ → Result ε} {target : Result ε}
    (first : run = ok (a, b, c, d)) (rest : f a b c d = target) :
    (do let (x, y, z, w) ← run; f x y z w) = target := by
  rw [first, Std.bind_ok]; exact rest

structure BareIpLoopbackThreePoll1Outcome
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpThreeFixture arenas ipArenas sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
    {serverPort clientPort : U16}
    (opened : BareIpLoopbackTcpThreeOpenedState f serverPort clientPort) where
  synTx : BareIpLoopbackNativeSynTxOutcome opened.ssConnect.tcp.host opened.listenRow
    (some f.closedRow) serverPort clientPort
  clientReceiveReady : LoopbackClientSynAckRowReady synTx.rowAfter
  iface1 : ifaceOn! lm im
  synFrame : Slice U8
  ss1 : AppVecSockets
  ipDatagram : FictionetSpec.Ip.Ipv4Datagram
  poll1 :
    iface.InterfaceOf.poll lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
      f.iface1 loopbackZeroInstant ⟨[], none⟩ opened.ssConnect =
      ok (.SocketStateChanged, iface1, ⟨[synFrame], none⟩, ss1)
  quiet1 : BareIpLoopbackStackQuiet iface1.stack
  iface1Now : iface1.now = loopbackZeroInstant
  iface1Changed : iface1.changed = false
  iface1ConfigGen : iface1.stack.config_gen = f.iface1.stack.config_gen
  ss1ConfigGen : ss1.config_gen = iface1.stack.config_gen
  ss1TcpHost : ss1.tcp.host = synTx.hostAfter
  ss1NativeTurn : ss1.tcp.host.turn = 2#usize
  ss1TcpRows : ss1.tcp.host.rows = loopbackThreeTcpRows opened.listenRow synTx.rowAfter f.closedRow
  ss1TcpDueAt : ss1.tcp.due_at = 0#u64
  ss1TcpInput : ss1.tcp.input = false
  ss1TcpTouched : ss1.tcp.touched = false
  ss1TcpCalled : ss1.tcp.called = false
  ss1TcpReported : ss1.tcp.reported = false
  ss1TcpPending : ss1.tcp.pending = false
  ss1TcpRoomGiven : ss1.tcp.room_given = false
  ss1TcpCount : ss1.tcp.count = 2#usize
  ss1NoUdp : NoUdpSocket ss1.udp
  ss1UdpSendErr : ss1.udp.udp.send_error = none
  ss1UdpDeferredAt : ss1.udp.udp.deferred_at = core.num.U64.MAX
  ss1UdpQuiet : ss1.udp_quiet = true
  ss1TcpSet : ss1.tcp.set = opened.ssConnect.tcp.set
  ss1TcpEntries : ss1.tcp.entries = opened.ssConnect.tcp.entries
  frameLen : synFrame.length = 52
  ipv4Encodes : FictionetSpec.Ip.Ipv4Encodes ipDatagram (wireBytes synFrame.val)
  ipIhl : ipDatagram.header.ihl.toNat = 5
  ipTotalLen : ipDatagram.header.totalLength.toNat = 52
  ipTos : ipDatagram.header.tos.toNat = 0
  ipId : ipDatagram.header.identification.toNat = 0
  ipDf : ipDatagram.header.df = true
  ipMf : ipDatagram.header.mf = false
  ipFragOff : ipDatagram.header.fragmentOffset.toNat = 0
  ipTtl : ipDatagram.header.ttl.toNat = 64
  ipProto : ipDatagram.header.protocol.toNat = 6
  ipSrc : ipDatagram.header.src.toNat = bareIpLoopbackCidr.address.val
  ipDst : ipDatagram.header.dst.toNat = bareIpLoopbackCidr.address.val
  ipOptions : ipDatagram.header.options = []
  ipPayloadSyn :
    ipDatagram.payload =
      TcpProtoSpec.WireRoundTrip.encode
        (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
        (loopbackSynSpec serverPort clientPort synTx.iss32)

/-- The actual first poll emits the exact 52-byte IPv4+TCP SYN frame from
the reached native three-slot fixture with its original closed-slot timer. -/
theorem bare_ip_loopback_three_tcp_poll1
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpThreeFixture arenas ipArenas sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
    {serverPort clientPort : U16}
    (opened : BareIpLoopbackTcpThreeOpenedState f serverPort clientPort)
    (closedWake : f.closedRow.incarnation.timers.wake = seq.FAR) :
    Nonempty (BareIpLoopbackThreePoll1Outcome opened) := by
  have listenFields := loopback_listen_row_quiet_fields_from_open f.closedRow opened.listenRow
    serverPort f.closedState f.closedOwes f.closedReset f.closedNow opened.openPassiveRow
  obtain ⟨ready, receiveReady⟩ :=
    loopback_syn_sent_row_ready_fields_from_open f.closedRow opened.synSentRow serverPort clientPort
      f.closedRecvBuf f.closedNextRtt f.closedReset f.closedResend opened.clientState
      opened.clientEnds opened.clientIsnDue opened.clientOwes opened.clientIss opened.clientNext
      opened.openActiveRow
  have spareQuiet : ∀ spare, some f.closedRow = some spare →
      spare.incarnation.state = .Closed ∧ spare.owes = false ∧
        spare.incarnation.timers.wake = seq.FAR := by
    intro spare same
    obtain rfl := Option.some.inj same
    exact ⟨f.closedState, f.closedOwes, closedWake⟩
  obtain ⟨synTx, clientReceiveReady⟩ :=
    bare_ip_loopback_native_syn_tx opened.ssConnect.tcp.host opened.listenRow opened.synSentRow
      (some f.closedRow) serverPort clientPort tcpKey opened.rowsEq opened.hostClock opened.hostKey
      opened.hostTurn opened.hostOwedLen opened.hostDeferredMask ⟨listenFields.1, listenFields.2.2.1⟩
      ready receiveReady spareQuiet
  obtain ⟨hQuiet0, hNow0, hChg0⟩ :=
    bare_ip_loopback_configured_interface_quiet sources ports ipv4Ids loopbackZeroInstant f.iface0 f.iface1
      f.ifaceNew f.ifaceSetIpAddrs f.deviceMtu f.mediumIp f.sources4 f.stackSizes f.v4Head f.v4Len
      loopback_zero_instant_ms
  have hGenNe0 : f.iface1.stack.config_gen ≠ 0#u64 := hQuiet0.configGenNz
  obtain ⟨udpSynced, hSyncCall, hSyncedNoUdp, hSyncedUdpErr, hSyncedUdpDef⟩ :=
    bare_ip_loopback_sync_sockets_slow_empty_udp f.iface1 opened.ssConnect hQuiet0
      f.deviceMtu opened.hostDeviceMtu opened.hostDeferredMask
      (by rw [opened.configGenEq]; decide)
      (by rw [opened.udpEq]; exact f.udpSendErr)
      (by rw [opened.udpEq]; exact f.udpDeferredAt)
      (by rw [opened.udpEq]; exact f.udpRowsEq)
  let ssSynced : AppVecSockets :=
    { opened.ssConnect with
      tcp := { opened.ssConnect.tcp with due_at := 0#u64, input := true, touched := true },
      udp := udpSynced,
      config_gen := f.iface1.stack.config_gen }
  have hNoUdp0 : NoUdpSocket ssSynced.udp := by
    exact hSyncedNoUdp (by rw [opened.udpEq]; exact f.noUdp)
  have hPull := bare_ip_loopback_pull_phase_quiet f.iface1 ssSynced hQuiet0
    opened.hostReportsOwed hSyncedUdpErr hNoUdp0
  let ssEgress : AppVecSockets := { ssSynced with udp_quiet := true }
  have hPull2 := bare_ip_loopback_pull_phase_quiet f.iface1 ssEgress hQuiet0
    opened.hostReportsOwed hSyncedUdpErr hNoUdp0
  let ssSent : AppVecSockets :=
    { ssEgress with
      tcp := { ssEgress.tcp with host := synTx.hostAfter, now := 0#u64, input := false, touched := true } }
  let ss1 : AppVecSockets :=
    { ssSent with
      tcp := { ssSent.tcp with touched := false, called := false, reported := false }
      arrived_changed := false }
  have finish : sockets.upper.SocketSet.finish_egress_poll vecTcpSocketsMemory udpSockMem ssSent =
      ok (true, ss1) := by
    rw [StackEffect.socketSet_finish_egress_poll_unswept (ss := ssSent) hNoUdp0.leaving]
    unfold sockets.upper.SocketSet.finish_tcp_poll
    rw [show ssSent.tcp.touched = true from rfl, ite_eq_left rfl]
    apply thenOk2 (a := ssSent.tcp.entries) (b := (ssSent.tcp.epoch, false))
      (by rw [show ssSent.tcp.room_given = false from opened.tcpRoomGiven,
        ite_eq_right (by decide : ¬ false = true)])
    simp [ss1, ssSent, ssEgress, ssSynced, opened.tcpCalled, opened.tcpRoomGiven, opened.tcpPending]
  have hEgress := bare_ip_loopback_egress_one_tcp_frame_multi f.iface1 ssEgress ss1
    synTx.hostPrep synTx.hostAfter opened.listenRow synTx.rowAfter (some f.closedRow)
    loopbackSynIpSend 32#usize 52#usize
    (TcpProtoSpec.WireRoundTrip.encode
      (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
      (loopbackSynSpec serverPort clientPort synTx.iss32)) false true hQuiet0 rfl
    rfl rfl (by unfold loopbackSynIpSend PROTOCOL; rfl) rfl rfl (by decide) (by decide)
    (StackDifftest.usize_add_eq 20#usize 32#usize 52#usize rfl) (by decide)
    synTx.prepareSyn synTx.emitSyn
    (by rw [synTx.hostAfterEq]; rfl) (by rw [synTx.hostAfterEq]; exact opened.hostOwedLen)
    (by rw [synTx.hostAfterEq]; exact opened.hostDeferredMask)
    (by rw [synTx.hostAfterEq]; exact opened.hostReportsOwed) synTx.prepareQuiet finish
  obtain ⟨ip1, synFrame, d, hFin, hQuiet1, hFLen, hEnc, hIhl, hTot, hTos, hId, hDf, hMf, hOff,
      hTtl, hPr, hSrc, hDst, hOpts, hPay⟩ := hEgress
  let iface1 : ifaceOn! lm im :=
    { f.iface1 with local_turns := 0#u8, stack := { f.iface1.stack with ip := ip1, turn := .Second } }
  have hPoll1 : iface.InterfaceOf.poll lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
      f.iface1 loopbackZeroInstant ⟨[], none⟩ opened.ssConnect =
      ok (.SocketStateChanged, iface1, ⟨[synFrame], none⟩, ss1) := by
    have hAdv : iface.InterfaceOf.advance_time lm.mem im.mem f.iface1 loopbackZeroInstant =
        ok (loopbackZeroInstant, f.iface1) := by
      unfold iface.InterfaceOf.advance_time
      rw [hNow0]
      apply thenOk (a := 0#i64) rfl
      apply thenOk (a := 0#i64) rfl
      rw [ite_eq_left rfl]
    rw [poll_dispatch, hQuiet0.medium]
    dsimp only
    rw [poll_medium_dispatch true bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
      f.iface1 f.iface1 f.iface1 loopbackZeroInstant loopbackZeroInstant ⟨[], none⟩ opened.ssConnect
      hAdv (by simp [hChg0])]
    rw [hQuiet0.lastNow, clock_micros_zero hNow0,
      clockedSockets_self _ opened.tcpNow opened.hostMicros, opened.configGenEq]
    have hBne : ((0#u64 : U64) != f.iface1.stack.config_gen) = true := by
      simp [bne_iff_ne, Ne.symm hGenNe0]
    rw [ite_eq_left hBne]
    apply thenOk (tcp_loopback_has_aux_flag_false_of_clear 0#u64 (by decide))
    rw [ite_eq_right (by decide : ¬ false = true)]
    apply thenOk hSyncCall
    apply thenOk3 hPull
    apply thenOk4 (bare_ip_loopback_receive_empty f.iface1 ssEgress)
    apply thenOk3 hPull2
    exact hFin
  exact ⟨{
    synTx, clientReceiveReady, iface1, synFrame, ss1, ipDatagram := d,
    poll1 := hPoll1, quiet1 := hQuiet1, iface1Now := hNow0, iface1Changed := hChg0,
    iface1ConfigGen := rfl, ss1ConfigGen := rfl,
    ss1TcpHost := rfl, ss1NativeTurn := by change synTx.hostAfter.turn = _; rw [synTx.hostAfterEq]; rfl,
    ss1TcpRows := by change synTx.hostAfter.rows = _; rw [synTx.hostAfterEq]; rfl,
    ss1TcpDueAt := rfl,
    ss1TcpInput := rfl, ss1TcpTouched := rfl, ss1TcpCalled := rfl, ss1TcpReported := rfl,
    ss1TcpPending := opened.tcpPending,
    ss1TcpRoomGiven := opened.tcpRoomGiven,
    ss1TcpCount := opened.tcpCount,
    ss1NoUdp := hNoUdp0, ss1UdpSendErr := hSyncedUdpErr, ss1UdpDeferredAt := hSyncedUdpDef,
    ss1UdpQuiet := rfl,
    ss1TcpSet := rfl,
    ss1TcpEntries := rfl,
    frameLen := hFLen, ipv4Encodes := hEnc, ipIhl := hIhl, ipTotalLen := hTot, ipTos := hTos,
    ipId := hId, ipDf := hDf, ipMf := hMf, ipFragOff := hOff, ipTtl := hTtl, ipProto := hPr,
    ipSrc := hSrc, ipDst := hDst, ipOptions := hOpts, ipPayloadSyn := hPay }⟩

/-- Construct the native three-slot interface and socket set, open both
endpoints, then execute the first public poll and return its exact output. -/
theorem bare_ip_loopback_three_tcp_construct_poll1 (room : StackEffect.LinkRoom arenas) (ipRoom : StackDifftest.ArenasSuit ipArenas 1500)
    (waiting : 4 ≤ (_root_.Link.Calls.placesOf im.messagesRef ipArenas.messages).length)
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (id : U32) (tcpKey udpKey : Array U8 32#usize)
    (serverPort clientPort : U16) (serverNonzero : serverPort ≠ 0#u16) (clientNonzero : clientPort ≠ 0#u16) :
    ∃ (f : BareIpLoopbackTcpThreeFixture arenas ipArenas sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey)
      (opened : BareIpLoopbackTcpThreeOpenedState f serverPort clientPort),
      f.closedRow.incarnation.timers.wake = seq.FAR ∧ Nonempty (BareIpLoopbackThreePoll1Outcome opened) := by
  obtain ⟨f, wake⟩ := bare_ip_loopback_tcp_three_fixture_with_wake room ipRoom waiting sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey
  obtain ⟨opened⟩ := bare_ip_loopback_tcp_open_three f serverPort clientPort serverNonzero clientNonzero
  exact ⟨f, opened, wake, bare_ip_loopback_three_tcp_poll1 opened wake⟩

#print axioms bare_ip_loopback_three_tcp_poll1
#print axioms bare_ip_loopback_three_tcp_construct_poll1

end StackGlue.Poll
