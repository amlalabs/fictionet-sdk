import StackProofs.Top.Glue.PollPublicTcpLoopbackOneFrame
import FictionetStack.Groups.iface_InterfaceOf_poll
import FictionetStack.Groups.iface_InterfaceOf_poll_medium
import FictionetStack.Groups.iface_InterfaceOf_advance_time
import FictionetStack.Groups.iface_ingress_InterfaceOf_receive_frames_loop
import FictionetStack.Groups.sockets_ListenEndpoint
import StackProofs.Top.Glue.ClockedSocketsSelf

/-! # Bare-IP loopback TCP first poll: SYN egress

Proves the first poll (`InterfaceOf.poll` at `loopbackZeroInstant` on an empty
   `bareIpLoopbackDevice`): syncs `config_gen`, observes no incoming frames,
   emits the exact 52-byte IPv4+TCP SYN frame (`Ipv4Encodes` + RFC
   `TcpProtoSpec.WireRoundTrip.encode`) into `dev.queue = [synFrame]`,
   and preserves `BareIpLoopbackStackQuiet`. -/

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

private theorem wireBytes_eq_tb (l : List U8) : wireBytes l = TcpSegmentRfc.tb l := by
  unfold TcpSegmentRfc.tb
  apply List.map_congr_left
  intro x _
  show UInt8.ofBitVec x.bv = UInt8.ofBitVec (BitVec.ofNat 8 x.val)
  congr 1
  apply BitVec.eq_of_toNat_eq
  have hB : x.val < 256 := x.hBounds
  simp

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

private theorem thenOk5 {α β γ δ ε ζ : Type} {run : Result (α × β × γ × δ × ε)} {a : α} {b : β}
    {c : γ} {d : δ} {e : ε} {f : α → β → γ → δ → ε → Result ζ} {target : Result ζ}
    (first : run = ok (a, b, c, d, e)) (rest : f a b c d e = target) :
    (do let (x, y, z, w, v) ← run; f x y z w v) = target := by
  rw [first, Std.bind_ok]; exact rest

private theorem thenOk4_2 {α β γ δ ε ζ : Type} {run : Result ((α × β) × γ × δ × ε)}
    {a : α} {b : β} {c : γ} {d : δ} {e : ε}
    {f : α → β → γ → δ → ε → Result ζ} {target : Result ζ}
    (first : run = ok ((a, b), c, d, e)) (rest : f a b c d e = target) :
    (do let ((x, y), z, w, v) ← run; f x y z w v) = target := by
  rw [first, Std.bind_ok]; exact rest

/-- Result bundle for the first poll: bare-IP loopback SYN egress from the opened
server/client pair on an empty `bareIpLoopbackDevice`. -/
structure BareIpLoopbackPoll1SynOutcome
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpPairFixture arenas ipArenas sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
    {serverPort clientPort : U16}
    (opened : BareIpLoopbackTcpOpenedState f serverPort clientPort) where
  synTx : BareIpLoopbackSynTxOutcome opened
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

/-- The actual first poll on the opened bare-IP loopback server/client pair: emits the
exact 52-byte IPv4+TCP SYN frame into `bareIpLoopbackDevice` with zero caller
poll or setup premises. -/
theorem bare_ip_loopback_tcp_poll1_syn_egress
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpPairFixture arenas ipArenas sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
    {serverPort clientPort : U16}
    (opened : BareIpLoopbackTcpOpenedState f serverPort clientPort) :
    Nonempty (BareIpLoopbackPoll1SynOutcome opened) := by
  obtain ⟨synTx⟩ := bare_ip_loopback_tcp_syn_tx opened
  obtain ⟨hQuiet0, hNow0, hChg0⟩ := bare_ip_loopback_configured_quiet f loopback_zero_instant_ms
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
  have hPull2 := bare_ip_loopback_pull_phase_quiet f.iface1 { ssSynced with udp_quiet := true } hQuiet0
    opened.hostReportsOwed hSyncedUdpErr hNoUdp0
  have hEgress := bare_ip_loopback_egress_one_tcp_frame f.iface1
    { ssSynced with udp_quiet := true } _ synTx.hostPrep synTx.hostAfter loopbackSynIpSend 32#usize 52#usize
    (TcpProtoSpec.WireRoundTrip.encode
      (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
      (loopbackSynSpec serverPort clientPort synTx.iss32)) false hQuiet0
    rfl rfl rfl (by unfold loopbackSynIpSend PROTOCOL; rfl) rfl rfl (by decide) (by decide)
    (StackDifftest.usize_add_eq 20#usize 32#usize 52#usize rfl) (by decide)
    synTx.prepareSyn synTx.emitSyn
    (by rw [synTx.hostAfterEq]; exact opened.hostDeferredMask)
    (by rw [synTx.hostAfterEq]; exact opened.hostReportsOwed) synTx.prepareQuiet
    fun _ => ⟨_, finish_egress_poll_no_pending _ rfl opened.tcpRoomGiven opened.tcpPending hNoUdp0.leaving⟩
  obtain ⟨due, ip1, synFrame, d, hFin, hQuiet1, hFLen, hEnc, hIhl, hTot, hTos, hId, hDf, hMf, hOff,
      hTtl, hPr, hSrc, hDst, hOpts, hPay⟩ := hEgress
  let iface1 : ifaceOn! lm im :=
    { f.iface1 with local_turns := 0#u8, stack := { f.iface1.stack with ip := ip1, turn := .Second, sent := true } }
  let ss1 : AppVecSockets :=
    { ssSynced with
      udp_quiet := true
      arrived_changed := false
      tcp := { ssSynced.tcp with
        host := synTx.hostAfter, now := 0#u64, due_at := due, input := false,
        touched := false, called := false, reported := false } }
  have hPoll1 : iface.InterfaceOf.poll lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
      f.iface1 loopbackZeroInstant ⟨[], none⟩ opened.ssConnect =
      ok (.SocketStateChanged, iface1, ⟨[synFrame], none⟩, ss1) := by
    have hAdv : iface.InterfaceOf.advance_time lm.mem im.mem f.iface1 loopbackZeroInstant =
        ok (loopbackZeroInstant, f.iface1) := by
      unfold iface.InterfaceOf.advance_time
      rw [hNow0]
      apply thenOk (a := 0#u64) rfl
      apply thenOk (a := 0#u64) rfl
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
    apply thenOk (has_ipv4_bootstrap_unflagged rfl
      (tcp_loopback_has_aux_flag_false_of_clear _ (by rw [opened.configGenEq]; decide)))
    rw [ite_eq_right (by decide : ¬ false = true)]
    apply thenOk hSyncCall
    apply thenOk3 hPull
    have hRecvEmpty : iface.ingress.InterfaceOf.receive_frames true false lm.mem im.mem bareIpLoopbackDevice
        vecTcpSocketsMemory udpSockMem f.iface1 loopbackZeroInstant ⟨[], none⟩ { ssSynced with udp_quiet := true } =
        ok (false, f.iface1, ⟨[], none⟩, { ssSynced with udp_quiet := true }) := by
      unfold iface.ingress.InterfaceOf.receive_frames
      rw [iface.ingress.InterfaceOf.receive_frames_loop]
      apply thenOk2 (a := (none : Option (Slice U8)))
        (b := ({ queue := [], pending := none } : BareIpLoopbackState)) rfl
      rfl
    apply thenOk4 hRecvEmpty
    apply thenOk3 hPull2
    exact hFin
  exact ⟨{
    synTx, iface1, synFrame, ss1, ipDatagram := d,
    poll1 := hPoll1, quiet1 := hQuiet1, iface1Now := hNow0, iface1Changed := hChg0,
    iface1ConfigGen := rfl, ss1ConfigGen := rfl,
    ss1TcpHost := rfl,
    ss1TcpInput := rfl, ss1TcpTouched := rfl, ss1TcpCalled := rfl, ss1TcpReported := rfl,
    ss1TcpPending := opened.tcpPending,
    ss1TcpRoomGiven := opened.tcpRoomGiven,
    ss1TcpCount := opened.tcpCount,
    ss1NoUdp := hNoUdp0, ss1UdpSendErr := hSyncedUdpErr, ss1UdpDeferredAt := hSyncedUdpDef,
    ss1TcpSet := rfl,
    ss1TcpEntries := rfl,
    frameLen := hFLen, ipv4Encodes := hEnc, ipIhl := hIhl, ipTotalLen := hTot, ipTos := hTos,
    ipId := hId, ipDf := hDf, ipMf := hMf, ipFragOff := hOff, ipTtl := hTtl, ipProto := hPr,
    ipSrc := hSrc, ipDst := hDst, ipOptions := hOpts, ipPayloadSyn := hPay }⟩

#print axioms BareIpLoopbackPoll1SynOutcome
#print axioms bare_ip_loopback_tcp_poll1_syn_egress

end StackGlue.Poll
