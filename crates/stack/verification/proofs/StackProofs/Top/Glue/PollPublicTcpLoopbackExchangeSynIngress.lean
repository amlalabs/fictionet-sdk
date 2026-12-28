import StackProofs.Top.Glue.ClockedSocketsSelf
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeSynAckTx
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeIpIngress
import StackProofs.Lemmas.StandardMessages

/-! # Bare-IP loopback TCP second poll: SYN ingress, SYN-ACK egress, and crossing witness

Proves:
1. Reusable bare-IP loopback single-frame IPv4+TCP receive-loop and payload
   extraction lemmas (`ipv4_encodes_drop20_eq_payload`,
   `bare_ip_loopback_receive_one_tcp_frame`).
2. The actual second poll (`InterfaceOf.poll` at `loopbackZeroInstant` on
   `bareIpLoopbackDevice` carrying `p1.synFrame`): skips `sync_sockets_slow`,
   receives and delivers `p1.synFrame` to server `row 0` (`Listen -> SynReceived`),
   releases the loopback queue, and emits the exact 52-byte IPv4+TCP SYN-ACK
   frame into `dev.queue = [synAckFrame]`.
3. End-to-end constructive SYN crossing witness from `InterfaceOf.new` and
   `SocketSet.new` through `add_tcp` x 2, `listen`, `connect`, omitted-poll and
   wrong-handle negative checks, the first poll (SYN egress), and the second poll (SYN ingress
   + SYN-ACK egress) with zero caller setup or poll premises. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (standardMessages)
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

/-- From `Ipv4Encodes` with `ihl = 5`, the trailing bytes after the 20-byte IPv4
header equal `d.payload` under `TcpSegmentRfc.tb`. -/
theorem ipv4_encodes_drop20_eq_payload (pkt : Slice U8) (d : FictionetSpec.Ip.Ipv4Datagram)
    (hEnc : FictionetSpec.Ip.Ipv4Encodes d (wireBytes pkt.val))
    (hIhl : d.header.ihl.toNat = 5) :
    TcpSegmentRfc.tb (pkt.val.drop 20) = d.payload := by
  have hf := hEnc.fields
  set b := wireBytes pkt.val
  have hIhlLt16 : FictionetSpec.Ip.v4Ihl b < 16 := by
    unfold FictionetSpec.Ip.v4Ihl; exact Nat.mod_lt _ (by decide)
  have hMean := hf.meaning
  unfold FictionetSpec.Ip.ipv4Meaning at hMean
  simp only at hMean
  split at hMean
  · split at hMean
    · have hdEq := Option.some.inj hMean
      subst hdEq
      have hV4Ihl5 : FictionetSpec.Ip.v4Ihl b = 5 := by
        simpa [Nat.mod_eq_of_lt hIhlLt16] using hIhl
      have hHl20 : FictionetSpec.Ip.v4HeaderLen b = 20 := by
        unfold FictionetSpec.Ip.v4HeaderLen; omega
      have hLenEq : FictionetSpec.Ip.v4TotalLength b = b.length := hf.length_eq.symm
      change TcpSegmentRfc.tb (pkt.val.drop 20) =
        FictionetSpec.Ip.slice b (FictionetSpec.Ip.v4HeaderLen b)
          (FictionetSpec.Ip.v4TotalLength b - FictionetSpec.Ip.v4HeaderLen b)
      rw [hHl20, hLenEq]
      unfold FictionetSpec.Ip.slice
      rw [List.take_of_length_le (by rw [List.length_drop]), ← wireBytes_eq_tb]
      exact List.map_drop
    · cases hMean
  · cases hMean

/-- Reusable bare-IP loopback `receive_frames` step for a single queued
unfragmented 20-byte-header IPv4+TCP frame (`192.0.2.1 -> 192.0.2.1`). -/
theorem bare_ip_loopback_receive_one_tcp_frame
    (ifc : iface.InterfaceOf R0 MB0) (ss : AppVecSockets) (pkt : Slice U8)
    (d : FictionetSpec.Ip.Ipv4Datagram) (arr : Arrived) (t' : AppVecTcpHost)
    (hQuiet : BareIpLoopbackStackQuiet ifc.stack)
    (hCountNz : ss.tcp.count ≠ 0#usize)
    (hLenGe20 : 20 ≤ pkt.length) (hLenLe1500 : pkt.length ≤ 1500)
    (hEnc : FictionetSpec.Ip.Ipv4Encodes d (wireBytes pkt.val))
    (hIhl : d.header.ihl.toNat = 5)
    (hTot : d.header.totalLength.toNat = pkt.length)
    (hTos : d.header.tos.toNat = 0)
    (hMf : d.header.mf = false)
    (hFrag : d.header.fragmentOffset.toNat = 0)
    (hProto : d.header.protocol.toNat = 6)
    (hSrc : d.header.src.toNat = bareIpLoopbackCidr.address.val)
    (hDst : d.header.dst.toNat = bareIpLoopbackCidr.address.val)
    (hTake : ∀ segBytes : Slice U8,
      segBytes.val = pkt.val.drop 20 →
      Tcp.take_with_mtu vecTcpMemory ss.tcp.host
        (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) segBytes
        .Taken false 0#u64 ss.tcp.host.device_mtu = ok (arr, t')) :
    iface.ingress.InterfaceOf.receive_frames true false bareIpLoopbackDevice
        vecTcpSocketsMemory udpSockMem ifc loopbackZeroInstant ⟨[pkt], none⟩ ss =
      ok (true, ifc, ⟨[], none⟩,
        { ss with
          tcp := { ss.tcp with host := t', due_at := 0#u64, input := true, touched := true },
          arrived_changed := true }) := by
  have hDeliver := bare_ip_loopback_deliver_frame_ip_tcp ifc.stack ss pkt d arr t'
    hQuiet hCountNz hLenGe20 hLenLe1500 hEnc hIhl hTot hTos hMf hFrag hProto hSrc hDst hTake
  let ssRx : AppVecSockets :=
    { ss with
      tcp := { ss.tcp with host := t', due_at := 0#u64, input := true, touched := true },
      arrived_changed := true }
  have hIfcEta :
      ({ now := ifc.now, cx := ifc.cx, changed := ifc.changed, stack := ifc.stack } :
        iface.InterfaceOf R0 MB0) = ifc := rfl
  unfold iface.ingress.InterfaceOf.receive_frames
  rw [iface.ingress.InterfaceOf.receive_frames_loop]
  apply thenOk2 (a := some pkt) (b := ({ queue := [pkt], pending := none } : BareIpLoopbackState)) rfl
  dsimp only
  apply thenOk5 (a := ifc.now) (b := ifc.cx) (c := ifc.changed) (d := ifc.stack) (e := ssRx)
    (by
      rw [ite_eq_right (by decide : ¬ false = true), ite_eq_left rfl]
      exact thenOk2 hDeliver rfl)
  apply thenOk (a := ({ queue := [], pending := none } : BareIpLoopbackState)) rfl
  rw [hIfcEta, iface.ingress.InterfaceOf.receive_frames_loop]
  apply thenOk2 (a := (none : Option (Slice U8)))
    (b := ({ queue := [], pending := none } : BareIpLoopbackState)) rfl
  rfl

/-- Result bundle for the second poll: bare-IP loopback SYN delivery into server `row 0`
(`Listen -> SynReceived`) followed by exact 52-byte IPv4+TCP SYN-ACK egress into
`bareIpLoopbackDevice`. -/
structure BareIpLoopbackPoll2SynAckOutcome
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpPairFixture sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
    {serverPort clientPort : U16}
    (hPortsNe : serverPort ≠ clientPort)
    {opened : BareIpLoopbackTcpOpenedState f serverPort clientPort}
    (p1 : BareIpLoopbackPoll1SynOutcome opened) where
  serverSynRcvd : LoopbackTcpRow
  serverReports : serverSynRcvd.reports = conn.Reports.EMPTY
  serverInputHot : serverSynRcvd.incarnation.cold_mask.val &&& 19 = 0
  serverColdTx : TcpLayerTopInv.coldTx serverSynRcvd = false
  serverColdRx : TcpLayerTopInv.coldRx serverSynRcvd = false
  cliIss64 : U64
  cliNext64 : U64
  cliEdge64 : U64
  cliIssVal : cliIss64.val = seq.CYCLE.val + p1.synTx.iss32.val
  cliNextVal : cliNext64.val = cliIss64.val + 1
  cliEdgeVal : cliEdge64.val = cliNext64.val + 8192
  synAckTx :
    BareIpLoopbackSynAckTxOutcome opened p1.synTx serverSynRcvd cliIss64 cliNext64 cliEdge64
  iface2 : iface.InterfaceOf R0 MB0
  synAckFrame : Slice U8
  ss2 : AppVecSockets
  ipDatagram : FictionetSpec.Ip.Ipv4Datagram
  poll2 :
    iface.InterfaceOf.poll bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
      p1.iface1 loopbackZeroInstant ⟨[p1.synFrame], none⟩ p1.ss1 =
      ok (.SocketStateChanged, iface2, ⟨[synAckFrame], none⟩, ss2)
  quiet2 : BareIpLoopbackStackQuiet iface2.stack
  iface2Now : iface2.now = loopbackZeroInstant
  iface2Changed : iface2.changed = false
  iface2ConfigGen : iface2.stack.config_gen = p1.iface1.stack.config_gen
  ss2ConfigGen : ss2.config_gen = iface2.stack.config_gen
  ss2TcpHost : ss2.tcp.host = synAckTx.hostAfter
  ss2TcpDueAt : ss2.tcp.due_at = 0#u64
  ss2TcpInput : ss2.tcp.input = false
  ss2TcpTouched : ss2.tcp.touched = false
  ss2TcpCalled : ss2.tcp.called = false
  ss2TcpReported : ss2.tcp.reported = false
  ss2TcpPending : ss2.tcp.pending = false
  ss2TcpRoomGiven : ss2.tcp.room_given = false
  ss2TcpCount : ss2.tcp.count = 2#usize
  ss2UdpCount : ss2.udp.count = 0#usize
  ss2UdpSendErr : ss2.udp.udp.send_error = none
  ss2UdpDeferredAt : ss2.udp.udp.deferred_at = core.num.U64.MAX
  ss2TcpSet : ss2.tcp.set = opened.ssConnect.tcp.set
  ss2TcpEntries : ss2.tcp.entries = opened.ssConnect.tcp.entries
  frameLen : synAckFrame.length = 52
  ipv4Encodes : FictionetSpec.Ip.Ipv4Encodes ipDatagram (wireBytes synAckFrame.val)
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
  ipPayloadSynAck :
    ipDatagram.payload =
      TcpProtoSpec.WireRoundTrip.encode
        (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
        (loopbackSynAckSpec serverPort clientPort synAckTx.srvIss32 synAckTx.cliAck32)

theorem bare_ip_loopback_tcp_poll2_syn_ack_with_final_ack_storage
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpPairFixture sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
    {serverPort clientPort : U16}
    (hPortsNe : serverPort ≠ clientPort)
    {opened : BareIpLoopbackTcpOpenedState f serverPort clientPort}
    (p1 : BareIpLoopbackPoll1SynOutcome opened) :
    ∃ p2 : BareIpLoopbackPoll2SynAckOutcome hPortsNe p1,
      BareIpLoopbackServerSynAckFields p2.serverSynRcvd p2.synAckTx.serverAfter p2.synAckTx.srvNext64 ∧
      p2.synAckTx.serverAfter.early.len = 0#usize ∧
      p2.synAckTx.serverAfter.incarnation.last_keep_alive = seq.FAR ∧
      BareIpLoopbackServerAckStorage p2.synAckTx.serverAfter := by
  have hDropLen : (p1.synFrame.val.drop 20).length = 32 := by
    rw [List.length_drop]; have hFL : p1.synFrame.val.length = 52 := p1.frameLen; omega
  have hDropLe : (p1.synFrame.val.drop 20).length ≤ Usize.max := by
    rw [hDropLen]; scalar_tac
  let synSlice : Slice U8 := Slice.from (p1.synFrame.val.drop 20) hDropLe
  have hSynSliceVal : synSlice.val = p1.synFrame.val.drop 20 := Slice.from_val _ _
  have hSynSliceLen : synSlice.length = 32 := by
    change synSlice.val.length = 32; rw [hSynSliceVal]; exact hDropLen
  have hSynSliceEnc : TcpSegmentRfc.tb synSlice.val =
      TcpProtoSpec.WireRoundTrip.encode
        (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
        (loopbackSynSpec serverPort clientPort p1.synTx.iss32) := by
    rw [hSynSliceVal, ipv4_encodes_drop20_eq_payload p1.synFrame p1.ipDatagram p1.ipv4Encodes p1.ipIhl,
      p1.ipPayloadSyn]
  obtain ⟨_, urgent, _, keepAlive⟩ := loopback_fixture_tcp_extra_with_keep_alive f
  obtain ⟨serverSynRcvd, cliIss64, cliNext64, cliEdge64, hCliIss, hCliNext, hCliEdge,
      hTakeMtu, hReady, hEarly, hKeepAlive, hStorage, hHot, hReports⟩ :=
    bare_ip_loopback_tcp_syn_rx_in_table_with_mask_and_reports p1.synTx.hostAfter opened.listenRow
      p1.synTx.rowAfter f.closedRow none serverPort clientPort p1.synTx.iss32
      (by rw [p1.synTx.hostAfterEq]; rfl)
      (by rw [p1.synTx.hostAfterEq]; exact opened.hostClock)
      (by rw [p1.synTx.hostAfterEq]; exact opened.hostCookies)
      (loopback_find_for_syn opened p1.synTx hPortsNe) opened.serverState opened.openPassiveRow
      f.closedState f.closedRecvBuf f.closedSendBuf f.closedNextRtt f.closedReset f.closedResend
      f.closedPending f.closedNow urgent keepAlive synSlice hSynSliceLen hSynSliceEnc
  let hostRx : AppVecTcpHost :=
    { p1.synTx.hostAfter with rows := loopbackTwoTcpRows serverSynRcvd p1.synTx.rowAfter }
  have fine : p1.ss1.tcp.host.micros = 0#u64 := by
    rw [p1.ss1TcpHost, p1.synTx.hostAfterEq]; exact opened.hostMicros
  have hMtu1500 : p1.ss1.tcp.host.device_mtu = 1500#u32 := by
    rw [p1.ss1TcpHost, p1.synTx.hostAfterEq]; exact opened.hostDeviceMtu
  have hTakeAll : ∀ segBytes : Slice U8,
      segBytes.val = p1.synFrame.val.drop 20 →
      Tcp.take_with_mtu vecTcpMemory p1.ss1.tcp.host
        (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) segBytes
        .Taken false 0#u64 p1.ss1.tcp.host.device_mtu = ok (.Row 0#usize, hostRx) := by
    intro segBytes hVal
    have hEq : segBytes = synSlice := by apply Slice.ext; rw [hVal, hSynSliceVal]
    rw [hEq, hMtu1500, p1.ss1TcpHost]
    exact hTakeMtu
  have hPrePull := bare_ip_loopback_pull_phase_quiet p1.iface1 (tableClocked p1.ss1 0#u64) p1.quiet1
    (by rw [p1.ss1TcpHost, p1.synTx.hostAfterEq]; exact opened.hostReportsOwed)
    p1.ss1UdpSendErr p1.ss1UdpCount
  have hRecv := bare_ip_loopback_receive_one_tcp_frame p1.iface1 { tableClocked p1.ss1 0#u64 with udp_quiet := true } p1.synFrame p1.ipDatagram
    (.Row 0#usize) hostRx p1.quiet1
    (by rw [p1.ss1TcpCount]; decide)
    (by rw [p1.frameLen]; decide) (by rw [p1.frameLen]; decide)
    p1.ipv4Encodes p1.ipIhl (by rw [p1.ipTotalLen, p1.frameLen])
    p1.ipTos p1.ipMf p1.ipFragOff p1.ipProto p1.ipSrc p1.ipDst hTakeAll
  let ssRx : AppVecSockets :=
    { p1.ss1 with
      tcp := { p1.ss1.tcp with host := hostRx, now := 0#u64, due_at := 0#u64, input := true, touched := true },
      arrived_changed := true }
  have hHostRxRep : ssRx.tcp.host.reports_owed = false := by
    change p1.synTx.hostAfter.reports_owed = false
    rw [p1.synTx.hostAfterEq]; exact opened.hostReportsOwed
  have hPull := bare_ip_loopback_pull_phase_quiet p1.iface1 { ssRx with udp_quiet := true } p1.quiet1
    hHostRxRep p1.ss1UdpSendErr p1.ss1UdpCount
  obtain ⟨synAckTx, hServer, hAfterStorage⟩ := bare_ip_loopback_tcp_syn_ack_tx_with_storage opened p1.synTx
    serverSynRcvd cliIss64 cliNext64 cliEdge64 hCliIss hCliNext hCliEdge hReady
  have hEgress := bare_ip_loopback_egress_one_tcp_frame p1.iface1
    { ssRx with udp_quiet := true } synAckTx.hostPrep synAckTx.hostAfter
    synAckTx.serverAfter p1.synTx.rowAfter loopbackSynIpSend 32#usize 52#usize
    (TcpProtoSpec.WireRoundTrip.encode
      (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
      (loopbackSynAckSpec serverPort clientPort synAckTx.srvIss32 synAckTx.cliAck32)) true p1.quiet1
    rfl p1.ss1TcpPending p1.ss1TcpRoomGiven
    rfl rfl (by unfold loopbackSynIpSend PROTOCOL; rfl) rfl rfl (by decide) (by decide)
    (StackDifftest.usize_add_eq 20#usize 32#usize 52#usize rfl) (by decide)
    synAckTx.prepareSynAck synAckTx.emitSynAck
    (by rw [synAckTx.hostAfterEq])
    (by rw [synAckTx.hostAfterEq, p1.synTx.hostAfterEq]; exact opened.hostOwedLen)
    (by rw [synAckTx.hostAfterEq, p1.synTx.hostAfterEq]; exact opened.hostDeferredMask)
        (by rw [synAckTx.hostAfterEq]; exact hHostRxRep)
    synAckTx.prepareQuiet
  obtain ⟨ip2, synAckFrame, d2, hFin, hQuiet2, hFLen, hEnc2, hIhl2, hTot2, hTos2, hId2, hDf2,
      hMf2, hOff2, hTtl2, hPr2, hSrc2, hDst2, hOpts2, hPay2⟩ := hEgress
  let iface2 : iface.InterfaceOf R0 MB0 :=
    { p1.iface1 with stack := { p1.iface1.stack with ip := ip2, turn := .Second } }
  let ss2 : AppVecSockets :=
    { ssRx with
      udp_quiet := true
      arrived_changed := false
      tcp := { ssRx.tcp with
        host := synAckTx.hostAfter, now := 0#u64, input := false,
        touched := false, called := false, reported := false } }
  have hPoll2 : iface.InterfaceOf.poll bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
      p1.iface1 loopbackZeroInstant ⟨[p1.synFrame], none⟩ p1.ss1 =
      ok (.SocketStateChanged, iface2, ⟨[synAckFrame], none⟩, ss2) := by
    have hAdv : iface.InterfaceOf.advance_time p1.iface1 loopbackZeroInstant =
        ok (loopbackZeroInstant, p1.iface1) := by
      unfold iface.InterfaceOf.advance_time
      rw [p1.iface1Now]
      apply thenOk (a := 0#i64) rfl
      apply thenOk (a := 0#i64) rfl
      rw [ite_eq_left rfl]
    rw [poll_dispatch, p1.quiet1.medium]
    dsimp only
    rw [poll_medium_dispatch true bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
      p1.iface1 p1.iface1 p1.iface1 loopbackZeroInstant loopbackZeroInstant ⟨[p1.synFrame], none⟩ p1.ss1
      hAdv (by simp [p1.iface1Changed])]
    rw [p1.quiet1.lastNow, clock_micros_zero p1.iface1Now, clockedSockets_fine _ fine,
      p1.ss1ConfigGen, ite_eq_right (by simp)]
    apply thenOk3 hPrePull
    apply thenOk4 hRecv
    apply thenOk3 hPull
    exact hFin
  exact ⟨{
    serverSynRcvd, serverReports := hReports.trans f.closed_reports, serverInputHot := hHot f.closedMask,
    serverColdTx := hReady.nativeColdTx, serverColdRx := hReady.nativeColdRx,
    cliIss64, cliNext64, cliEdge64,
    cliIssVal := hCliIss, cliNextVal := hCliNext, cliEdgeVal := hCliEdge,
    synAckTx, iface2, synAckFrame, ss2, ipDatagram := d2,
    poll2 := hPoll2, quiet2 := hQuiet2,
    iface2Now := p1.iface1Now, iface2Changed := p1.iface1Changed,
    iface2ConfigGen := rfl, ss2ConfigGen := p1.ss1ConfigGen,
    ss2TcpHost := rfl, ss2TcpDueAt := rfl,
    ss2TcpInput := rfl, ss2TcpTouched := rfl, ss2TcpCalled := rfl, ss2TcpReported := rfl,
    ss2TcpPending := p1.ss1TcpPending, ss2TcpRoomGiven := p1.ss1TcpRoomGiven,
    ss2TcpCount := p1.ss1TcpCount, ss2UdpCount := p1.ss1UdpCount,
    ss2UdpSendErr := p1.ss1UdpSendErr, ss2UdpDeferredAt := p1.ss1UdpDeferredAt,
    ss2TcpSet := p1.ss1TcpSet,
    ss2TcpEntries := p1.ss1TcpEntries,
    frameLen := hFLen, ipv4Encodes := hEnc2, ipIhl := hIhl2, ipTotalLen := hTot2,
    ipTos := hTos2, ipId := hId2, ipDf := hDf2, ipMf := hMf2, ipFragOff := hOff2,
    ipTtl := hTtl2, ipProto := hPr2, ipSrc := hSrc2, ipDst := hDst2, ipOptions := hOpts2,
    ipPayloadSynAck := hPay2 }, hServer, hServer.earlyLen.trans hEarly,
    hServer.lastKeepAlive.trans hKeepAlive, hAfterStorage hStorage⟩

theorem bare_ip_loopback_tcp_poll2_syn_ack_with_final_ack_guards
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpPairFixture sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
    {serverPort clientPort : U16}
    (hPortsNe : serverPort ≠ clientPort)
    {opened : BareIpLoopbackTcpOpenedState f serverPort clientPort}
    (p1 : BareIpLoopbackPoll1SynOutcome opened) :
    ∃ p2 : BareIpLoopbackPoll2SynAckOutcome hPortsNe p1,
      BareIpLoopbackServerSynAckFields p2.serverSynRcvd p2.synAckTx.serverAfter p2.synAckTx.srvNext64 ∧
      p2.synAckTx.serverAfter.early.len = 0#usize ∧
      p2.synAckTx.serverAfter.incarnation.last_keep_alive = seq.FAR := by
  obtain ⟨p2, hFields, hEarly, hKeep, _⟩ :=
    bare_ip_loopback_tcp_poll2_syn_ack_with_final_ack_storage hPortsNe p1
  exact ⟨p2, hFields, hEarly, hKeep⟩

theorem bare_ip_loopback_tcp_poll2_syn_ack_with_server_fields
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpPairFixture sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
    {serverPort clientPort : U16}
    (hPortsNe : serverPort ≠ clientPort)
    {opened : BareIpLoopbackTcpOpenedState f serverPort clientPort}
    (p1 : BareIpLoopbackPoll1SynOutcome opened) :
    ∃ p2 : BareIpLoopbackPoll2SynAckOutcome hPortsNe p1,
      BareIpLoopbackServerSynAckFields p2.serverSynRcvd p2.synAckTx.serverAfter p2.synAckTx.srvNext64 := by
  obtain ⟨p2, hFields, _, _⟩ := bare_ip_loopback_tcp_poll2_syn_ack_with_final_ack_guards hPortsNe p1
  exact ⟨p2, hFields⟩

/-- The actual second poll on the bare-IP loopback server/client pair carrying the SYN
frame emitted by the first poll: delivers the SYN to server `row 0` (`Listen -> SynReceived`),
empties the receive queue, and emits the exact 52-byte IPv4+TCP SYN-ACK frame. -/
theorem bare_ip_loopback_tcp_poll2_syn_ack
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpPairFixture sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
    {serverPort clientPort : U16}
    (hPortsNe : serverPort ≠ clientPort)
    {opened : BareIpLoopbackTcpOpenedState f serverPort clientPort}
    (p1 : BareIpLoopbackPoll1SynOutcome opened) :
    Nonempty (BareIpLoopbackPoll2SynAckOutcome hPortsNe p1) := by
  obtain ⟨p2, _⟩ := bare_ip_loopback_tcp_poll2_syn_ack_with_server_fields hPortsNe p1
  exact ⟨p2⟩

/-- End-to-end constructive bare-IP loopback TCP SYN crossing witness:
`InterfaceOf.new` + `configure` (`192.0.2.1/32`, MTU `1500`) + `SocketSet.new` +
`add_tcp` x 2 + `listen` + `connect` + omitted-poll / wrong-handle negative checks +
The first poll (exact 52-byte IPv4+TCP SYN egress) and the second poll (SYN delivery to server
`row 0`, `Listen -> SynReceived`, and exact 52-byte IPv4+TCP SYN-ACK egress). -/
structure BareIpLoopbackTcpSynCrossingWitness
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (id : U32) (tcpKey udpKey : Array U8 32#usize)
    (serverPort clientPort : U16) (hPortsNe : serverPort ≠ clientPort) where
  fixture : BareIpLoopbackTcpPairFixture sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey
  opened : BareIpLoopbackTcpOpenedState fixture serverPort clientPort
  poll1 : BareIpLoopbackPoll1SynOutcome opened
  poll2 : BareIpLoopbackPoll2SynAckOutcome hPortsNe poll1

/-- Constructive bare-IP loopback TCP SYN crossing theorem: builds the full
interface, two-row socket set, listen/connect pair, negative checks, the first poll
SYN egress, and the second poll SYN ingress + SYN-ACK egress with zero caller setup or
poll premises (requiring only nonzero distinct ports). -/
theorem bare_ip_loopback_tcp_syn_crossing
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (id : U32) (tcpKey udpKey : Array U8 32#usize)
    (serverPort clientPort : U16)
    (hServerPortNz : serverPort ≠ 0#u16)
    (hClientPortNz : clientPort ≠ 0#u16)
    (hPortsNe : serverPort ≠ clientPort) :
    Nonempty (BareIpLoopbackTcpSynCrossingWitness sources ports ipv4Ids id tcpKey udpKey
      serverPort clientPort hPortsNe) := by
  obtain ⟨fixture⟩ :=
    bare_ip_loopback_tcp_pair_fixture sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey
  obtain ⟨opened⟩ :=
    bare_ip_loopback_tcp_open_pair fixture serverPort clientPort hServerPortNz hClientPortNz
  obtain ⟨poll1⟩ := bare_ip_loopback_tcp_poll1_syn_egress opened
  obtain ⟨poll2⟩ := bare_ip_loopback_tcp_poll2_syn_ack hPortsNe poll1
  exact ⟨{ fixture, opened, poll1, poll2 }⟩

/-- Concrete zero-port-premise instantiation of `bare_ip_loopback_tcp_syn_crossing`
at server port `8080` and client port `49152`. -/
theorem bare_ip_loopback_tcp_syn_crossing_concrete
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (id : U32) (tcpKey udpKey : Array U8 32#usize) :
    Nonempty (BareIpLoopbackTcpSynCrossingWitness sources ports ipv4Ids id tcpKey udpKey
      8080#u16 49152#u16 (by decide)) :=
  bare_ip_loopback_tcp_syn_crossing sources ports ipv4Ids id tcpKey udpKey 8080#u16 49152#u16
    (by decide) (by decide) (by decide)

#print axioms ipv4_encodes_drop20_eq_payload
#print axioms bare_ip_loopback_receive_one_tcp_frame
#print axioms BareIpLoopbackPoll2SynAckOutcome
#print axioms bare_ip_loopback_tcp_poll2_syn_ack
#print axioms bare_ip_loopback_tcp_poll2_syn_ack_with_server_fields
#print axioms bare_ip_loopback_tcp_poll2_syn_ack_with_final_ack_guards
#print axioms bare_ip_loopback_tcp_poll2_syn_ack_with_final_ack_storage
#print axioms BareIpLoopbackTcpSynCrossingWitness
#print axioms bare_ip_loopback_tcp_syn_crossing
#print axioms bare_ip_loopback_tcp_syn_crossing_concrete

end StackGlue.Poll
