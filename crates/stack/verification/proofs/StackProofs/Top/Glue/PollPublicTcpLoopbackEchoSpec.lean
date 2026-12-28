import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoAnchor
import TcpLayer.Effect.Output.TextUntimed
import StackProofs.Lemmas.StandardMessages

/-! # Constructive bare-IP loopback TCP echo over real `InterfaceOf.poll` steps

Starting from any post-handshake `LoopbackTcpEstablishedPairAnchor` (covering
both the two-row `handoffFullUnarmed` and three-row `handoffWithRearm`
fixtures), constructively executes the complete five-poll native echo trace:
1. Client `TcpSockets.send_slice` of `b"hello\n"` (`Ok 6#usize`, room check).
2. First echo poll (`InterfaceOf.poll` on empty queue): emits exact 46-byte
   IPv4+TCP `PSH|ACK` frame carrying `b"hello\n"`.
3. Second echo poll (`InterfaceOf.poll` carrying client frame): delivers `b"hello\n"`
   into server row `0`'s contiguous receive ring and emits 40-byte server ACK.
4. Server README path (`peek_slice` + `send_slice` + `consume` of exact sent
   count `6#usize`), plus `consume` past-first-run refusal (`Err InvalidCount`
   on `7#usize`) and an intermediate `recv_slice` counterpart theorem.
5. Third echo poll (`InterfaceOf.poll` carrying server ACK): clears client send
   ring and emits exact 46-byte echoed `PSH|ACK` frame carrying `b"hello\n"`.
6. Fourth echo poll (`InterfaceOf.poll` carrying server echo): delivers `b"hello\n"`
   into client row `1`'s contiguous receive ring and emits 40-byte client ACK.
7. Client `TcpSockets.recv_slice`: returns exact `Ok 6#usize` and exact
   `b"hello\n"` bytes, clearing client receive ring.
8. Fifth echo poll (`InterfaceOf.poll` carrying client ACK): clears server send
   ring with quiet egress, returning a pristine post-echo
   `LoopbackTcpEstablishedPairAnchor` (preserving optional row `2` listener). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv TcpLayerTopDataRing

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (standardMessages)
local notation:max "wireBytes" l:max => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

private abbrev udpSockMem := vecUdpSocketsMemory .Off
private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst
private abbrev tcpRows := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- Concrete IPv4 send request metadata for a 26-byte TCP data segment
(`192.0.2.1 -> 192.0.2.1`, protocol `6`, `DF = Want`). -/
def loopbackData26IpSend : fictionet_interface_datagrams.IpSend U32 Unit :=
  { source := .V4 loopbackIpv4Octets
    destination := .V4 loopbackIpv4Octets
    protocol := 6#u8
    tos := 0#u8
    hop_limit := none
    df_mode := .Want
    options := ()
    payload := 26#u32
    receiver_limit := none
    initializing := false }

/-- Concrete IPv4 send request metadata for a 20-byte header-only TCP segment
(pure ACK or FIN+ACK, `192.0.2.1 -> 192.0.2.1`, protocol `6`, `DF = Want`). -/
def loopbackHdr20IpSend : fictionet_interface_datagrams.IpSend U32 Unit :=
  { source := .V4 loopbackIpv4Octets
    destination := .V4 loopbackIpv4Octets
    protocol := 6#u8
    tos := 0#u8
    hop_limit := none
    df_mode := .Want
    options := ()
    payload := 20#u32
    receiver_limit := none
    initializing := false }

/-- Lower-layer TCP `prepare`/`emit`/`take_with_mtu` witnesses for the five
echo polls starting from a post-handshake `LoopbackTcpEstablishedPairAnchor`. -/
structure LoopbackTcpEchoWireSteps {serverPort clientPort : U16}
    {tail : LoopbackListenerReplenishTail serverPort}
    (a : LoopbackTcpEstablishedPairAnchor serverPort clientPort tail) where
  clientRowQueued : LoopbackTcpRow
  host1Prep : AppVecTcpHost
  host1After : AppVecTcpHost
  clientRowSent : LoopbackTcpRow
  clientDataSegBytes : List UInt8
  poll1Prep : ∀ hostQ : AppVecTcpHost,
    hostQ = { a.ss0.tcp.host with
      text_untimed := a.ss0.tcp.host.text_untimed || TcpEffect.textUntimed clientRowQueued
      rows := loopbackTcpRowsOf a.serverRow0 clientRowQueued tail.extraRow } →
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare vecTcpMemory hostQ 0#u64 =
      ok (some { len := 26#usize, requested := loopbackData26IpSend, least := 0#usize }, host1Prep)
  poll1Emit : ∀ out : Slice U8, out.length = 26 →
    ∃ out' : Slice U8,
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit vecTcpMemory host1Prep 0#u64 out =
        ok (host1After, out') ∧
      out'.length = 26 ∧ TcpSegmentRfc.tb out'.val = clientDataSegBytes
  host1Rows : host1After.rows = loopbackTcpRowsOf a.serverRow0 clientRowSent tail.extraRow
  host1Owed : host1After.owed_len = 0#usize
  host1Def : host1After.deferred_mask = 0#u8
  host1Rep : host1After.reports_owed = false
  host1Mtu : host1After.device_mtu = 1500#u32
  host1Micros : host1After.micros = 0#u64
  poll1Quiet : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare vecTcpMemory host1After 0#u64 =
    ok (none, host1After)
  -- Second echo poll: server receives clientDataSegBytes and emits 20-byte ACK
  host2Rx : AppVecTcpHost
  host2Prep : AppVecTcpHost
  host2After : AppVecTcpHost
  serverRowRx : LoopbackTcpRow
  serverAckSegBytes : List UInt8
  poll2Take : ∀ seg : Slice U8, TcpSegmentRfc.tb seg.val = clientDataSegBytes →
    Tcp.take_with_mtu vecTcpMemory host1After
      (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) seg .Taken false 0#u64 1500#u32 =
      ok (.Row 0#usize, host2Rx)
  host2RxRep : host2Rx.reports_owed = false
  poll2Prep : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare vecTcpMemory host2Rx 0#u64 =
    ok (some { len := 20#usize, requested := loopbackHdr20IpSend, least := 0#usize }, host2Prep)
  poll2Emit : ∀ out : Slice U8, out.length = 20 →
    ∃ out' : Slice U8,
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit vecTcpMemory host2Prep 0#u64 out =
        ok (host2After, out') ∧
      out'.length = 20 ∧ TcpSegmentRfc.tb out'.val = serverAckSegBytes
  host2Rows : host2After.rows = loopbackTcpRowsOf serverRowRx clientRowSent tail.extraRow
  host2Owed : host2After.owed_len = 0#usize
  host2Def : host2After.deferred_mask = 0#u8
  host2Rep : host2After.reports_owed = false
  host2Mtu : host2After.device_mtu = 1500#u32
  host2Clock : host2After.clock = 0#u64
  poll2Quiet : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare vecTcpMemory host2After 0#u64 =
    ok (none, host2After)
  -- Server row after second echo poll: exact readable b"hello\n" run, ready for README peek+send+consume & recv_slice
  serverRxEst : serverRowRx.incarnation.state = .Established
  serverRxNotOrph : serverRowRx.orphaned = false
  serverRxNoFin : serverRowRx.incarnation.send.fin = .None
  serverRxGen : serverRowRx.generation = a.serverRow0.generation
  serverRxSendEmpty : serverRowRx.send_buffer.len = 0#usize
  serverRxSendRing : RingWf (bufLaw vecTcpStorageLaws) serverRowRx.send_buffer
  serverRxSendRoom : 6 ≤ ((bufLaw vecTcpStorageLaws).view serverRowRx.send_buffer.storage).length -
    serverRowRx.send_buffer.len.val
  serverRxSendLimit : serverRowRx.incarnation.send.una.val +
    ((bufLaw vecTcpStorageLaws).view serverRowRx.send_buffer.storage).length + 4 +
    seq.CYCLE.val < seq.LIMIT.val
  serverRxRecvRing : RingWf (bufLaw vecTcpStorageLaws) serverRowRx.recv_buffer
  serverRxRecvLen : serverRowRx.recv_buffer.len = 6#usize
  serverRxEarlyEmpty : serverRowRx.early.len = 0#usize
  serverRxColdRx : (serverRowRx.incarnation.cold_mask &&& conn.COLD_RX) = 0#u8
  serverRxWinBound : serverRowRx.incarnation.recv.edge.val - serverRowRx.incarnation.recv.next.val ≤ 1073741824
  serverRxRecvShift : serverRowRx.incarnation.agreed.receive_shift.val ≤ 14
  serverRxRecvNextLim : serverRowRx.incarnation.recv.next.val ≤ seq.LIMIT.val - 2
  serverRxReady : ∃ empty : Slice U8, empty.length = 0 ∧
    stream.ready_of bRef bMut eRef eMut serverRowRx = ok (loopbackEchoPayload, empty)
  serverRxReadable : ∃ empty : Slice U8, empty.length = 0 ∧
    stream.Tcp.readable vecTcpMemory host2After { row := 0#usize, generation := a.serverRow0.generation } =
      ok (loopbackEchoPayload, empty)
  serverRxWinWide : ∃ (win cap : U64),
    conn.Conn.receive_window bRef bMut eRef eMut
      { serverRowRx with recv_buffer := { serverRowRx.recv_buffer with start := 0#usize, len := 0#usize } } = ok win ∧
    ring.Ring.capacity bRef bMut
      { serverRowRx.recv_buffer with start := 0#usize, len := 0#usize } = ok (UScalar.cast .Usize cap) ∧
    ∃ prod, 2#u64 * win = ok prod ∧ ¬ (prod ≤ cap) ∧ cap.val < 2 ^ UScalarTy.Usize.numBits
  -- Third echo poll: client receives serverAckSegBytes, server emits 26-byte echoed PSH|ACK
  hostSrvConsumed : AppVecTcpHost
  hostSrvConsumedMicros : hostSrvConsumed.micros = 0#u64
  host3Rx : AppVecTcpHost
  host3Prep : AppVecTcpHost
  host3After : AppVecTcpHost
  serverRowEchoSent : LoopbackTcpRow
  clientRowAcked : LoopbackTcpRow
  serverEchoSegBytes : List UInt8
  serverSendConsumeRun : ∃ tsSend tsCons,
    sockets.tcp_data.TcpSockets.send_slice vecTcpSocketsMemory
      { a.ss0.tcp with
        host := host2After, now := 0#u64, due_at := 0#u64,
        input := false, touched := false, called := false, reported := false, room_given := false }
      a.hAccepted loopbackEchoPayload = ok (.Ok 6#usize, tsSend) ∧
    sockets.tcp_data.TcpSockets.consume vecTcpSocketsMemory tsSend a.hAccepted 6#usize = ok (.Ok (), tsCons) ∧
    tsCons.host = hostSrvConsumed
  poll3Take : ∀ seg : Slice U8, TcpSegmentRfc.tb seg.val = serverAckSegBytes →
    Tcp.take_with_mtu vecTcpMemory hostSrvConsumed
      (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) seg .Taken false 0#u64
      hostSrvConsumed.device_mtu = ok (.Row 1#usize, host3Rx)
  host3RxRep : host3Rx.reports_owed = false
  poll3Prep : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare vecTcpMemory host3Rx 0#u64 =
    ok (some { len := 26#usize, requested := loopbackData26IpSend, least := 0#usize }, host3Prep)
  poll3Emit : ∀ out : Slice U8, out.length = 26 →
    ∃ out' : Slice U8,
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit vecTcpMemory host3Prep 0#u64 out =
        ok (host3After, out') ∧
      out'.length = 26 ∧ TcpSegmentRfc.tb out'.val = serverEchoSegBytes
  host3Rows : host3After.rows = loopbackTcpRowsOf serverRowEchoSent clientRowAcked tail.extraRow
  host3Owed : host3After.owed_len = 0#usize
  host3Def : host3After.deferred_mask = 0#u8
  host3Rep : host3After.reports_owed = false
  host3Mtu : host3After.device_mtu = 1500#u32
  host3Micros : host3After.micros = 0#u64
  poll3Quiet : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare vecTcpMemory host3After 0#u64 =
    ok (none, host3After)
  -- Fourth echo poll: client receives serverEchoSegBytes, emits 20-byte ACK
  host4Rx : AppVecTcpHost
  host4Prep : AppVecTcpHost
  host4After : AppVecTcpHost
  clientRowRx : LoopbackTcpRow
  clientAckSegBytes : List UInt8
  poll4Take : ∀ seg : Slice U8, TcpSegmentRfc.tb seg.val = serverEchoSegBytes →
    Tcp.take_with_mtu vecTcpMemory host3After
      (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) seg .Taken false 0#u64 1500#u32 =
      ok (.Row 1#usize, host4Rx)
  host4RxRep : host4Rx.reports_owed = false
  poll4Prep : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare vecTcpMemory host4Rx 0#u64 =
    ok (some { len := 20#usize, requested := loopbackHdr20IpSend, least := 0#usize }, host4Prep)
  poll4Emit : ∀ out : Slice U8, out.length = 20 →
    ∃ out' : Slice U8,
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit vecTcpMemory host4Prep 0#u64 out =
        ok (host4After, out') ∧
      out'.length = 20 ∧ TcpSegmentRfc.tb out'.val = clientAckSegBytes
  host4Rows : host4After.rows = loopbackTcpRowsOf serverRowEchoSent clientRowRx tail.extraRow
  host4Owed : host4After.owed_len = 0#usize
  host4Def : host4After.deferred_mask = 0#u8
  host4Rep : host4After.reports_owed = false
  host4Mtu : host4After.device_mtu = 1500#u32
  host4Micros : host4After.micros = 0#u64
  poll4Quiet : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare vecTcpMemory host4After 0#u64 =
    ok (none, host4After)
  -- Client row after fourth echo poll: exact readable b"hello\n" run for client recv_slice
  clientRxEst : clientRowRx.incarnation.state = .Established
  clientRxNotOrph : clientRowRx.orphaned = false
  clientRxRecvLen : clientRowRx.recv_buffer.len = 6#usize
  clientRxEarlyEmpty : clientRowRx.early.len = 0#usize
  clientRxColdRx : (clientRowRx.incarnation.cold_mask &&& conn.COLD_RX) = 0#u8
  clientRxReady : ∃ empty : Slice U8, empty.length = 0 ∧
    stream.ready_of bRef bMut eRef eMut clientRowRx = ok (loopbackEchoPayload, empty)
  clientRxWinWide : ∃ (win cap : U64),
    conn.Conn.receive_window bRef bMut eRef eMut
      { clientRowRx with recv_buffer := { clientRowRx.recv_buffer with start := 0#usize, len := 0#usize } } = ok win ∧
    ring.Ring.capacity bRef bMut
      { clientRowRx.recv_buffer with start := 0#usize, len := 0#usize } = ok (UScalar.cast .Usize cap) ∧
    ∃ prod, 2#u64 * win = ok prod ∧ ¬ (prod ≤ cap) ∧ cap.val < 2 ^ UScalarTy.Usize.numBits
  -- Fifth echo poll: server receives clientAckSegBytes, returns to pristine Established pair
  host5After : AppVecTcpHost
  serverRowFinal : LoopbackTcpRow
  clientRowFinal : LoopbackTcpRow
  serverSeq1 : U64
  clientSeq1 : U64
  serverSeq1Val : serverSeq1.val = a.serverSeq0.val + 6
  clientSeq1Val : clientSeq1.val = a.clientSeq0.val + 6
  poll5Take : ∀ hostCliRead : AppVecTcpHost,
    hostCliRead =
      { host4After with
        rows := loopbackTcpRowsOf serverRowEchoSent
          { clientRowRx with recv_buffer := { clientRowRx.recv_buffer with start := 0#usize, len := 0#usize } }
          tail.extraRow } →
    ∀ seg : Slice U8, TcpSegmentRfc.tb seg.val = clientAckSegBytes →
      Tcp.take_with_mtu vecTcpMemory hostCliRead
        (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) seg .Taken false 0#u64 1500#u32 =
        ok (.Row 0#usize, host5After)
  host5Rows : host5After.rows = loopbackTcpRowsOf serverRowFinal clientRowFinal tail.extraRow
  host5Clock : host5After.clock = 0#u64
  host5Mtu : host5After.device_mtu = 1500#u32
  host5Micros : host5After.micros = 0#u64
  host5Owed : host5After.owed_len = 0#usize
  host5Def : host5After.deferred_mask = 0#u8
  host5Prep : host5After.prepared = .Nothing
  host5Rep : host5After.reports_owed = false
  host5CookieNone : host5After.cookie_sent_at = none
  poll5Quiet : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare vecTcpMemory host5After 0#u64 =
    ok (none, host5After)
  serverFinalGen : serverRowFinal.generation = a.serverRow0.generation
  clientFinalGen : clientRowFinal.generation = a.clientRow0.generation
  serverFinalEst : LoopbackTcpEstablishedRowFields serverRowFinal serverPort clientPort serverSeq1 clientSeq1
  clientFinalEst : LoopbackTcpEstablishedRowFields clientRowFinal clientPort serverPort clientSeq1 serverSeq1
  -- Exact client send and lookup of the complete returned row.
  clientSendRun : ∃ ts,
    sockets.tcp_data.TcpSockets.send_slice vecTcpSocketsMemory a.ss0.tcp a.hClient
      loopbackEchoPayload = ok (.Ok 6#usize, ts) ∧
    tcpRows.row ts.host.rows 1#usize = ok (some clientRowQueued)

/-- Complete constructive echo outcome over real `InterfaceOf.poll` steps and
native `TcpSockets.{send_slice,peek_slice,consume,recv_slice}` calls. -/
structure BareIpLoopbackTcpEchoOutcome {serverPort clientPort : U16}
    {tail : LoopbackListenerReplenishTail serverPort}
    (a : LoopbackTcpEstablishedPairAnchor serverPort clientPort tail)
    (scratch clientOut : Slice U8) where
  ssCliSend : AppVecSockets
  iface1 : iface.InterfaceOf R0 MB0
  iface2 : iface.InterfaceOf R0 MB0
  iface3 : iface.InterfaceOf R0 MB0
  iface4 : iface.InterfaceOf R0 MB0
  iface5 : iface.InterfaceOf R0 MB0
  ss1 : AppVecSockets
  ss2 : AppVecSockets
  ssShown : AppVecSockets
  ssSrvSend : AppVecSockets
  ssSrvConsumed : AppVecSockets
  ss3 : AppVecSockets
  ss4 : AppVecSockets
  ssCliRead : AppVecSockets
  ss5 : AppVecSockets
  clientDataFrame : Slice U8
  serverAckFrame : Slice U8
  serverEchoFrame : Slice U8
  clientAckFrame : Slice U8
  d1 : FictionetSpec.Ip.Ipv4Datagram
  d2 : FictionetSpec.Ip.Ipv4Datagram
  d3 : FictionetSpec.Ip.Ipv4Datagram
  d4 : FictionetSpec.Ip.Ipv4Datagram
  peekOut : Slice U8
  clientOut' : Slice U8
  echoAnchor : LoopbackTcpEstablishedPairAnchor serverPort clientPort tail
  clientSendCall : sockets.tcp_data.TcpSockets.send_slice vecTcpSocketsMemory a.ss0.tcp a.hClient
    loopbackEchoPayload = ok (.Ok 6#usize, ssCliSend.tcp)
  poll1 : iface.InterfaceOf.poll bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
    a.iface0 loopbackZeroInstant (⟨[], none⟩ : BareIpLoopbackState) ssCliSend =
    ok (iface.PollResult.SocketStateChanged, iface1, ⟨[clientDataFrame], none⟩, ss1)
  poll2 : iface.InterfaceOf.poll bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
    iface1 loopbackZeroInstant (⟨[clientDataFrame], none⟩ : BareIpLoopbackState) ss1 =
    ok (iface.PollResult.SocketStateChanged, iface2, ⟨[serverAckFrame], none⟩, ss2)
  serverPeekCall : sockets.tcp_data.TcpSockets.peek_slice vecTcpSocketsMemory ss2.tcp a.hAccepted scratch =
    ok (.Ok 6#usize, ssShown.tcp, peekOut)
  serverPeekBytes : peekOut.val = loopbackEchoPayload.val ++ scratch.val.drop 6
  serverConsumePastRefusal : sockets.tcp_data.TcpSockets.consume vecTcpSocketsMemory ssShown.tcp a.hAccepted 7#usize =
    ok (.Err .InvalidCount, ssShown.tcp)
  serverSendCall : sockets.tcp_data.TcpSockets.send_slice vecTcpSocketsMemory ssShown.tcp a.hAccepted
    loopbackEchoPayload = ok (.Ok 6#usize, ssSrvSend.tcp)
  serverConsumeCall : sockets.tcp_data.TcpSockets.consume vecTcpSocketsMemory ssSrvSend.tcp a.hAccepted 6#usize =
    ok (.Ok (), ssSrvConsumed.tcp)
  poll3 : iface.InterfaceOf.poll bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
    iface2 loopbackZeroInstant (⟨[serverAckFrame], none⟩ : BareIpLoopbackState) ssSrvConsumed =
    ok (iface.PollResult.SocketStateChanged, iface3, ⟨[serverEchoFrame], none⟩, ss3)
  poll4 : iface.InterfaceOf.poll bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
    iface3 loopbackZeroInstant (⟨[serverEchoFrame], none⟩ : BareIpLoopbackState) ss3 =
    ok (iface.PollResult.SocketStateChanged, iface4, ⟨[clientAckFrame], none⟩, ss4)
  clientRecvCall : sockets.tcp_data.TcpSockets.recv_slice vecTcpSocketsMemory ss4.tcp a.hClient clientOut =
    ok (.Ok 6#usize, ssCliRead.tcp, clientOut')
  clientRecvBytes : clientOut'.val = loopbackEchoPayload.val ++ clientOut.val.drop 6
  clientRecvLen : clientOut'.length = clientOut.length
  poll5 : iface.InterfaceOf.poll bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
    iface4 loopbackZeroInstant (⟨[clientAckFrame], none⟩ : BareIpLoopbackState) ssCliRead =
    ok (iface.PollResult.SocketStateChanged, iface5, ⟨[], none⟩, ss5)
  frame1Enc : FictionetSpec.Ip.Ipv4Encodes d1 (wireBytes clientDataFrame.val)
  frame2Enc : FictionetSpec.Ip.Ipv4Encodes d2 (wireBytes serverAckFrame.val)
  frame3Enc : FictionetSpec.Ip.Ipv4Encodes d3 (wireBytes serverEchoFrame.val)
  frame4Enc : FictionetSpec.Ip.Ipv4Encodes d4 (wireBytes clientAckFrame.val)
  echoAnchorIface : echoAnchor.iface0 = iface5
  echoAnchorSs : echoAnchor.ss0 = ss5
  echoAnchorAccepted : echoAnchor.hAccepted = a.hAccepted
  echoAnchorClient : echoAnchor.hClient = a.hClient
  echoAnchorServerSeq : echoAnchor.serverSeq0.val = a.serverSeq0.val + 6
  echoAnchorClientSeq : echoAnchor.clientSeq0.val = a.clientSeq0.val + 6

theorem loopback_take_from_frame (frame : Slice U8) (d : FictionetSpec.Ip.Ipv4Datagram)
    (segBytes : List UInt8)
    (hEnc : FictionetSpec.Ip.Ipv4Encodes d (wireBytes frame.val))
    (hIhl : d.header.ihl.toNat = 5) (hPay : d.payload = segBytes)
    (seg : Slice U8) (hVal : seg.val = frame.val.drop 20) :
    TcpSegmentRfc.tb seg.val = segBytes := by
  rw [hVal, ipv4_encodes_drop20_eq_payload frame d hEnc hIhl, hPay]

theorem row_of_of_same_entries {ts ts' : sockets.tcp.TcpSockets Unit
    (alloc.vec.Vec sockets.TcpEntry) (alloc.vec.Vec U8)
    (alloc.vec.Vec fictionet_layer_tcp.assemble.Run) (alloc.vec.Vec LoopbackTcpRow)
    (alloc.vec.Vec fictionet_layer_tcp.Owed)}
    {h : sockets.TcpHandle} {r : core.result.Result Usize Unit}
    (hEnt : ts'.entries = ts.entries)
    (hRow : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ts h = ok r) :
    sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ts' h = ok r := by
  unfold sockets.tcp.TcpSockets.row_of at hRow ⊢; rw [hEnt]; exact hRow

theorem recv_name_of_same_entries {ts ts' : sockets.tcp.TcpSockets Unit
    (alloc.vec.Vec sockets.TcpEntry) (alloc.vec.Vec U8)
    (alloc.vec.Vec fictionet_layer_tcp.assemble.Run) (alloc.vec.Vec LoopbackTcpRow)
    (alloc.vec.Vec fictionet_layer_tcp.Owed)}
    {at_ : Usize} {r : core.result.Result fictionet_interface_streams.tcp.TcpName sockets.tcp.RecvError}
    (hEnt : ts'.entries = ts.entries)
    (hNm : sockets.tcp_data.TcpSockets.recv_name vecTcpSocketsMemory ts at_ = ok r) :
    sockets.tcp_data.TcpSockets.recv_name vecTcpSocketsMemory ts' at_ = ok r := by
  unfold sockets.tcp_data.TcpSockets.recv_name sockets.tcp.TcpSockets.name_at at hNm ⊢; rw [hEnt]; exact hNm


end StackGlue.Poll
