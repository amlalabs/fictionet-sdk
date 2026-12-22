import StackProofs.Top.Glue.PollTcpRowReads
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoSpec

/-! # Constructive bare-IP loopback TCP graceful close, settling, reuse & refusal spec

Defines:
1. `LoopbackStaleHandleRefusals` and `loopbackStaleHandleRefusals_of_row_of_err`:
   bundles all eight executable native stale-handle refusals (`row_of`,
   `status`, `recv_slice`, `send_slice`, `peek_slice`, `consume`, `close`,
   `release_tcp`).
2. `LoopbackTcpCloseWireSteps`: lower-layer TCP `prepare`/`emit`/`take_with_mtu`
   witnesses for the five graceful-close and settling polls.
3. `BareIpLoopbackTcpCloseReuseOutcome`: complete constructive witness bundling
   client `close`, the first two close polls, server `status` (`may_recv = false`,
   `send_queue = 0`), server `close` + `release_tcp` (immediate all-8 refusals
   and pre-settle `add_tcp = Err ()` in the two-row fixture), the remaining
   three close and settling polls (settling slot `0` from `Use.Leaving` to
   `Use.Free` with preserved `generation`), and same-slot native `add_tcp`
   reuse preserving `hClient` and optional replenished listener `hFresh` with
   post-reuse all-8 refusals. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (6000#usize)
local notation:max "wireBytes" l:max => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

private abbrev udpSockMem := vecUdpSocketsMemory .Off
private abbrev tcpRows := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- Full executable native stale-handle refusal bundle across all eight TCP
socket operations (`row_of`, `status`, `recv_slice`, `send_slice`,
`peek_slice`, `consume`, `close`, `release_tcp`). -/
structure LoopbackStaleHandleRefusals (ss : AppVecSockets) (h : sockets.TcpHandle) : Prop where
  rowOfErr : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ss.tcp h = ok (.Err ())
  statusErr : sockets.tcp.TcpSockets.status vecTcpSocketsMemory ss.tcp h = ok (.Err ())
  recvErr : ∀ out : Slice U8,
    sockets.tcp_data.TcpSockets.recv_slice vecTcpSocketsMemory ss.tcp h out =
      ok (.Err .InvalidHandle, ss.tcp, out)
  sendErr : ∀ data : Slice U8,
    sockets.tcp_data.TcpSockets.send_slice vecTcpSocketsMemory ss.tcp h data =
      ok (.Err .InvalidHandle, ss.tcp)
  peekErr : ∀ out : Slice U8,
    sockets.tcp_data.TcpSockets.peek_slice vecTcpSocketsMemory ss.tcp h out =
      ok (.Err .InvalidHandle, out)
  consumeErr : ∀ n : Usize,
    sockets.tcp_data.TcpSockets.consume vecTcpSocketsMemory ss.tcp h n =
      ok (.Err .InvalidHandle, ss.tcp)
  closeErr : sockets.tcp_calls.TcpSockets.close vecTcpSocketsMemory ss.tcp h =
    ok (.Err .InvalidHandle, ss.tcp)
  releaseErr : sockets.SocketSet.release_tcp vecTcpSocketsMemory udpSockMem ss h =
    ok (.Err (), ss)

/-- Any handle rejected by `TcpSockets.row_of` is rejected by all eight native
TCP socket calls with zero state mutation. -/
theorem loopbackStaleHandleRefusals_of_row_of_err {ss : AppVecSockets} {h : sockets.TcpHandle}
    (hRow : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ss.tcp h = ok (.Err ())) :
    LoopbackStaleHandleRefusals ss h :=
  { rowOfErr := hRow,
    statusErr := tcpSockets_status_err_of_row_of_err hRow,
    recvErr := fun _ => tcpSockets_recv_slice_invalid_handle hRow,
    sendErr := fun _ => tcpSockets_send_slice_invalid_handle hRow,
    peekErr := fun _ => tcpSockets_peek_slice_invalid_handle hRow,
    consumeErr := fun _ => tcpSockets_consume_invalid_handle hRow,
    closeErr := tcpSockets_close_invalid_handle hRow,
    releaseErr := socketSet_release_tcp_invalid_handle hRow }

/-- Lower-layer TCP `prepare`/`emit`/`take_with_mtu` witnesses for the five
graceful-close and settling polls starting from a pristine post-echo
`LoopbackTcpEstablishedPairAnchor`. -/
structure LoopbackTcpCloseWireSteps {serverPort clientPort : U16}
    {tail : LoopbackListenerReplenishTail serverPort}
    (a : LoopbackTcpEstablishedPairAnchor serverPort clientPort tail) where
  -- First close poll: client (FinWait1, fin := Queued) emits 20-byte FIN|ACK
  host1Prep : AppVecTcpHost
  host1After : AppVecTcpHost
  clientRowFinSent : LoopbackTcpRow
  clientFinSegBytes : List UInt8
  poll1Prep : ∀ hostC : AppVecTcpHost,
    hostC = { a.ss0.tcp.host with
      rows := loopbackTcpRowsOf a.serverRow0
        { a.clientRow0 with
          incarnation := { a.clientRow0.incarnation with
            state := .FinWait1,
            cold_mask := a.clientRow0.incarnation.cold_mask &&& (~~~conn.COLD_IW),
            send := { a.clientRow0.incarnation.send with fin := .Queued } },
          owes := true, changed := true }
        tail.extraRow } →
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare vecTcpMemory hostC 0#u64 =
      ok (some { len := 20#usize, requested := loopbackHdr20IpSend, least := 0#usize }, host1Prep)
  poll1Emit : ∀ out : Slice U8, out.length = 20 →
    ∃ out' : Slice U8,
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit vecTcpMemory host1Prep 0#u64 out =
        ok (host1After, out') ∧
      out'.length = 20 ∧ TcpSegmentRfc.tb out'.val = clientFinSegBytes
  host1Rows : host1After.rows = loopbackTcpRowsOf a.serverRow0 clientRowFinSent tail.extraRow
  host1Owed : host1After.owed_len = 0#usize
  host1Def : host1After.deferred_mask = 0#u8
  host1Rep : host1After.reports_owed = false
  host1Mtu : host1After.device_mtu = 1500#u32
  poll1Quiet : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare vecTcpMemory host1After 0#u64 =
    ok (none, host1After)
  -- Second close poll: server receives client FIN (Established -> CloseWait), emits 20-byte ACK
  host2Rx : AppVecTcpHost
  host2Prep : AppVecTcpHost
  host2After : AppVecTcpHost
  serverRowCw : LoopbackTcpRow
  serverFinAckSegBytes : List UInt8
  poll2Take : ∀ seg : Slice U8, TcpSegmentRfc.tb seg.val = clientFinSegBytes →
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
      out'.length = 20 ∧ TcpSegmentRfc.tb out'.val = serverFinAckSegBytes
  host2Rows : host2After.rows = loopbackTcpRowsOf serverRowCw clientRowFinSent tail.extraRow
  host2Owed : host2After.owed_len = 0#usize
  host2Def : host2After.deferred_mask = 0#u8
  host2Rep : host2After.reports_owed = false
  host2Mtu : host2After.device_mtu = 1500#u32
  host2Clock : host2After.clock = 0#u64
  poll2Quiet : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare vecTcpMemory host2After 0#u64 =
    ok (none, host2After)
  -- Server CloseWait row invariants after second close poll
  srvCwState : serverRowCw.incarnation.state = .CloseWait
  srvCwNotOrph : serverRowCw.orphaned = false
  srvCwNoFin : serverRowCw.incarnation.send.fin = .None
  srvCwSendEmpty : serverRowCw.send_buffer.len = 0#usize
  srvCwRecvEmpty : serverRowCw.recv_buffer.len = 0#usize
  srvCwRepPending : serverRowCw.reports.pending = false
  srvCwNow : serverRowCw.now = 0#u64
  srvCwGen : serverRowCw.generation = a.serverRow0.generation
  -- Third close poll: client receives server ACK (FinWait1 -> FinWait2), server emits FIN (CloseWait -> LastAck)
  host3Rx : AppVecTcpHost
  host3Prep : AppVecTcpHost
  host3After : AppVecTcpHost
  serverRowLastAck : LoopbackTcpRow
  clientRowFw2 : LoopbackTcpRow
  serverFinSegBytes : List UInt8
  poll3Take : ∀ hostRel : AppVecTcpHost,
    hostRel = { host2After with
      rows := loopbackTcpRowsOf
        { serverRowCw with
          incarnation := { serverRowCw.incarnation with
            cold_mask := serverRowCw.incarnation.cold_mask &&& (~~~conn.COLD_IW),
            send := { serverRowCw.incarnation.send with fin := .Queued } },
          orphaned := true, owes := true, changed := true }
        clientRowFinSent tail.extraRow } →
    ∀ seg : Slice U8, TcpSegmentRfc.tb seg.val = serverFinAckSegBytes →
      Tcp.take_with_mtu vecTcpMemory hostRel
        (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) seg .Taken false 0#u64 1500#u32 =
        ok (.Row 1#usize, host3Rx)
  host3RxRep : host3Rx.reports_owed = false
  poll3Prep : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare vecTcpMemory host3Rx 0#u64 =
    ok (some { len := 20#usize, requested := loopbackHdr20IpSend, least := 0#usize }, host3Prep)
  poll3Emit : ∀ out : Slice U8, out.length = 20 →
    ∃ out' : Slice U8,
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit vecTcpMemory host3Prep 0#u64 out =
        ok (host3After, out') ∧
      out'.length = 20 ∧ TcpSegmentRfc.tb out'.val = serverFinSegBytes
  host3Rows : host3After.rows = loopbackTcpRowsOf serverRowLastAck clientRowFw2 tail.extraRow
  host3Owed : host3After.owed_len = 0#usize
  host3Def : host3After.deferred_mask = 0#u8
  host3Rep : host3After.reports_owed = false
  host3Mtu : host3After.device_mtu = 1500#u32
  poll3Quiet : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare vecTcpMemory host3After 0#u64 =
    ok (none, host3After)
  poll3NotClosed : serverRowLastAck.incarnation.state = .LastAck
  -- Fourth close poll: client receives server FIN (FinWait2 -> TimeWait), emits 20-byte final ACK
  host4Rx : AppVecTcpHost
  host4Prep : AppVecTcpHost
  host4After : AppVecTcpHost
  clientRowTw : LoopbackTcpRow
  clientFinalAckSegBytes : List UInt8
  poll4Take : ∀ seg : Slice U8, TcpSegmentRfc.tb seg.val = serverFinSegBytes →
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
      out'.length = 20 ∧ TcpSegmentRfc.tb out'.val = clientFinalAckSegBytes
  host4Rows : host4After.rows = loopbackTcpRowsOf serverRowLastAck clientRowTw tail.extraRow
  host4Owed : host4After.owed_len = 0#usize
  host4Def : host4After.deferred_mask = 0#u8
  host4Rep : host4After.reports_owed = false
  host4Mtu : host4After.device_mtu = 1500#u32
  poll4Quiet : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare vecTcpMemory host4After 0#u64 =
    ok (none, host4After)
  -- Fifth close poll (settling poll): server receives final ACK (LastAck -> Closed), quiet egress
  host5Rx : AppVecTcpHost
  serverRowClosed : LoopbackTcpRow
  poll5Take : ∀ seg : Slice U8, TcpSegmentRfc.tb seg.val = clientFinalAckSegBytes →
    Tcp.take_with_mtu vecTcpMemory host4After
      (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) seg .Taken false 0#u64 1500#u32 =
      ok (.Row 0#usize, host5Rx)
  host5RxRows : host5Rx.rows = loopbackTcpRowsOf serverRowClosed clientRowTw tail.extraRow
  host5RxRep : host5Rx.reports_owed = false
  host5RxPrep : host5Rx.prepared = .Nothing
  srvClosedState : serverRowClosed.incarnation.state = .Closed
  srvClosedNoRep : serverRowClosed.reports.pending = false
  srvClosedNoRst : serverRowClosed.reset = .None
  poll5Quiet : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare vecTcpMemory host5Rx 0#u64 =
    ok (none, host5Rx)

/-- Complete constructive graceful-close, settling, same-slot reuse, and
stale-handle refusal witness over real `InterfaceOf.poll` steps. -/
structure BareIpLoopbackTcpCloseReuseOutcome {serverPort clientPort : U16}
    {tail : LoopbackListenerReplenishTail serverPort}
    (a : LoopbackTcpEstablishedPairAnchor serverPort clientPort tail) where
  ssCliClose : AppVecSockets
  iface1 : iface.InterfaceOf R0 MB0
  iface2 : iface.InterfaceOf R0 MB0
  iface3 : iface.InterfaceOf R0 MB0
  iface4 : iface.InterfaceOf R0 MB0
  iface5 : iface.InterfaceOf R0 MB0
  ss1 : AppVecSockets
  ss2 : AppVecSockets
  ssSrvClose : AppVecSockets
  ssRel : AppVecSockets
  ss3 : AppVecSockets
  ss4 : AppVecSockets
  ss5 : AppVecSockets
  ssReused : AppVecSockets
  clientFinFrame : Slice U8
  serverFinAckFrame : Slice U8
  serverFinFrame : Slice U8
  clientFinalAckFrame : Slice U8
  d1 : FictionetSpec.Ip.Ipv4Datagram
  d2 : FictionetSpec.Ip.Ipv4Datagram
  d3 : FictionetSpec.Ip.Ipv4Datagram
  d4 : FictionetSpec.Ip.Ipv4Datagram
  srvStatusCw : sockets.tcp.TcpStatus
  hReuse : sockets.TcpHandle
  clientCloseCall : sockets.tcp_calls.TcpSockets.close vecTcpSocketsMemory a.ss0.tcp a.hClient =
    ok (.Ok (), ssCliClose.tcp)
  poll1 : iface.InterfaceOf.poll bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
    a.iface0 loopbackZeroInstant (⟨[], none⟩ : BareIpLoopbackState) ssCliClose =
    ok (iface.PollResult.SocketStateChanged, iface1, ⟨[clientFinFrame], none⟩, ss1)
  poll2 : iface.InterfaceOf.poll bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
    iface1 loopbackZeroInstant (⟨[clientFinFrame], none⟩ : BareIpLoopbackState) ss1 =
    ok (iface.PollResult.SocketStateChanged, iface2, ⟨[serverFinAckFrame], none⟩, ss2)
  serverStatusCall : sockets.tcp.TcpSockets.status vecTcpSocketsMemory ss2.tcp a.hAccepted =
    ok (.Ok srvStatusCw)
  serverStatusState : srvStatusCw.state = .CloseWait
  serverStatusMayRecvFalse : srvStatusCw.may_recv = false
  serverStatusSendQueueZero : srvStatusCw.send_queue = 0#usize
  serverCloseCall : sockets.tcp_calls.TcpSockets.close vecTcpSocketsMemory ss2.tcp a.hAccepted =
    ok (.Ok (), ssSrvClose.tcp)
  serverReleaseCall : sockets.SocketSet.release_tcp vecTcpSocketsMemory udpSockMem ssSrvClose a.hAccepted =
    ok (.Ok (), ssRel)
  releasedPending : ssRel.tcp.pending = true
  releasedRefusals : LoopbackStaleHandleRefusals ssRel a.hAccepted
  preSettleFullTwoRow : tail = .fullUnarmed →
    sockets.SocketSet.add_tcp vecTcpSocketsMemory udpSockMem ssRel = ok (.Err (), ssRel)
  poll3 : iface.InterfaceOf.poll bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
    iface2 loopbackZeroInstant (⟨[serverFinAckFrame], none⟩ : BareIpLoopbackState) ssRel =
    ok (iface.PollResult.SocketStateChanged, iface3, ⟨[serverFinFrame], none⟩, ss3)
  poll4 : iface.InterfaceOf.poll bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
    iface3 loopbackZeroInstant (⟨[serverFinFrame], none⟩ : BareIpLoopbackState) ss3 =
    ok (iface.PollResult.SocketStateChanged, iface4, ⟨[clientFinalAckFrame], none⟩, ss4)
  poll5Settle : iface.InterfaceOf.poll bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
    iface4 loopbackZeroInstant (⟨[clientFinalAckFrame], none⟩ : BareIpLoopbackState) ss4 =
    ok (iface.PollResult.SocketStateChanged, iface5, ⟨[], none⟩, ss5)
  settledPendingFalse : ss5.tcp.pending = false
  reuseAddCall : sockets.SocketSet.add_tcp vecTcpSocketsMemory udpSockMem ss5 =
    ok (.Ok hReuse, ssReused)
  reuseSameRow : hReuse.row = a.hAccepted.row
  reuseRowZero : hReuse.row = 0#u32
  reuseFreshTag : hReuse.tag ≠ a.hAccepted.tag
  reuseDistinct : hReuse ≠ a.hAccepted
  reuseLive : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ssReused.tcp hReuse = ok (.Ok 0#usize)
  clientStillLive : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ssReused.tcp a.hClient = ok (.Ok 1#usize)
  replenishedStillLive : ∀ r e hFresh h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11,
    tail = .withRearm r e hFresh h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 →
    sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ssReused.tcp hFresh = ok (.Ok 2#usize)
  postReuseRefusals : LoopbackStaleHandleRefusals ssReused a.hAccepted
  frame1Enc : FictionetSpec.Ip.Ipv4Encodes d1 (wireBytes clientFinFrame.val)
  frame2Enc : FictionetSpec.Ip.Ipv4Encodes d2 (wireBytes serverFinAckFrame.val)
  frame3Enc : FictionetSpec.Ip.Ipv4Encodes d3 (wireBytes serverFinFrame.val)
  frame4Enc : FictionetSpec.Ip.Ipv4Encodes d4 (wireBytes clientFinalAckFrame.val)

#print axioms loopbackStaleHandleRefusals_of_row_of_err

theorem tcp_settle_not_closed {host : AppVecTcpHost} {at_ : Usize} {row : LoopbackTcpRow}
    (hRow : tcpRows.row host.rows at_ = ok (some row))
    (hNotClosed : row.incarnation.state ≠ .Closed) :
    Tcp.settle vecTcpMemory host at_ = ok (false, host) := by
  rw [TcpEffect.Tcp.settle_eq, hRow, Std.bind_ok]
  cases hSt : row.incarnation.state with
  | Closed => exact (hNotClosed hSt).elim
  | _ => simp [hSt]

theorem tcpSockets_status_closeWait_empty
    {ts : sockets.tcp.TcpSockets Unit (alloc.vec.Vec sockets.TcpEntry) (alloc.vec.Vec U8)
      (alloc.vec.Vec fictionet_layer_tcp.assemble.Run) (alloc.vec.Vec LoopbackTcpRow)
      (alloc.vec.Vec fictionet_layer_tcp.Owed)}
    {h : sockets.TcpHandle} {e : sockets.TcpEntry} {row : LoopbackTcpRow}
    (hLook : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ts h = ok (.Ok 0#usize))
    (hAt0 : ts.entries.val[0]? = some e)
    (hOpened : e.opened = some row.generation)
    (hRow0 : tcpRows.row ts.host.rows 0#usize = ok (some row))
    (hCw : row.incarnation.state = .CloseWait)
    (hNotOrph : row.orphaned = false)
    (hSendEmpty : row.send_buffer.len = 0#usize)
    (hRecvEmpty : row.recv_buffer.len = 0#usize) :
    ∃ st : sockets.tcp.TcpStatus,
      sockets.tcp.TcpSockets.status vecTcpSocketsMemory ts h = ok (.Ok st) ∧
      st.state = .CloseWait ∧ st.may_recv = false ∧ st.send_queue = 0#usize ∧ st.recv_queue = 0#usize := by
  have hRow0' : vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
      ts.host.rows 0#usize = ok (some row) := hRow0
  have hStateAt : sockets.tcp.TcpSockets.state_at vecTcpSocketsMemory ts 0#usize = ok .CloseWait := by
    unfold sockets.tcp.TcpSockets.state_at stream.Tcp.row_state
    rw [hRow0', Std.bind_ok]; simp [hCw, tcp_state_of, sockets.tcp.state_of]
  have hGet0 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry)
      ts.entries.slice 0#usize = ok (some e) := by
    unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice
    change ok ts.entries.val[0]? = _; rw [hAt0]
  have hNameAt : sockets.tcp.TcpSockets.name_at vecTcpSocketsMemory ts 0#usize =
      ok (some { row := 0#usize, generation := row.generation }) := by
    unfold sockets.tcp.TcpSockets.name_at
    rw [show vecTcpSocketsMemory.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries =
      ok ts.entries.slice from rfl, Std.bind_ok, hGet0, Std.bind_ok]
    simp [hOpened]
  have hRoomOk : ∃ rm, ring.Ring.room vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
      vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst row.send_buffer = ok rm := by
    unfold ring.Ring.room
    rw [show vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst.as_ref row.send_buffer.storage =
      ok row.send_buffer.storage.slice from rfl, Std.bind_ok, hSendEmpty]
    have ⟨rm, hRm, _⟩ := Library.ok_of_spec (Usize.sub_spec (x := row.send_buffer.storage.slice.len) (y := 0#usize) (by scalar_tac))
    exact ⟨rm, hRm⟩
  obtain ⟨rm, hRm⟩ := hRoomOk
  obtain ⟨stTcp, hTcpSt, hReady0, hQueued0⟩ : ∃ stTcp,
      stream.Tcp.status vecTcpMemory ts.host { row := 0#usize, generation := row.generation } = ok (some stTcp) ∧
      stTcp.ready = 0#usize ∧ stTcp.queued = 0#usize := by
    unfold stream.Tcp.status
    rw [hRow0, Std.bind_ok]
    unfold conn.Conn.matches_name
    simp [hNotOrph]
    unfold tcp_status_of tcp_state_of
    simp only [hCw, Std.bind_ok, hRm]
    cases hNet : row.incarnation.ends.network with
    | V4 la ra =>
      obtain ⟨la', hLa⟩ : ∃ x, addresses.Address.v4 la = ok x := by
        unfold addresses.Address.v4; simp only [lift, Std.bind_ok]; exact ⟨_, rfl⟩
      obtain ⟨ra', hRa⟩ : ∃ x, addresses.Address.v4 ra = ok x := by
        unfold addresses.Address.v4; simp only [lift, Std.bind_ok]; exact ⟨_, rfl⟩
      cases hFin : row.incarnation.send.fin with
      | None =>
        refine ⟨
          { state := .CloseWait, ready := 0#usize, queued := 0#usize, room := rm,
            closed_here := false, closed_there := row.incarnation.recv.fin,
            local_address := la', local_port := row.incarnation.ends.local_port,
            remote_address := ra', remote_port := row.incarnation.ends.remote_port },
          ?_, rfl, rfl⟩
        simp [addresses_of, hLa, hRa, hRecvEmpty, hSendEmpty]
      | Queued | Sent _ =>
        refine ⟨
          { state := .CloseWait, ready := 0#usize, queued := 0#usize, room := rm,
            closed_here := true, closed_there := row.incarnation.recv.fin,
            local_address := la', local_port := row.incarnation.ends.local_port,
            remote_address := ra', remote_port := row.incarnation.ends.remote_port },
          ?_, rfl, rfl⟩
        simp [addresses_of, hLa, hRa, hRecvEmpty, hSendEmpty]
    | V6 la ra =>
      obtain ⟨la', hLa⟩ : ∃ x, addresses.Address.v6 la = ok x := by
        unfold addresses.Address.v6; simp only [lift, Std.bind_ok]; exact ⟨_, rfl⟩
      obtain ⟨ra', hRa⟩ : ∃ x, addresses.Address.v6 ra = ok x := by
        unfold addresses.Address.v6; simp only [lift, Std.bind_ok]; exact ⟨_, rfl⟩
      cases hFin : row.incarnation.send.fin with
      | None =>
        refine ⟨
          { state := .CloseWait, ready := 0#usize, queued := 0#usize, room := rm,
            closed_here := false, closed_there := row.incarnation.recv.fin,
            local_address := la', local_port := row.incarnation.ends.local_port,
            remote_address := ra', remote_port := row.incarnation.ends.remote_port },
          ?_, rfl, rfl⟩
        simp [addresses_of, hLa, hRa, hRecvEmpty, hSendEmpty]
      | Queued | Sent _ =>
        refine ⟨
          { state := .CloseWait, ready := 0#usize, queued := 0#usize, room := rm,
            closed_here := true, closed_there := row.incarnation.recv.fin,
            local_address := la', local_port := row.incarnation.ends.local_port,
            remote_address := ra', remote_port := row.incarnation.ends.remote_port },
          ?_, rfl, rfl⟩
        simp [addresses_of, hLa, hRa, hRecvEmpty, hSendEmpty]
  have hMaySend : ∃ b3, stream.Tcp.row_may_send vecTcpMemory ts.host 0#usize = ok b3 := by
    unfold stream.Tcp.row_may_send; rw [hRow0, Std.bind_ok]
    refine ⟨(match row.incarnation.send.fin with | .None => true | _ => false), ?_⟩
    cases hFin : row.incarnation.send.fin <;> simp [hCw, hFin]
  have hMayRecv : stream.Tcp.row_may_recv vecTcpMemory ts.host 0#usize = ok false := by
    unfold stream.Tcp.row_may_recv; rw [hRow0, Std.bind_ok]; simp [hCw, hRecvEmpty]
  have hCanSend : ∃ b5, stream.Tcp.row_can_send vecTcpMemory ts.host 0#usize = ok b5 := by
    unfold stream.Tcp.row_can_send; rw [hRow0, Std.bind_ok]
    refine ⟨(match row.incarnation.send.fin with | .None => decide (rm > 0#usize) | _ => false), ?_⟩
    cases hFin : row.incarnation.send.fin <;> simp [hCw, hFin, hRm]
  have hRowReady : stream.Tcp.row_ready vecTcpMemory ts.host 0#usize = ok false := by
    rw [tcp_row_ready_eq hRow0]; simp [hRecvEmpty]
  have hListened : sockets.tcp.TcpSockets.listened_at vecTcpSocketsMemory ts 0#usize .CloseWait = ok e.listen := by
    unfold sockets.tcp.TcpSockets.listened_at
    simp only [Bool.false_eq_true, ↓reduceIte,
      show vecTcpSocketsMemory.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries =
        ok ts.entries.slice from rfl, Std.bind_ok, hGet0]
  obtain ⟨b3, hB3⟩ := hMaySend
  obtain ⟨b5, hB5⟩ := hCanSend
  have hTcpSt' : stream.Tcp.status vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst ts.host
      { row := 0#usize, generation := row.generation } = ok (some stTcp) := hTcpSt
  have hB3' : stream.Tcp.row_may_send vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst ts.host 0#usize = ok b3 := hB3
  have hMayRecv' : stream.Tcp.row_may_recv vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst ts.host 0#usize = ok false := hMayRecv
  have hB5' : stream.Tcp.row_can_send vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst ts.host 0#usize = ok b5 := hB5
  have hRowReady' : stream.Tcp.row_ready vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst ts.host 0#usize = ok false := hRowReady
  refine ⟨{
    state := .CloseWait, is_open := true, is_listening := false, is_active := true,
    may_send := b3, may_recv := false, can_send := b5, can_recv := false,
    recv_capacity := ts.receive_bytes, send_capacity := ts.send_bytes,
    recv_queue := stTcp.ready, send_queue := stTcp.queued,
    «local» := some { address := stTcp.local_address, port := stTcp.local_port },
    remote := some { address := stTcp.remote_address, port := stTcp.remote_port },
    listen := e.listen }, ?_, rfl, rfl, hQueued0, hReady0⟩
  unfold sockets.tcp.TcpSockets.status
  rw [hLook, Std.bind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
  unfold sockets.tcp.TcpSockets.status_at
  rw [hStateAt, Std.bind_ok, hNameAt, Std.bind_ok]
  dsimp only
  rw [hTcpSt', Std.bind_ok]
  simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, Std.uncurry_apply_pair,
    not_false_eq_true, decide_true, hB3', hMayRecv', hB5', hRowReady', hListened]

theorem add_tcp_full_two_row_leaving_named (ss : AppVecSockets) (e0 e1 : sockets.TcpEntry)
    (hRowCnt : tcpRows.count ss.tcp.host.rows = ok 2#usize)
    (hEntries : ss.tcp.entries.val = [e0, e1])
    (hE0 : e0.state = .Leaving) (hE1 : e1.state = .Named) :
    sockets.SocketSet.add_tcp vecTcpSocketsMemory udpSockMem ss = ok (.Err (), ss) := by
  have hRows : sockets.tcp.TcpSockets.rows vecTcpSocketsMemory ss.tcp = ok 2#usize := by
    unfold sockets.tcp.TcpSockets.rows Tcp.memory; rw [Std.bind_ok]; exact hRowCnt
  have hAsMut : vecTcpSocketsMemory.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut ss.tcp.entries =
      ok (ss.tcp.entries.slice, fun s => alloc.vec.Vec.mk s) := rfl
  have hMut0 : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry)
      ss.tcp.entries.slice 0#usize = ok (some e0, fun y => ss.tcp.entries.slice.set_opt 0#usize y) := by
    unfold core.slice.Slice.get_mut core.slice.index.SliceIndexUsizeSlice
    change ok (ss.tcp.entries.val[0]?, _) = _; rw [hEntries]; rfl
  have hMut1 : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry)
      ss.tcp.entries.slice 1#usize = ok (some e1, fun y => ss.tcp.entries.slice.set_opt 1#usize y) := by
    unfold core.slice.Slice.get_mut core.slice.index.SliceIndexUsizeSlice
    change ok (ss.tcp.entries.val[1]?, _) = _; rw [hEntries]; rfl
  have hKeep0 : alloc.vec.Vec.mk (ss.tcp.entries.slice.set_opt 0#usize (some e0)) = ss.tcp.entries := by
    cases hE : ss.tcp.entries with | mk s =>
      congr 1; apply Slice.ext
      rw [Slice.set_opt_val_eq, list_set_opt_some]
      change s.val.set 0 e0 = s.val
      have hs : s.val = [e0, e1] := by rw [← hEntries, hE]; rfl
      rw [hs]; rfl
  have hKeep1 : alloc.vec.Vec.mk (ss.tcp.entries.slice.set_opt 1#usize (some e1)) = ss.tcp.entries := by
    cases hE : ss.tcp.entries with | mk s =>
      congr 1; apply Slice.ext
      rw [Slice.set_opt_val_eq, list_set_opt_some]
      change s.val.set 1 e1 = s.val
      have hs : s.val = [e0, e1] := by rw [← hEntries, hE]; rfl
      rw [hs]; rfl
  unfold sockets.SocketSet.add_tcp sockets.tcp.TcpSockets.add
  rw [hRows, Std.bind_ok]
  rw [sockets.tcp.TcpSockets.add_loop, ite_eq_left (by decide : (0#usize : Usize) < 2#usize),
    hAsMut, Std.bind_ok, Std.uncurry_apply_pair, hMut0, Std.bind_ok, Std.uncurry_apply_pair]
  dsimp only; rw [hE0]
  simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
  rw [StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl, Std.bind_ok, hKeep0,
    sockets.tcp.TcpSockets.add_loop, ite_eq_left (by decide : (1#usize : Usize) < 2#usize),
    hAsMut, Std.bind_ok, Std.uncurry_apply_pair, hMut1, Std.bind_ok, Std.uncurry_apply_pair]
  dsimp only; rw [hE1]
  simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
  rw [StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl, Std.bind_ok, hKeep1,
    sockets.tcp.TcpSockets.add_loop, ite_eq_right (by decide : ¬ (2#usize : Usize) < 2#usize),
    Std.bind_ok, Std.uncurry_apply_pair, Std.uncurry_apply_pair, Std.bind_ok, Std.uncurry_apply_pair]

theorem add_tcp_reuses_free_slot0 (ss : AppVecSockets)
    (e0 e1 : sockets.TcpEntry) (e2Opt : Option sockets.TcpEntry)
    (hRowCnt : tcpRows.count ss.tcp.host.rows = ok (loopbackEntriesCount e2Opt))
    (hEntries : ss.tcp.entries.val = loopbackEntriesList e0 e1 e2Opt)
    (hE0Free : e0.state = .Free)
    (hGenLt : e0.generation < core.num.U32.MAX)
    (hCntLt : ss.tcp.count.val < Usize.max) :
    ∃ hNew ss',
      sockets.SocketSet.add_tcp vecTcpSocketsMemory udpSockMem ss = ok (.Ok hNew, ss') ∧
      hNew.row = 0#u32 ∧
      ss'.tcp.set = ss.tcp.set ∧
      ss'.tcp.entries.val[1]? = some e1 ∧
      (∀ e2, e2Opt = some e2 → ss'.tcp.entries.val[2]? = some e2) := by
  have hRows : sockets.tcp.TcpSockets.rows vecTcpSocketsMemory ss.tcp = ok (loopbackEntriesCount e2Opt) := by
    unfold sockets.tcp.TcpSockets.rows Tcp.memory; rw [Std.bind_ok]; exact hRowCnt
  have hPosRows : (0#usize : Usize) < loopbackEntriesCount e2Opt := by
    cases e2Opt with
    | none => show (0#usize : Usize) < 2#usize; decide
    | some _ => show (0#usize : Usize) < 3#usize; decide
  have hAt0 : ss.tcp.entries.val[0]? = some e0 := by rw [hEntries]; cases e2Opt <;> rfl
  have hAsMut : vecTcpSocketsMemory.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut ss.tcp.entries =
      ok (ss.tcp.entries.slice, fun s => alloc.vec.Vec.mk s) := rfl
  have hMut0 : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry)
      ss.tcp.entries.slice 0#usize = ok (some e0, fun y => ss.tcp.entries.slice.set_opt 0#usize y) := by
    unfold core.slice.Slice.get_mut core.slice.index.SliceIndexUsizeSlice
    change ok (ss.tcp.entries.val[0]?, _) = _; rw [hAt0]
  obtain ⟨gen1, hGen1⟩ : ∃ g1 : U32, (e0.generation + 1#u32 : Result U32) = ok g1 := by
    have hLtMax : e0.generation.val + 1 ≤ U32.max := by
      have hL : e0.generation.val < 4294967295 := by
        simpa [core.num.U32.MAX, U32.rMax] using hGenLt
      have hM : U32.max = 4294967295 := U32.max_eq
      omega
    have ⟨g1, hg1, _⟩ := Library.ok_of_spec (U32.add_spec (x := e0.generation) (y := 1#u32) hLtMax)
    exact ⟨g1, hg1⟩
  obtain ⟨tag1, hTag1⟩ : ∃ t1 : U64, sockets.tag_of ss.tcp.set gen1 = ok t1 := by
    unfold sockets.tag_of; simp only [lift, Std.bind_ok]
    obtain ⟨sh, hSh, _, _⟩ := Library.ok_of_spec
      (U64.ShiftLeft_IScalar_spec (x := UScalar.cast .U64 ss.tcp.set) (y := 32#i32) (by decide) (by decide))
    exact ⟨_, by rw [hSh, Std.bind_ok]⟩
  obtain ⟨cnt1, hCnt1⟩ : ∃ c1 : Usize, (ss.tcp.count + 1#usize : Result Usize) = ok c1 := by
    have ⟨c1, hc1, _⟩ := Library.ok_of_spec (Usize.add_spec (x := ss.tcp.count) (y := 1#usize) (by scalar_tac))
    exact ⟨c1, hc1⟩
  have hRowU32 : sockets.row_u32 0#usize = ok (some 0#u32) := by
    unfold sockets.row_u32; simp only [lift, Std.bind_ok]
    have fits : ¬ ((0#usize : Usize) > UScalar.cast .Usize core.num.U32.MAX) := by
      intro above
      change (UScalar.cast .Usize core.num.U32.MAX).val < (0#usize).val at above
      have zero : (0#usize).val = 0 := rfl
      omega
    rw [ite_eq_right fits]
    congr 2
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq]
    rfl
  let e0New : sockets.TcpEntry :=
    { sockets.TcpEntry.EMPTY with tag := tag1, generation := gen1, state := .Named }
  let es' : alloc.vec.Vec sockets.TcpEntry := alloc.vec.Vec.mk (ss.tcp.entries.slice.set_opt 0#usize (some e0New))
  let hNew : sockets.TcpHandle := { row := 0#u32, tag := tag1 }
  let ss' : AppVecSockets := { ss with tcp := { ss.tcp with entries := es', count := cnt1 } }
  have hEs'Val : es'.val = loopbackEntriesList e0New e1 e2Opt := by
    show (ss.tcp.entries.slice.set_opt 0#usize (some e0New)).val = _
    rw [Slice.set_opt_val_eq, list_set_opt_some]
    change ss.tcp.entries.val.set 0 e0New = _
    rw [hEntries]; cases e2Opt <;> rfl
  refine ⟨hNew, ss', ?_, rfl, rfl,
    by rw [show ss'.tcp.entries.val = es'.val from rfl, hEs'Val]; cases e2Opt <;> rfl,
    fun e2 hOpt => by rw [show ss'.tcp.entries.val = es'.val from rfl, hEs'Val, hOpt]; rfl⟩
  unfold sockets.SocketSet.add_tcp sockets.tcp.TcpSockets.add
  rw [hRows, Std.bind_ok, sockets.tcp.TcpSockets.add_loop, ite_eq_left hPosRows,
    hAsMut, Std.bind_ok, Std.uncurry_apply_pair, hMut0, Std.bind_ok, Std.uncurry_apply_pair]
  dsimp only; rw [hE0Free]
  simp only [Std.bind_ok, ↓reduceIte]
  rw [ite_eq_left hGenLt, hGen1, Std.bind_ok, hTag1, Std.bind_ok, hCnt1, Std.bind_ok,
    hRowU32, Std.bind_ok]
  dsimp only
  rw [Std.bind_ok, Std.uncurry_apply_pair, Std.uncurry_apply_pair, Std.bind_ok, Std.uncurry_apply_pair]

theorem row_of_at_entry {ts : sockets.tcp.TcpSockets Unit (alloc.vec.Vec sockets.TcpEntry)
    (alloc.vec.Vec U8) (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)
    (alloc.vec.Vec LoopbackTcpRow) (alloc.vec.Vec fictionet_layer_tcp.Owed)}
    {h : sockets.TcpHandle} {at_ : Usize} {e : sockets.TcpEntry}
    (hRowCast : UScalar.cast .Usize h.row = at_)
    (hAt : ts.entries.val[at_.val]? = some e)
    (hTag : h.tag = e.tag) :
    sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ts h = ok (.Ok at_) := by
  unfold sockets.tcp.TcpSockets.row_of
  rw [show lift (UScalar.cast .Usize h.row) = ok at_ by simp [lift, hRowCast], Std.bind_ok,
    show vecTcpSocketsMemory.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries =
      ok ts.entries.slice from rfl, Std.bind_ok]
  have hGet : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry)
      ts.entries.slice at_ = ok (some e) := by
    unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice
    change ok ts.entries.val[at_.val]? = _; rw [hAt]
  rw [hGet, Std.bind_ok]; dsimp only
  rw [hTag]; simp

#print axioms tcp_settle_not_closed
#print axioms tcpSockets_status_closeWait_empty
#print axioms add_tcp_full_two_row_leaving_named
#print axioms add_tcp_reuses_free_slot0
#print axioms row_of_at_entry

end StackGlue.Poll
