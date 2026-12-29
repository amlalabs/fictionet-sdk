import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollPublicTcpLoopbackShown
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoConsume
import StackProofs.Lemmas.StandardMessages

/-! # The native server peeks, echoes and consumes one exact contiguous run -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv TcpLayerTopDataRing TcpEffect

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst
private abbrev tcpRows := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- The same accepted native socket peeks and sends the exact bytes it then consumes. -/
structure LoopbackTcpEchoServerApplication
    (ss : AppVecSockets) (hAccepted : sockets.TcpHandle) (server client : LoopbackTcpRow)
    (extra : Option LoopbackTcpRow) (scratch : Slice U8) where
  peeked : Slice U8
  shown : AppVecSockets
  tx : ring.Ring (alloc.vec.Vec U8)
  sent : AppVecSockets
  consumed : AppVecSockets
  peek : sockets.tcp_data.TcpSockets.peek_slice vecTcpSocketsMemory ss.tcp hAccepted scratch =
    ok (.Ok 6#usize, shown.tcp, peeked)
  peekBytes : peeked.val = loopbackEchoPayload.val ++ scratch.val.drop 6
  peekLength : peeked.length = scratch.length
  peekPrefix : core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := 6#usize } peeked = ok loopbackEchoPayload
  refused : sockets.tcp_data.TcpSockets.consume vecTcpSocketsMemory shown.tcp hAccepted 7#usize =
    ok (.Err .InvalidCount, shown.tcp)
  send : sockets.tcp_data.TcpSockets.send_slice vecTcpSocketsMemory shown.tcp hAccepted loopbackEchoPayload =
    ok (.Ok 6#usize, sent.tcp)
  consume : sockets.tcp_data.TcpSockets.consume vecTcpSocketsMemory sent.tcp hAccepted 6#usize =
    ok (.Ok (), consumed.tcp)
  shownState : shown = { ss with tcp := loopbackShown ss.tcp 6#usize }
  sentState : sent = { shown with tcp := { shown.tcp with
    host := { ss.tcp.host with
      text_untimed := ss.tcp.host.text_untimed || TcpEffect.textUntimed { server with owes := true, send_buffer := tx }
      rows := loopbackTcpRowsOf { server with owes := true, send_buffer := tx } client extra }
    due_at := 0#u64
    input := true
    touched := true
    room_given := false } }
  consumedState : consumed = { ss with tcp := { ss.tcp with
    host := { ss.tcp.host with
      text_untimed := ss.tcp.host.text_untimed || TcpEffect.textUntimed { server with owes := true, send_buffer := tx }
      rows := loopbackTcpRowsOf { loopbackEchoClearedReceive server with owes := true, send_buffer := tx } client extra }
    due_at := 0#u64
    input := true
    touched := true
    room_given := false } }
  txOrigin : tx.start = 0#usize
  txLen : tx.len = 6#usize
  txCapacity : ((bufLaw vecTcpStorageLaws).view tx.storage).length = 8192
  txWf : RingWf (bufLaw vecTcpStorageLaws) tx
  txPayload : ringBytes (bufLaw vecTcpStorageLaws) tx = loopbackEchoPayload.val

/-- Actual application operations on the reached accepted server, including
exact refusal of a consume beyond what the peek showed and exact following writeback. -/
theorem bare_ip_loopback_tcp_echo_server_application
    (ss : AppVecSockets) (hAccepted : sockets.TcpHandle) (server client : LoopbackTcpRow)
    (extra : Option LoopbackTcpRow) (scratch : Slice U8) (scratchFits : 6 ≤ scratch.length)
    (rows : ss.tcp.host.rows = loopbackTcpRowsOf server client extra)
    (lookup : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ss.tcp hAccepted = ok (.Ok 0#usize))
    (named : sockets.tcp_data.TcpSockets.recv_name vecTcpSocketsMemory ss.tcp 0#usize =
      ok (.Ok { row := 0#usize, generation := server.generation }))
    (fresh : LoopbackNoneShown ss.tcp)
    (room : ss.tcp.room_given = false) (clock : ss.tcp.host.clock = 0#u64) (now : ss.tcp.now = 0#u64)
    (rowNow : server.now = 0#u64) (owned : server.orphaned = false)
    (state : server.incarnation.state = .Established) (fin : server.incarnation.send.fin = .None)
    (txOrigin : server.send_buffer.start = 0#usize) (txEmpty : server.send_buffer.len = 0#usize)
    (txCap : server.send_buffer.storage.val.length = 8192)
    (sendBound : server.incarnation.send.una.val + 8192 + 4 + seq.CYCLE.val < seq.LIMIT.val)
    (opened : server.incarnation.send.window ≠ 0#u64)
    (rxOrigin : server.recv_buffer.start = 0#usize) (rxLen : server.recv_buffer.len = 6#usize)
    (rxCap : ((bufLaw vecTcpStorageLaws).view server.recv_buffer.storage).length = 8192)
    (rxWf : RingWf (bufLaw vecTcpStorageLaws) server.recv_buffer)
    (rxBytes : ringBytes (bufLaw vecTcpStorageLaws) server.recv_buffer = loopbackEchoPayload.val)
    (early : server.early.len = 0#usize) (cold : server.incarnation.cold_mask &&& conn.COLD_RX = 0#u8)
    (edge : server.incarnation.recv.edge.val = server.incarnation.recv.next.val + 8186) :
    Nonempty (LoopbackTcpEchoServerApplication ss hAccepted server client extra scratch) := by
  let slotName : fictionet_interface_streams.tcp.TcpName := { row := 0#usize, generation := server.generation }
  have owner : ownsName server slotName.generation := ⟨rfl, owned⟩
  have read : tcpRows.row ss.tcp.host.rows 0#usize = ok (some server) := by
    rw [rows]
    exact loopbackTcpRowsOf_row0 server client extra
  obtain ⟨empty, emptyLen, ready⟩ := loopback_echo_ready_of server rxOrigin rxLen rxCap rxWf rxBytes
  have readable := loopback_echo_readable_at ss.tcp.host server slotName loopbackEchoPayload empty read owner ready
  let shown : AppVecSockets := { ss with tcp := loopbackShown ss.tcp 6#usize }
  have small : loopbackEchoPayload.length + empty.length ≤ Usize.max := by
    rw [loopbackEchoPayload_len, emptyLen]; scalar_tac
  have lookupShown : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory shown.tcp hAccepted = ok (.Ok 0#usize) :=
    (loopbackShown_row_of named 6#usize hAccepted).trans lookup
  have namedShown := loopbackShown_recv_name named 6#usize
  have showed := loopbackShown_shown_at named 6#usize
  obtain ⟨peeked, peekRun, peekBytes, peekLen⟩ := tcpSockets_peek_slice_single_run (after := shown.tcp)
    (tcp := vecTcpSocketsMemory) (scratch := scratch) lookup named readable
    (by rw [loopbackEchoPayload_len]; decide) emptyLen (by rw [loopbackEchoPayload_len]; exact scratchFits)
    (fresh.shown_at _) (by rw [loopbackEchoPayload_len_usize]; decide)
    (by rw [loopbackEchoPayload_len_usize]; exact loopbackShown_written ss.tcp 6#usize)
  rw [loopbackEchoPayload_len_usize] at peekRun
  rw [loopbackEchoPayload_len] at peekBytes
  have peekPrefix : core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := 6#usize } peeked = ok loopbackEchoPayload := by
    obtain ⟨part, run, value, _⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := 6#usize } peeked
        (by rw [peekLen]; exact scratchFits))
    have same : part = loopbackEchoPayload := by
      apply Slice.ext
      rw [value, peekBytes]
      change (loopbackEchoPayload.val ++ scratch.val.drop 6).take 6 = loopbackEchoPayload.val
      rw [List.take_left' loopbackEchoPayload_len]
    rwa [same] at run
  have refused : sockets.tcp_data.TcpSockets.consume vecTcpSocketsMemory shown.tcp hAccepted 7#usize =
      ok (.Err .InvalidCount, shown.tcp) :=
    StackEffect.tcpSockets_consume_effect.mpr (.tooMany lookupShown namedShown readable small showed (by
      rw [StackEffect.TcpGiven, loopbackEchoPayload_len, emptyLen]
      decide))
  obtain ⟨tx, sentNative, sentRow, txStart, txLength, txCapacity, txWf, txPayload⟩ :=
    bare_ip_loopback_tcp_echo_queue_of_row shown hAccepted true client server extra rows lookupShown room state fin
      owned txOrigin txEmpty txCap sendBound opened
  have idle : ss.tcp.now ≤ ss.tcp.host.clock := by rw [now, clock]
  rw [tcpCallClock, effNow_idle (show shown.tcp.now ≤ shown.tcp.host.clock from idle)] at sentNative
  let queued := { server with owes := true, send_buffer := tx }
  let sqHost : AppVecTcpHost := { ss.tcp.host with
    text_untimed := ss.tcp.host.text_untimed || TcpEffect.textUntimed queued
    rows := loopbackTcpRowsOf queued client extra }
  let sent : AppVecSockets := { shown with tcp := { shown.tcp with
    host := sqHost
    due_at := 0#u64
    input := true
    touched := true
    room_given := false } }
  let cleared := loopbackEchoClearedReceive queued
  let clearedHost : AppVecTcpHost := { sqHost with rows := loopbackTcpRowsOf cleared client extra }
  let consumed : AppVecSockets := { sent with tcp := { sent.tcp with
    host := clearedHost
    entries := ss.tcp.entries
    due_at := 0#u64
    input := true
    touched := true } }
  have readyAgain : stream.ready_of bRef bMut eRef eMut queued = ok (loopbackEchoPayload, empty) := ready
  have ownerAgain : ownsName queued slotName.generation := owner
  have readAgain : tcpRows.row sqHost.rows slotName.row = ok (some queued) := sentRow
  have readableAgain := loopback_echo_readable_at sqHost queued slotName loopbackEchoPayload empty
    readAgain ownerAgain readyAgain
  have cap : server.recv_buffer.storage.val.length = 8192 := by
    have native := (bufLaw vecTcpStorageLaws).as_ref server.recv_buffer.storage
    change ok server.recv_buffer.storage.slice = ok ((bufLaw vecTcpStorageLaws).view server.recv_buffer.storage) at native
    rw [← Library.ok_inj native] at rxCap
    exact rxCap
  have consumeRow := loopback_echo_consume_six_row queued state rxLen early cold edge cap
  have readRow : sqHost.rows.slice.val[slotName.row.val]? = some queued := by cases extra <;> rfl
  have writeback : alloc.vec.Vec.mk (sqHost.rows.slice.set_opt slotName.row (some cleared)) = clearedHost.rows := by
    cases extra <;> apply alloc.vec.Vec.ext <;> rfl
  have hostCall : Tcp.host_call vecTcpMemory sent.tcp.host sent.tcp.now (.ReceiveRead slotName 6#usize) =
      ok (.Received 6#usize, clearedHost) := by
    have run := loopback_echo_host_consume_six sqHost queued slotName clock rowNow readRow ownerAgain rxLen consumeRow
    dsimp only at run
    rw [writeback] at run
    change Tcp.host_call vecTcpMemory sqHost ss.tcp.now (.ReceiveRead slotName 6#usize) = _
    rw [now]
    exact run
  have consumeNative : sockets.tcp_data.TcpSockets.consume vecTcpSocketsMemory sent.tcp hAccepted 6#usize =
      ok (.Ok (), consumed.tcp) :=
    StackEffect.tcpSockets_consume_effect.mpr (.taken (mid := { sent.tcp with entries := ss.tcp.entries })
      (row_of_of_same_entries rfl lookupShown) (recv_name_of_same_entries rfl namedShown) (by decide) readableAgain
      small ((StackEffect.tcpSockets_shown_at_entries (one := shown.tcp) (two := sent.tcp) rfl).trans showed)
      (.inl (by rw [loopbackEchoPayload_len]; decide)) (loopbackShown_taken named 6#usize fresh rfl) hostCall)
  exact ⟨{
    peeked := peeked
    shown := shown
    tx := tx
    sent := sent
    consumed := consumed
    peek := peekRun
    peekBytes := peekBytes
    peekLength := peekLen
    peekPrefix := peekPrefix
    refused := refused
    send := sentNative
    consume := consumeNative
    shownState := rfl
    sentState := rfl
    consumedState := rfl
    txOrigin := txStart
    txLen := txLength
    txCapacity := txCapacity
    txWf := txWf
    txPayload := txPayload }⟩

/-- The server's exact receive, ACK and consume leave the native reply planner
with the same initial-window state and the retained 8186-byte right edge. -/
theorem loopback_echo_server_reply_fields
    {server : LoopbackTcpRow} {serverPort clientPort : U16} {serverSeq clientSeq : U64}
    (fields : LoopbackTcpEchoInitialFields server serverPort clientPort serverSeq clientSeq)
    (rx : ring.Ring (alloc.vec.Vec U8)) (next : U64) (line : U64 × U64)
    (rxCap : ((bufLaw vecTcpStorageLaws).view rx.storage).length = 8192)
    (advance : next.val = clientSeq.val + 6) :
    LoopbackTcpEchoInitialFields
      (loopbackEchoClearedReceive (loopbackPureAckSentRow (loopbackEchoReceivedRow server rx next line)))
      serverPort clientPort serverSeq next 8186#u16 := by
  have edge : server.incarnation.recv.edge.val = next.val + 8186 := by
    have prior : server.incarnation.recv.edge.val = clientSeq.val + 8192 := fields.sent.recvEdge
    omega
  have cap : rx.storage.val.length = 8192 := by
    have native := (bufLaw vecTcpStorageLaws).as_ref rx.storage
    change ok rx.storage.slice = ok ((bufLaw vecTcpStorageLaws).view rx.storage) at native
    rw [← Library.ok_inj native] at rxCap
    exact rxCap
  exact ⟨⟨⟨fields.sent.seqBound, fields.sent.sendNext, fields.sent.sendMax, fields.sent.sendUna,
      rfl, edge, fields.sent.receiveShift, fields.sent.resend, fields.sent.idle, fields.sent.persistFar,
      fields.sent.retransFar, fields.sent.state, fields.sent.keepAliveOwed, fields.sent.reset, fields.sent.sendFin,
      fields.sent.noPathRetry, fields.sent.pastIss, fields.sent.sendEmpty, fields.sent.flight⟩,
    fields.now, fields.wake, fields.ends, fields.txBaseSum, fields.txMaxLen, cap, rfl, fields.stampsOff, fields.txWarm,
    fields.sendMss, fields.windowRoom, fields.cwndRoom⟩,
    ⟨fields.sendWindow.1, loopback_received_row_open_first (rx := rx) (next := next) fields.sendWindow.2⟩, fields.cwnd, fields.issBound, fields.nextNeIss,
    fields.initial, fields.countZero, fields.sackedEmpty⟩

/-- Start the actual server application sequence on the exact reached public ACK
result. The socket lookup and owned name are carried across the same entry table. -/
theorem bare_ip_loopback_tcp_echo_server_application_after_ack
    {ifc : ifaceOn! lm (7172#usize) standardMessages} {ss : AppVecSockets} {pkt : Slice U8}
    {server client : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    {serverPort clientPort : U16} {serverSeq clientSeq : U64}
    (rx : ring.Ring (alloc.vec.Vec U8)) (next : U64) (line : U64 × U64)
    (prev : LoopbackTcpEchoAckPoll ifc ss pkt false (loopbackEchoReceivedRow server rx next line) client extra)
    (hAccepted : sockets.TcpHandle) (scratch : Slice U8) (scratchFits : 6 ≤ scratch.length)
    (fields : LoopbackTcpEchoInitialFields server serverPort clientPort serverSeq clientSeq)
    (lookup : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ss.tcp hAccepted = ok (.Ok 0#usize))
    (named : sockets.tcp_data.TcpSockets.recv_name vecTcpSocketsMemory ss.tcp 0#usize =
      ok (.Ok { row := 0#usize, generation := server.generation }))
    (fresh : LoopbackNoneShown ss.tcp)
    (owned : server.orphaned = false)
    (txOrigin : server.send_buffer.start = 0#usize) (txEmpty : server.send_buffer.len = 0#usize)
    (txCap : server.send_buffer.storage.val.length = 8192)
    (rxOrigin : rx.start = 0#usize) (rxLen : rx.len = 6#usize)
    (rxCap : ((bufLaw vecTcpStorageLaws).view rx.storage).length = 8192)
    (rxWf : RingWf (bufLaw vecTcpStorageLaws) rx)
    (rxBytes : ringBytes (bufLaw vecTcpStorageLaws) rx = loopbackEchoPayload.val)
    (early : server.early.len = 0#usize) (cold : server.incarnation.cold_mask &&& conn.COLD_RX = 0#u8)
    (advance : next.val = clientSeq.val + 6) :
    Nonempty (LoopbackTcpEchoServerApplication prev.socketsAfter hAccepted
      (loopbackPureAckSentRow (loopbackEchoReceivedRow server rx next line)) client extra scratch) := by
  have edge : server.incarnation.recv.edge.val = next.val + 8186 := by
    have prior : server.incarnation.recv.edge.val = clientSeq.val + 8192 := fields.sent.recvEdge
    omega
  have bound : server.incarnation.send.una.val + 8192 + 4 + seq.CYCLE.val < seq.LIMIT.val := by
    rw [fields.sent.sendUna]
    exact fields.sent.seqBound
  exact bare_ip_loopback_tcp_echo_server_application prev.socketsAfter hAccepted
    (loopbackPureAckSentRow (loopbackEchoReceivedRow server rx next line)) client extra scratch scratchFits prev.rows
    (row_of_of_same_entries prev.readback.tcpEntries lookup) (recv_name_of_same_entries prev.readback.tcpEntries named)
    (fresh.of_same prev.readback.tcpEntries)
    prev.readback.room prev.clock prev.readback.tcpNow fields.now owned fields.sent.state fields.sent.sendFin
    txOrigin txEmpty txCap bound
    (fun closed => absurd fields.windowRoom (by rw [show server.incarnation.send.window = 0#u64 from closed]; decide))
    rxOrigin rxLen rxCap rxWf rxBytes early cold edge

#print axioms loopback_echo_server_reply_fields
#print axioms bare_ip_loopback_tcp_echo_server_application_after_ack
#print axioms bare_ip_loopback_tcp_echo_server_application

end StackGlue.Poll
