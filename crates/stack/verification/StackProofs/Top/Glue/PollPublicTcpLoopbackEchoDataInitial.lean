import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoDataHost
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoDataColdPlan
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoDataWrite
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoDataSent
import StackProofs.Top.Glue.PollPublicTcpLoopbackSendOpen

/-! # Native outbound initial-window TCP data on either established loopback row -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv TcpLayerTopDataRing TcpEffect

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

/-- The fields a six-byte data send reads on a live row with nothing queued. -/
structure LoopbackTcpEchoSendFields (row : LoopbackTcpRow)
    (localPort remotePort : U16) (sendSeq recvNext : U64) (window : U16 := 8192#u16) : Prop where
  sent : LoopbackTcpEchoSentFields row sendSeq recvNext window
  now : row.now = 0#u64
  wake : row.incarnation.timers.wake = seq.FAR
  ends : row.incarnation.ends =
    { network := .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address,
      local_port := localPort, remote_port := remotePort }
  txBaseSum : ∃ pc, fictionet_proto_tcp.segment.pseudo_const row.incarnation.ends.network = ok pc ∧
    row.incarnation.tx_base_sum.val = pc.val + localPort.val + remotePort.val
  txMaxLen : fictionet_proto_tcp.segment.max_segment_len row.incarnation.ends.network =
    ok row.incarnation.tx_max_len
  recvCap : row.recv_buffer.storage.val.length = 8192
  recvLen : row.recv_buffer.len = 0#usize
  stampsOff : row.incarnation.agreed.stamps = .Off
  txWarm : row.incarnation.cold_mask &&& conn.COLD_TX = 0#u8
  sendMss : row.incarnation.agreed.send_mss = 1460#u64
  windowRoom : 6 ≤ row.incarnation.send.window.val
  cwndRoom : 6 ≤ row.incarnation.congestion.cwnd.val

/-- Additional fields consumed by the first six-byte data send on a live row. -/
structure LoopbackTcpEchoInitialFields (row : LoopbackTcpRow)
    (localPort remotePort : U16) (sendSeq recvNext : U64) (window : U16 := 8192#u16) : Prop
    extends LoopbackTcpEchoSendFields row localPort remotePort sendSeq recvNext window where
  sendWindow : row.incarnation.send.window = 8192#u64 ∧ LoopbackSendOpen row.incarnation.send
  cwnd : 1460 ≤ row.incarnation.congestion.cwnd.val
  issBound : row.incarnation.send.iss.val < U64.max
  nextNeIss : row.incarnation.send.next ≠ row.incarnation.send.iss
  initial : row.incarnation.cold_mask &&& conn.COLD_IW ≠ 0#u8
  countZero : row.incarnation.send_cold.iw_sent = 0#u64

theorem loopback_restore_tcp_row (rows : alloc.vec.Vec LoopbackTcpRow) (slot : Usize)
    (row : LoopbackTcpRow) (lookup : rows.slice.val[slot.val]? = some row) :
    alloc.vec.Vec.mk (rows.slice.set_opt slot (some row)) = rows := by
  apply alloc.vec.Vec.ext
  change (rows.slice.set_opt slot (some row)).val = rows.slice.val
  rw [Slice.set_opt_val_eq, list_set_opt_some]
  obtain ⟨inside, found⟩ := List.getElem?_eq_some_iff.mp lookup
  subst row
  exact List.set_getElem_self inside

/-- The planner's answer for six octets queued on a row in its initial window. -/
theorem LoopbackTcpEchoInitialFields.planned {row : LoopbackTcpRow} {localPort remotePort : U16} {sendSeq recvNext : U64}
    {window : U16} (fields : LoopbackTcpEchoInitialFields row localPort remotePort sendSeq recvNext window)
    (tx : ring.Ring (alloc.vec.Vec U8)) (len : tx.len = 6#usize) :
    output.Conn.plan bRef bMut eRef eMut { row with owes := true, send_buffer := tx } =
      ok (.Segment { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }) :=
  loopback_echo_six_bytes_plan_initial { row with owes := true, send_buffer := tx } sendSeq len fields.sent.state
    fields.sent.sendNext fields.sent.sendUna fields.sent.sendMax fields.sendWindow.1 fields.sent.sendFin
    fields.sendMss fields.cwnd fields.issBound fields.nextNeIss fields.sent.noPathRetry fields.sent.resend
    fields.txWarm fields.initial fields.countZero

/-- The selected row's exact native plan and emission describe the same prepared host and send
buffer, for any row whose planner gives the six queued octets. The scheduler takes the actual
selected-row call as its input, so this also applies when another live row is examined first. -/
theorem loopback_echo_data_host_readback
    (host : AppVecTcpHost) (row : LoopbackTcpRow) (slot next : Usize)
    (localPort remotePort : U16) (sendSeq recvNext : U64)
    (window : U16) (fields : LoopbackTcpEchoSendFields row localPort remotePort sendSeq recvNext window)
    (tx : ring.Ring (alloc.vec.Vec U8)) (start : tx.start = 0#usize) (len : tx.len = 6#usize)
    (capacity : ((bufLaw vecTcpStorageLaws).view tx.storage).length = 8192)
    (wf : RingWf (bufLaw vecTcpStorageLaws) tx)
    (bytes : ringBytes (bufLaw vecTcpStorageLaws) tx = loopbackEchoPayload.val)
    (planned : output.Conn.plan bRef bMut eRef eMut { row with owes := true, send_buffer := tx } =
      ok (.Segment { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }))
    (fresh : (row.incarnation.cold_mask &&& TcpEffect.sentColdPayloadMask) ≠ 0#u8 →
      (row.incarnation.cold_mask &&& conn.COLD_IW) ≠ 0#u8 ∧
      (row.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8 ∧
      row.incarnation.congestion.cwnd ≥ 1460#u64 ∧
      row.incarnation.send.iss.val < U64.max)
    (build : let queued := { row with owes := true, send_buffer := tx }
      let plan : output.Plan := { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }
      output.Conn.build bRef bMut eRef eMut queued plan =
        ok (some { plan := plan, header := 20#usize, window := window }))
    (clock : host.clock = 0#u64) (increment : slot + 1#usize = ok next)
    (lookup : host.rows.slice.val[slot.val]? = some { row with owes := true, send_buffer := tx })
    (choose : let plan : output.Plan := { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }
      let chosen : AppVecTcpHost := { host with
        prepared := .Row slot
        built := { plan := plan, header := 20#usize, window := window } }
      Tcp.offer vecTcpMemory host slot 0#u64 = ok (some 26#usize, chosen) →
      Tcp.choose_len vecTcpMemory host 0#u64 = ok (some 26#usize, chosen)) :
    let plan : output.Plan := { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }
    let chosen : AppVecTcpHost := { host with
      prepared := .Row slot
      built := { plan := plan, header := 20#usize, window := window } }
    ∃ endSeq sent pos ack,
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare vecTcpMemory host 0#u64 =
        ok (some { len := 26#usize, requested := loopbackData26IpSend, least := 0#usize }, chosen) ∧
      seq.wire sendSeq = ok pos ∧ seq.wire recvNext = ok ack ∧
      endSeq.val = sendSeq.val + 6 ∧ sent.incarnation.send.next = endSeq ∧
      sent.incarnation.send.max = endSeq ∧ sent.incarnation.send.una = sendSeq ∧
      sent.incarnation.state = .Established ∧ sent.flight = row.flight ∧ sent.send_buffer = tx ∧
      sent.incarnation.ack_owed = false ∧ sent.incarnation.last_send = 0#u64 ∧
      sent.incarnation.timers.ack = seq.FAR ∧ sent.incarnation.timers.persist = seq.FAR ∧
      sent.incarnation.timers.retransmit = (if row.incarnation.ecn.timer_hold then seq.FAR else rtoMs row) ∧
      sent.owes = decide (endSeq = row.incarnation.send.iss) ∧
      (0#u64 < row.incarnation.timers.time_wait → 0#u64 < row.incarnation.timers.idle →
        0#u64 < row.incarnation.timers.wake → 0#u64 < rtoMs row → 0#u64 < sent.incarnation.timers.wake) ∧
      LoopbackTcpEchoSentPreserved row sent ∧
      ∀ (out : Slice U8), out.length = 26 → ∃ out' : Slice U8,
        let rows := alloc.vec.Vec.mk (host.rows.slice.set_opt slot (some sent))
        let turn := if next < rows.slice.len then next else 0#usize
        Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit vecTcpMemory chosen 0#u64 out =
          ok ({ chosen with rows := rows, turn := turn, prepared := .Nothing }, out') ∧
        out'.length = 26 ∧ TcpSegmentRfc.tb out'.val = TcpProtoSpec.WireRoundTrip.encode
          (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
          (TcpSegmentRfc.segOf (loopbackEchoDataOutgoingWindow localPort remotePort pos ack window) [] loopbackEchoPayload.val) := by
  let queued := { row with owes := true, send_buffer := tx }
  let plan : output.Plan := { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }
  let chosen : AppVecTcpHost := { host with
    prepared := .Row slot
    built := { plan := plan, header := 20#usize, window := window } }
  have selectedPlan := loopback_echo_six_bytes_plan_row_window window queued sendSeq host.key (micros := host.micros)
      host.built
    fields.sent.state fields.now fields.sent.sendMax
    (loopback_six_wait_kept (row := queued) len (fields.sent.sendNext.trans fields.sent.sendUna.symm)
      fields.windowRoom fields.cwndRoom fields.sendMss fields.txWarm) planned build
  let put := fun nextRow => alloc.vec.Vec.mk (host.rows.slice.set_opt slot nextRow)
  have mutableRow : vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut host.rows slot =
      ok (some queued, put) := (loopback_vec_row_mut host.rows slot).trans
        (congrArg (fun found => ok (found, put)) lookup)
  have selected := loopback_echo_six_bytes_prepare_row_window window host queued slot sendSeq put mutableRow
    (loopback_restore_tcp_row host.rows slot queued lookup) clock fields.sent.state fields.wake fields.sent.reset rfl selectedPlan
  have network : queued.incarnation.ends.network =
      .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address := congrArg (fun ends => ends.network) fields.ends
  have prepare := loopback_echo_six_bytes_host_prepare host chosen queued slot (choose selected) rfl lookup
    fields.txWarm network
  obtain ⟨endSeq, sent, record, endVal, sentNext, sentMax, sentUna, sentState,
    sentTable, sentRing, sentAckOwed, sentClock, sentAck, sentPersist, _, sentRetrans, sentOwes, sentWake, preserved⟩ :=
      loopback_echo_six_bytes_sent_window_readback window fields.sent
        fresh tx len
  obtain ⟨pos, posRun, _⟩ := wire_exists sendSeq
  obtain ⟨ack, ackRun, _⟩ := wire_exists recvNext
  refine ⟨endSeq, sent, pos, ack, prepare, posRun, ackRun, endVal, sentNext, sentMax, sentUna,
    sentState, sentTable, sentRing, sentAckOwed, sentClock, sentAck, sentPersist, sentRetrans, sentOwes, sentWake, preserved, ?_⟩
  intro out outLen
  obtain ⟨pos', ack', out', posRun', ackRun', write, emittedLen, encoded⟩ :=
    loopback_echo_six_bytes_write_window window fields.ends fields.txBaseSum fields.txMaxLen
      fields.sent.sendUna fields.sent.recvNextEq fields.stampsOff fields.txWarm tx start len capacity wf bytes out outLen
  rw [posRun, Result.ok.injEq] at posRun'
  rw [ackRun, Result.ok.injEq] at ackRun'
  subst pos'
  subst ack'
  exact ⟨out', loopback_echo_six_bytes_host_emit chosen queued sent slot next out out' clock rfl lookup
    fields.now write record increment, emittedLen, encoded⟩

/-- The selected row's exact native initial-window plan and emission describe the
same prepared host and send buffer. The scheduler takes the actual selected-row
call as its input, so this also applies when another live row is examined first. -/
theorem loopback_echo_initial_data_host_readback
    (host : AppVecTcpHost) (row : LoopbackTcpRow) (slot next : Usize)
    (localPort remotePort : U16) (sendSeq recvNext : U64)
    (window : U16) (fields : LoopbackTcpEchoInitialFields row localPort remotePort sendSeq recvNext window)
    (tx : ring.Ring (alloc.vec.Vec U8)) (start : tx.start = 0#usize) (len : tx.len = 6#usize)
    (capacity : ((bufLaw vecTcpStorageLaws).view tx.storage).length = 8192)
    (wf : RingWf (bufLaw vecTcpStorageLaws) tx)
    (bytes : ringBytes (bufLaw vecTcpStorageLaws) tx = loopbackEchoPayload.val)
    (build : let queued := { row with owes := true, send_buffer := tx }
      let plan : output.Plan := { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }
      output.Conn.build bRef bMut eRef eMut queued plan =
        ok (some { plan := plan, header := 20#usize, window := window }))
    (clock : host.clock = 0#u64) (increment : slot + 1#usize = ok next)
    (lookup : host.rows.slice.val[slot.val]? = some { row with owes := true, send_buffer := tx })
    (choose : let plan : output.Plan := { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }
      let chosen : AppVecTcpHost := { host with
        prepared := .Row slot
        built := { plan := plan, header := 20#usize, window := window } }
      Tcp.offer vecTcpMemory host slot 0#u64 = ok (some 26#usize, chosen) →
      Tcp.choose_len vecTcpMemory host 0#u64 = ok (some 26#usize, chosen)) :
    let plan : output.Plan := { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }
    let chosen : AppVecTcpHost := { host with
      prepared := .Row slot
      built := { plan := plan, header := 20#usize, window := window } }
    ∃ endSeq sent pos ack,
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare vecTcpMemory host 0#u64 =
        ok (some { len := 26#usize, requested := loopbackData26IpSend, least := 0#usize }, chosen) ∧
      seq.wire sendSeq = ok pos ∧ seq.wire recvNext = ok ack ∧
      endSeq.val = sendSeq.val + 6 ∧ sent.incarnation.send.next = endSeq ∧
      sent.incarnation.send.max = endSeq ∧ sent.incarnation.send.una = sendSeq ∧
      sent.incarnation.state = .Established ∧ sent.flight = row.flight ∧ sent.send_buffer = tx ∧
      sent.incarnation.ack_owed = false ∧ sent.incarnation.last_send = 0#u64 ∧
      sent.incarnation.timers.ack = seq.FAR ∧ sent.incarnation.timers.persist = seq.FAR ∧
      sent.incarnation.timers.retransmit = (if row.incarnation.ecn.timer_hold then seq.FAR else rtoMs row) ∧
      sent.owes = decide (endSeq = row.incarnation.send.iss) ∧
      (0#u64 < row.incarnation.timers.time_wait → 0#u64 < row.incarnation.timers.idle →
        0#u64 < row.incarnation.timers.wake → 0#u64 < rtoMs row → 0#u64 < sent.incarnation.timers.wake) ∧
      LoopbackTcpEchoSentPreserved row sent ∧
      ∀ (out : Slice U8), out.length = 26 → ∃ out' : Slice U8,
        let rows := alloc.vec.Vec.mk (host.rows.slice.set_opt slot (some sent))
        let turn := if next < rows.slice.len then next else 0#usize
        Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit vecTcpMemory chosen 0#u64 out =
          ok ({ chosen with rows := rows, turn := turn, prepared := .Nothing }, out') ∧
        out'.length = 26 ∧ TcpSegmentRfc.tb out'.val = TcpProtoSpec.WireRoundTrip.encode
          (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
          (TcpSegmentRfc.segOf (loopbackEchoDataOutgoingWindow localPort remotePort pos ack window) [] loopbackEchoPayload.val) := by
  exact loopback_echo_data_host_readback host row slot next localPort remotePort sendSeq recvNext window
    fields.toLoopbackTcpEchoSendFields tx start len capacity wf bytes (fields.planned tx len)
    (fun _ => ⟨fields.initial, fields.txWarm, fields.cwnd, fields.issBound⟩) build clock increment lookup choose

/-- Exact native data preparation, emission and reached wake. -/
theorem loopback_echo_initial_data_host_window_and_wake
    (host : AppVecTcpHost) (row : LoopbackTcpRow) (slot next : Usize)
    (localPort remotePort : U16) (sendSeq recvNext : U64)
    (window : U16) (fields : LoopbackTcpEchoInitialFields row localPort remotePort sendSeq recvNext window)
    (tx : ring.Ring (alloc.vec.Vec U8)) (start : tx.start = 0#usize) (len : tx.len = 6#usize)
    (capacity : ((bufLaw vecTcpStorageLaws).view tx.storage).length = 8192)
    (wf : RingWf (bufLaw vecTcpStorageLaws) tx)
    (bytes : ringBytes (bufLaw vecTcpStorageLaws) tx = loopbackEchoPayload.val)
    (build : let queued := { row with owes := true, send_buffer := tx }
      let plan : output.Plan := { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }
      output.Conn.build bRef bMut eRef eMut queued plan =
        ok (some { plan := plan, header := 20#usize, window := window }))
    (clock : host.clock = 0#u64) (increment : slot + 1#usize = ok next)
    (lookup : host.rows.slice.val[slot.val]? = some { row with owes := true, send_buffer := tx })
    (choose : let plan : output.Plan := { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }
      let chosen : AppVecTcpHost := { host with
        prepared := .Row slot
        built := { plan := plan, header := 20#usize, window := window } }
      Tcp.offer vecTcpMemory host slot 0#u64 = ok (some 26#usize, chosen) →
      Tcp.choose_len vecTcpMemory host 0#u64 = ok (some 26#usize, chosen)) :
    let plan : output.Plan := { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }
    let chosen : AppVecTcpHost := { host with
      prepared := .Row slot
      built := { plan := plan, header := 20#usize, window := window } }
    ∃ endSeq sent pos ack,
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare vecTcpMemory host 0#u64 =
        ok (some { len := 26#usize, requested := loopbackData26IpSend, least := 0#usize }, chosen) ∧
      seq.wire sendSeq = ok pos ∧ seq.wire recvNext = ok ack ∧
      endSeq.val = sendSeq.val + 6 ∧ sent.incarnation.send.next = endSeq ∧
      sent.incarnation.send.max = endSeq ∧ sent.incarnation.send.una = sendSeq ∧
      sent.incarnation.state = .Established ∧ sent.flight = row.flight ∧ sent.send_buffer = tx ∧
      sent.incarnation.ack_owed = false ∧ sent.incarnation.last_send = 0#u64 ∧
      sent.incarnation.timers.ack = seq.FAR ∧ sent.incarnation.timers.persist = seq.FAR ∧
      sent.incarnation.timers.retransmit = (if row.incarnation.ecn.timer_hold then seq.FAR else rtoMs row) ∧
      sent.owes = decide (endSeq = row.incarnation.send.iss) ∧
      (0#u64 < row.incarnation.timers.time_wait → 0#u64 < row.incarnation.timers.idle →
        0#u64 < row.incarnation.timers.wake → 0#u64 < rtoMs row → 0#u64 < sent.incarnation.timers.wake) ∧
      ∀ (out : Slice U8), out.length = 26 → ∃ out' : Slice U8,
        let rows := alloc.vec.Vec.mk (host.rows.slice.set_opt slot (some sent))
        let turn := if next < rows.slice.len then next else 0#usize
        Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit vecTcpMemory chosen 0#u64 out =
          ok ({ chosen with rows := rows, turn := turn, prepared := .Nothing }, out') ∧
        out'.length = 26 ∧ TcpSegmentRfc.tb out'.val = TcpProtoSpec.WireRoundTrip.encode
          (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
          (TcpSegmentRfc.segOf (loopbackEchoDataOutgoingWindow localPort remotePort pos ack window) [] loopbackEchoPayload.val) := by
  obtain ⟨endSeq, sent, pos, ack, prepare, posRun, ackRun, endVal, sentNext, sentMax, sentUna,
    sentState, sentTable, sentRing, sentAckOwed, sentClock, sentAck, sentPersist, sentRetrans, sentOwes, wake, _, emit⟩ :=
      loopback_echo_initial_data_host_readback host row slot next localPort remotePort sendSeq recvNext
        window fields tx start len capacity wf bytes build clock increment lookup choose
  exact ⟨endSeq, sent, pos, ack, prepare, posRun, ackRun, endVal, sentNext, sentMax, sentUna,
    sentState, sentTable, sentRing, sentAckOwed, sentClock, sentAck, sentPersist, sentRetrans, sentOwes, wake, emit⟩

/-- Exact native data preparation and emission for the advertised window. -/
theorem loopback_echo_initial_data_host_window
    (host : AppVecTcpHost) (row : LoopbackTcpRow) (slot next : Usize)
    (localPort remotePort : U16) (sendSeq recvNext : U64)
    (window : U16) (fields : LoopbackTcpEchoInitialFields row localPort remotePort sendSeq recvNext window)
    (tx : ring.Ring (alloc.vec.Vec U8)) (start : tx.start = 0#usize) (len : tx.len = 6#usize)
    (capacity : ((bufLaw vecTcpStorageLaws).view tx.storage).length = 8192)
    (wf : RingWf (bufLaw vecTcpStorageLaws) tx)
    (bytes : ringBytes (bufLaw vecTcpStorageLaws) tx = loopbackEchoPayload.val)
    (build : let queued := { row with owes := true, send_buffer := tx }
      let plan : output.Plan := { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }
      output.Conn.build bRef bMut eRef eMut queued plan =
        ok (some { plan := plan, header := 20#usize, window := window }))
    (clock : host.clock = 0#u64) (increment : slot + 1#usize = ok next)
    (lookup : host.rows.slice.val[slot.val]? = some { row with owes := true, send_buffer := tx })
    (choose : let plan : output.Plan := { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }
      let chosen : AppVecTcpHost := { host with
        prepared := .Row slot
        built := { plan := plan, header := 20#usize, window := window } }
      Tcp.offer vecTcpMemory host slot 0#u64 = ok (some 26#usize, chosen) →
      Tcp.choose_len vecTcpMemory host 0#u64 = ok (some 26#usize, chosen)) :
    let plan : output.Plan := { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }
    let chosen : AppVecTcpHost := { host with
      prepared := .Row slot
      built := { plan := plan, header := 20#usize, window := window } }
    ∃ endSeq sent pos ack,
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare vecTcpMemory host 0#u64 =
        ok (some { len := 26#usize, requested := loopbackData26IpSend, least := 0#usize }, chosen) ∧
      seq.wire sendSeq = ok pos ∧ seq.wire recvNext = ok ack ∧
      endSeq.val = sendSeq.val + 6 ∧ sent.incarnation.send.next = endSeq ∧
      sent.incarnation.send.max = endSeq ∧ sent.incarnation.send.una = sendSeq ∧
      sent.incarnation.state = .Established ∧ sent.flight = row.flight ∧ sent.send_buffer = tx ∧
      sent.incarnation.ack_owed = false ∧ sent.incarnation.last_send = 0#u64 ∧
      sent.incarnation.timers.ack = seq.FAR ∧ sent.incarnation.timers.persist = seq.FAR ∧
      sent.incarnation.timers.retransmit = (if row.incarnation.ecn.timer_hold then seq.FAR else rtoMs row) ∧
      sent.owes = decide (endSeq = row.incarnation.send.iss) ∧
      ∀ (out : Slice U8), out.length = 26 → ∃ out' : Slice U8,
        let rows := alloc.vec.Vec.mk (host.rows.slice.set_opt slot (some sent))
        let turn := if next < rows.slice.len then next else 0#usize
        Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit vecTcpMemory chosen 0#u64 out =
          ok ({ chosen with rows := rows, turn := turn, prepared := .Nothing }, out') ∧
        out'.length = 26 ∧ TcpSegmentRfc.tb out'.val = TcpProtoSpec.WireRoundTrip.encode
          (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
          (TcpSegmentRfc.segOf (loopbackEchoDataOutgoingWindow localPort remotePort pos ack window) [] loopbackEchoPayload.val) := by
  obtain ⟨endSeq, sent, pos, ack, prepare, posRun, ackRun, endVal, sentNext, sentMax, sentUna,
    sentState, sentTable, sentRing, sentAckOwed, sentClock, sentAck, sentPersist, sentRetrans, sentOwes, _, emit⟩ :=
      loopback_echo_initial_data_host_window_and_wake host row slot next localPort remotePort sendSeq recvNext
        window fields tx start len capacity wf bytes build clock increment lookup choose
  exact ⟨endSeq, sent, pos, ack, prepare, posRun, ackRun, endVal, sentNext, sentMax, sentUna,
    sentState, sentTable, sentRing, sentAckOwed, sentClock, sentAck, sentPersist, sentRetrans, sentOwes, emit⟩

/-- The first data send from the pristine client advertises 8192 bytes. -/
theorem loopback_echo_initial_data_host
    (host : AppVecTcpHost) (row : LoopbackTcpRow) (slot next : Usize)
    (localPort remotePort : U16) (sendSeq recvNext : U64)
    (fields : LoopbackTcpEchoInitialFields row localPort remotePort sendSeq recvNext)
    (tx : ring.Ring (alloc.vec.Vec U8)) (start : tx.start = 0#usize) (len : tx.len = 6#usize)
    (capacity : ((bufLaw vecTcpStorageLaws).view tx.storage).length = 8192)
    (wf : RingWf (bufLaw vecTcpStorageLaws) tx)
    (bytes : ringBytes (bufLaw vecTcpStorageLaws) tx = loopbackEchoPayload.val)
    (clock : host.clock = 0#u64) (increment : slot + 1#usize = ok next)
    (lookup : host.rows.slice.val[slot.val]? = some { row with owes := true, send_buffer := tx })
    (choose : let plan : output.Plan := { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }
      let chosen : AppVecTcpHost := { host with
        prepared := .Row slot
        built := { plan := plan, header := 20#usize, window := 8192#u16 } }
      Tcp.offer vecTcpMemory host slot 0#u64 = ok (some 26#usize, chosen) →
      Tcp.choose_len vecTcpMemory host 0#u64 = ok (some 26#usize, chosen)) :
    let plan : output.Plan := { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }
    let chosen : AppVecTcpHost := { host with
      prepared := .Row slot
      built := { plan := plan, header := 20#usize, window := 8192#u16 } }
    ∃ endSeq sent pos ack,
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare vecTcpMemory host 0#u64 =
        ok (some { len := 26#usize, requested := loopbackData26IpSend, least := 0#usize }, chosen) ∧
      seq.wire sendSeq = ok pos ∧ seq.wire recvNext = ok ack ∧
      endSeq.val = sendSeq.val + 6 ∧ sent.incarnation.send.next = endSeq ∧
      sent.incarnation.send.max = endSeq ∧ sent.incarnation.send.una = sendSeq ∧
      sent.incarnation.state = .Established ∧ sent.flight = row.flight ∧ sent.send_buffer = tx ∧
      sent.incarnation.ack_owed = false ∧ sent.incarnation.last_send = 0#u64 ∧
      sent.incarnation.timers.ack = seq.FAR ∧ sent.incarnation.timers.persist = seq.FAR ∧
      sent.incarnation.timers.retransmit = (if row.incarnation.ecn.timer_hold then seq.FAR else rtoMs row) ∧
      sent.owes = decide (endSeq = row.incarnation.send.iss) ∧
      ∀ (out : Slice U8), out.length = 26 → ∃ out' : Slice U8,
        let rows := alloc.vec.Vec.mk (host.rows.slice.set_opt slot (some sent))
        let turn := if next < rows.slice.len then next else 0#usize
        Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit vecTcpMemory chosen 0#u64 out =
          ok ({ chosen with rows := rows, turn := turn, prepared := .Nothing }, out') ∧
        out'.length = 26 ∧ TcpSegmentRfc.tb out'.val = TcpProtoSpec.WireRoundTrip.encode
          (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
          (TcpSegmentRfc.segOf (loopbackEchoDataOutgoing localPort remotePort pos ack) [] loopbackEchoPayload.val) := by
  have built := loopback_echo_six_bytes_build_fast (sendSeq := sendSeq) fields.recvCap fields.recvLen
    fields.sent.recvEdge fields.sent.recvNextEq fields.sent.receiveShift fields.stampsOff fields.txWarm tx
  exact loopback_echo_initial_data_host_window host row slot next localPort remotePort sendSeq recvNext
    8192#u16 fields tx start len capacity wf bytes built clock increment lookup choose

/-- The server's echo reply preserves the retained 8186-byte native receive window. -/
theorem loopback_echo_reply_data_host
    (host : AppVecTcpHost) (row : LoopbackTcpRow) (slot next : Usize)
    (localPort remotePort : U16) (sendSeq recvNext : U64)
    (fields : LoopbackTcpEchoInitialFields row localPort remotePort sendSeq recvNext 8186#u16)
    (tx : ring.Ring (alloc.vec.Vec U8)) (start : tx.start = 0#usize) (len : tx.len = 6#usize)
    (capacity : ((bufLaw vecTcpStorageLaws).view tx.storage).length = 8192)
    (wf : RingWf (bufLaw vecTcpStorageLaws) tx)
    (bytes : ringBytes (bufLaw vecTcpStorageLaws) tx = loopbackEchoPayload.val)
    (clock : host.clock = 0#u64) (increment : slot + 1#usize = ok next)
    (lookup : host.rows.slice.val[slot.val]? = some { row with owes := true, send_buffer := tx })
    (choose : let plan : output.Plan := { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }
      let chosen : AppVecTcpHost := { host with
        prepared := .Row slot
        built := { plan := plan, header := 20#usize, window := 8186#u16 } }
      Tcp.offer vecTcpMemory host slot 0#u64 = ok (some 26#usize, chosen) →
      Tcp.choose_len vecTcpMemory host 0#u64 = ok (some 26#usize, chosen)) :
    let plan : output.Plan := { seq := sendSeq, text := 6#u64, flags := arrive.ACK ||| arrive.PSH }
    let chosen : AppVecTcpHost := { host with
      prepared := .Row slot
      built := { plan := plan, header := 20#usize, window := 8186#u16 } }
    ∃ endSeq sent pos ack,
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare vecTcpMemory host 0#u64 =
        ok (some { len := 26#usize, requested := loopbackData26IpSend, least := 0#usize }, chosen) ∧
      seq.wire sendSeq = ok pos ∧ seq.wire recvNext = ok ack ∧
      endSeq.val = sendSeq.val + 6 ∧ sent.incarnation.send.next = endSeq ∧
      sent.incarnation.send.max = endSeq ∧ sent.incarnation.send.una = sendSeq ∧
      sent.incarnation.state = .Established ∧ sent.flight = row.flight ∧ sent.send_buffer = tx ∧
      sent.incarnation.ack_owed = false ∧ sent.incarnation.last_send = 0#u64 ∧
      sent.incarnation.timers.ack = seq.FAR ∧ sent.incarnation.timers.persist = seq.FAR ∧
      sent.incarnation.timers.retransmit = (if row.incarnation.ecn.timer_hold then seq.FAR else rtoMs row) ∧
      sent.owes = decide (endSeq = row.incarnation.send.iss) ∧
      ∀ (out : Slice U8), out.length = 26 → ∃ out' : Slice U8,
        let rows := alloc.vec.Vec.mk (host.rows.slice.set_opt slot (some sent))
        let turn := if next < rows.slice.len then next else 0#usize
        Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit vecTcpMemory chosen 0#u64 out =
          ok ({ chosen with rows := rows, turn := turn, prepared := .Nothing }, out') ∧
        out'.length = 26 ∧ TcpSegmentRfc.tb out'.val = TcpProtoSpec.WireRoundTrip.encode
          (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
          (TcpSegmentRfc.segOf (loopbackEchoDataOutgoingWindow localPort remotePort pos ack 8186#u16) [] loopbackEchoPayload.val) :=
  have edge : row.incarnation.recv.edge.val = row.incarnation.recv.next.val + 8186 := by
    rw [fields.sent.recvNextEq]
    exact fields.sent.recvEdge
  have window := loopback_echo_receive_window_field_8186
    { row with owes := true, send_buffer := tx } (arrive.ACK ||| arrive.PSH) fields.recvCap
    (Or.inl fields.recvLen) edge fields.sendMss fields.sent.receiveShift
    (by unfold arrive.ACK arrive.PSH arrive.SYN; decide)
  loopback_echo_initial_data_host_window host row slot next localPort remotePort sendSeq recvNext
    8186#u16 fields tx start len capacity wf bytes
    (loopback_echo_six_bytes_build_window 8186#u16 sendSeq fields.stampsOff fields.txWarm tx window)
    clock increment lookup choose

#print axioms loopback_echo_data_host_readback
#print axioms loopback_echo_initial_data_host_readback
#print axioms loopback_echo_initial_data_host_window_and_wake
#print axioms loopback_echo_initial_data_host_window
#print axioms loopback_echo_initial_data_host
#print axioms loopback_echo_reply_data_host

end StackGlue.Poll
