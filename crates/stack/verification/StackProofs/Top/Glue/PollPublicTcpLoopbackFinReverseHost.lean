import StackProofs.Top.Glue.PollPublicTcpLoopbackFinHost
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinSent
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinPeerAck
import StackProofs.Top.Glue.PollPublicTcpLoopbackSendOpen

/-! # Native server FIN after acknowledging the first close frame -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpEffect

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

/-- Reached CloseWait server after closing the remaining send direction. -/
structure LoopbackReverseFinReady (row : LoopbackTcpRow) (window : U16 := 8185#u16)
    (unread : Usize := 0#usize) : Prop where
  state : row.incarnation.state = .CloseWait
  queued : row.incarnation.send.fin = .Queued
  empty : row.send_buffer.len = 0#usize
  drainedUna : row.incarnation.send.una = row.incarnation.send.next
  drainedMax : row.incarnation.send.max = row.incarnation.send.next
  sendOpen : row.incarnation.send.window ≠ 0#u64 ∧ LoopbackSendOpen row.incarnation.send
  seqBound : row.incarnation.send.next.val + 1 ≤ U64.max
  pastIss : row.incarnation.send.iss < row.incarnation.send.next
  resend : row.incarnation.resend = .No
  noPathRetry : row.flight.retry_end = 0#u64
  keepAlive : row.incarnation.keep_alive_owed = .No
  reset : row.reset = .None
  idle : row.incarnation.idle = .Off
  coldClear : row.incarnation.cold_mask &&& conn.COLD_TX = 0#u8
  planWarm : row.incarnation.cold_mask &&& TcpEffect.planNewColdMask = 0#u8
  shift : row.incarnation.agreed.receive_shift = 0#u8
  edge : row.incarnation.recv.edge.val = row.incarnation.recv.next.val + window.val
  recvCap : row.recv_buffer.storage.val.length = 8192
  recvLen : row.recv_buffer.len = unread
  mss : row.incarnation.agreed.send_mss = 1460#u64
  stamps : row.incarnation.agreed.stamps = .Off
  network : row.incarnation.ends.network = .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address
  checksum : TcpLayerTopInv.TxChecksumAndMtuOk row
  now : row.now = 0#u64
  wake : 0#u64 < row.incarnation.timers.wake
  owes : row.owes = true

private theorem reverse_fin_window_field (row : LoopbackTcpRow) {window : U16} {unread : Usize}
    (ready : LoopbackReverseFinReady row window unread)
    (fits : unread.val ≤ 8192) (small : 8192 - unread.val < window.val + 1460) :
    output.Conn.window_field bRef bMut eRef eMut row (arrive.ACK ||| arrive.FIN) = ok window := by
  have noSyn : (arrive.ACK ||| arrive.FIN) &&& arrive.SYN = 0#u8 := by
    rw [arrive.ACK_eq, arrive.FIN_eq, arrive.SYN_eq]
    decide
  exact loopback_receive_window_field row _ window unread
    ready.recvCap ready.recvLen ready.edge ready.mss ready.shift noSyn fits small

/-- The server is selected after the quiet client and optional listener. The
native send moves CloseWait to LastAck and writes the FIN|ACK with the window left. -/
theorem loopback_native_reverse_fin_host_with_readback
    (host : AppVecTcpHost) (server client : LoopbackTcpRow) (extra : Option LoopbackTcpRow)
    {window : U16} {unread : Usize} (ready : LoopbackReverseFinReady server window unread) (rows : host.rows = loopbackTcpRowsOf server client extra)
    (clock : host.clock = 0#u64) (turn : host.turn = 1#usize)
    (owed : host.owed_len = 0#usize) (deferred : host.deferred_mask = 0#u8)
    (clientWake : 0#u64 < client.incarnation.timers.wake) (clientQuiet : client.owes = false)
    (spareQuiet : ∀ spare, extra = some spare → 0#u64 < spare.incarnation.timers.wake ∧ spare.owes = false)
    (fits : unread.val ≤ 8192 := by decide) (small : 8192 - unread.val < window.val + 1460 := by decide) :
    let chosen := loopbackFinPreparedWindow host server 0#usize window
    ∃ (sent : LoopbackTcpRow) (sequence acknowledgment : U32),
      seq.wire server.incarnation.send.next = ok sequence ∧
      seq.wire server.incarnation.recv.next = ok acknowledgment ∧
      sent.incarnation.state = .LastAck ∧
      sent.incarnation.send.next.val = server.incarnation.send.next.val + 1 ∧
      sent.incarnation.send.max = sent.incarnation.send.next ∧
      sent.incarnation.send.una = server.incarnation.send.una ∧
      sent.incarnation.send.fin = .Sent server.incarnation.send.next ∧ sent.owes = false ∧
      sent.incarnation.recv.next = server.incarnation.recv.next ∧
      sent.incarnation.recv.edge = server.incarnation.recv.edge ∧
      sent.send_buffer = server.send_buffer ∧ sent.recv_buffer = server.recv_buffer ∧
      sent.generation = server.generation ∧ sent.orphaned = server.orphaned ∧
      (server.incarnation.timers.retransmit = seq.FAR →
        0#u64 < server.incarnation.timers.time_wait → 0#u64 < server.incarnation.timers.idle →
        0#u64 < rtoMs server → 0#u64 < sent.incarnation.timers.wake) ∧
      LoopbackFinSentReadback server sent ∧
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare vecTcpMemory host 0#u64 =
        ok (some { len := 20#usize, requested := loopbackHdr20IpSend, least := 0#usize }, chosen) ∧
      ∀ (out : Slice U8), out.length = 20 → ∃ out' : Slice U8,
        Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit vecTcpMemory chosen 0#u64 out =
          ok ({ chosen with rows := loopbackTcpRowsOf sent client extra,
                            turn := 1#usize, prepared := .Nothing }, out') ∧
        out'.length = 20 ∧ TcpSegmentRfc.tb out'.val = TcpProtoSpec.WireRoundTrip.encode
          (TcpSegmentRfc.netOf server.incarnation.ends.network)
          (TcpSegmentRfc.segOf (loopbackFinOutgoingWindow server sequence acknowledgment window) [] []) := by
  let chosen := loopbackFinPreparedWindow host server 0#usize window
  have serverAt : host.rows.slice.val[(0#usize).val]? = some server := by rw [rows]; cases extra <;> rfl
  have clientAt : host.rows.slice.val[(1#usize).val]? = some client := by rw [rows]; cases extra <;> rfl
  have quiet1 := loopback_tcp_row_prepare_quiet_at host client 1#usize clientAt
    (loopback_restore_tcp_row host.rows 1#usize client clientAt) clock clientWake clientQuiet
  have quiet2 : extra.isSome = true → Tcp.offer vecTcpMemory host 2#usize 0#u64 = ok (none, host) := by
    cases extra with
    | none => intro h; cases h
    | some spare =>
      intro _
      have at2 : host.rows.slice.val[(2#usize).val]? = some spare := by rw [rows]; rfl
      exact loopback_tcp_row_prepare_quiet_at host spare 2#usize at2
        (loopback_restore_tcp_row host.rows 2#usize spare at2) clock
        (spareQuiet spare rfl).1 (spareQuiet spare rfl).2
  have field := reverse_fin_window_field server ready fits small
  have candidate : LoopbackFinCandidateFields server window :=
    ⟨Or.inr ready.state, ready.queued, ready.empty, ready.drainedUna, ready.drainedMax,
      ready.sendOpen, ready.pastIss, ready.resend,
      ready.noPathRetry, ready.reset, ready.coldClear, ready.planWarm, field, ready.stamps, ready.now,
      ready.wake, ready.owes⟩
  have selected := loopback_native_fin_candidate host server 0#usize candidate clock serverAt
  have choose := loopback_choose_server_after_ack host chosen server client extra rows owed deferred turn quiet1 quiet2 selected
  have request : send_of_with server.incarnation.ends.network 20#usize 0#u8 none = ok loopbackHdr20IpSend := by
    rw [ready.network]
    simpa [loopbackAckIpSend, loopbackSynIpSend, loopbackHdr20IpSend, PROTOCOL_eq] using loopback_send_of_with_ack
  have prepare := loopback_echo_host_prepare_request host chosen server 0#usize 20#usize loopbackHdr20IpSend
    choose rfl serverAt ready.coldClear request
  obtain ⟨_, sent, send, endVal, next, max, una, fin, status, noOwes, _, _, recvNext, recvEdge, sendRing,
    recvRing, generation, ownership, _, positiveWake, readback⟩ :=
    loopback_native_fin_sent_with_frame server window (Or.inr ready.state) ready.empty ready.drainedUna
      ready.drainedMax ready.seqBound ready.pastIss ready.resend ready.noPathRetry ready.keepAlive ready.reset
      ready.idle ready.coldClear ready.shift ready.edge
  rw [ready.state] at status
  obtain ⟨sequence, seqWire, _⟩ := TcpEffect.wire_exists server.incarnation.send.next
  obtain ⟨acknowledgment, ackWire, _⟩ := TcpEffect.wire_exists server.incarnation.recv.next
  have wakeAfter (retrans : server.incarnation.timers.retransmit = seq.FAR)
      (timeWait : 0#u64 < server.incarnation.timers.time_wait)
      (idleTimer : 0#u64 < server.incarnation.timers.idle) (rto : 0#u64 < rtoMs server) :
      0#u64 < sent.incarnation.timers.wake :=
    positiveWake retrans timeWait idleTimer ready.wake rto
  refine ⟨sent, sequence, acknowledgment, seqWire, ackWire, status,
    (congrArg UScalar.val next).trans endVal, max.trans next.symm, una, fin, noOwes, recvNext,
    recvEdge, sendRing, recvRing, generation, ownership, wakeAfter, readback, prepare, ?_⟩
  intro out outLen
  obtain ⟨built, out', _, _, _, build, write, writtenLen, _, _, _, _, _, _, _, seq', ack', seqRun, ackRun,
    encoded⟩ := loopback_native_fin_write_window server out window field ready.coldClear ready.stamps
      ready.network ready.checksum outLen
  have exactBuild : output.Conn.build bRef bMut eRef eMut server (loopbackFinPlan server) =
      ok (some (loopbackFinBuiltWindow server window)) :=
    loopback_native_fin_build_window server _ field ready.stamps ready.coldClear
  have sameBuilt := Option.some.inj (Library.ok_inj (build.symm.trans exactBuild))
  rw [sameBuilt] at write
  rw [seqWire, Result.ok.injEq] at seqRun
  rw [ackWire, Result.ok.injEq] at ackRun
  subst seq'
  subst ack'
  have emit := loopback_echo_six_bytes_host_emit chosen server sent 0#usize 1#usize out out'
    clock rfl serverAt ready.now write send (StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl)
  refine ⟨out', ?_, writtenLen, encoded⟩
  have table : chosen.rows = loopbackTcpRowsOf server client extra := rows
  dsimp only at emit
  rw [table] at emit
  cases extra <;> exact emit

theorem loopback_native_reverse_fin_host
    (host : AppVecTcpHost) (server client : LoopbackTcpRow) (extra : Option LoopbackTcpRow)
    {window : U16} {unread : Usize} (ready : LoopbackReverseFinReady server window unread) (rows : host.rows = loopbackTcpRowsOf server client extra)
    (clock : host.clock = 0#u64) (turn : host.turn = 1#usize)
    (owed : host.owed_len = 0#usize) (deferred : host.deferred_mask = 0#u8)
    (clientWake : 0#u64 < client.incarnation.timers.wake) (clientQuiet : client.owes = false)
    (spareQuiet : ∀ spare, extra = some spare → 0#u64 < spare.incarnation.timers.wake ∧ spare.owes = false)
    (fits : unread.val ≤ 8192 := by decide) (small : 8192 - unread.val < window.val + 1460 := by decide) :
    let chosen := loopbackFinPreparedWindow host server 0#usize window
    ∃ (sent : LoopbackTcpRow) (sequence acknowledgment : U32),
      seq.wire server.incarnation.send.next = ok sequence ∧
      seq.wire server.incarnation.recv.next = ok acknowledgment ∧
      sent.incarnation.state = .LastAck ∧
      sent.incarnation.send.next.val = server.incarnation.send.next.val + 1 ∧
      sent.incarnation.send.max = sent.incarnation.send.next ∧
      sent.incarnation.send.una = server.incarnation.send.una ∧
      sent.incarnation.send.fin = .Sent server.incarnation.send.next ∧ sent.owes = false ∧
      sent.incarnation.recv.next = server.incarnation.recv.next ∧
      sent.incarnation.recv.edge = server.incarnation.recv.edge ∧
      sent.send_buffer = server.send_buffer ∧ sent.recv_buffer = server.recv_buffer ∧
      sent.generation = server.generation ∧ sent.orphaned = server.orphaned ∧
      (server.incarnation.timers.retransmit = seq.FAR →
        0#u64 < server.incarnation.timers.time_wait → 0#u64 < server.incarnation.timers.idle →
        0#u64 < rtoMs server → 0#u64 < sent.incarnation.timers.wake) ∧
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare vecTcpMemory host 0#u64 =
        ok (some { len := 20#usize, requested := loopbackHdr20IpSend, least := 0#usize }, chosen) ∧
      ∀ (out : Slice U8), out.length = 20 → ∃ out' : Slice U8,
        Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit vecTcpMemory chosen 0#u64 out =
          ok ({ chosen with rows := loopbackTcpRowsOf sent client extra,
                            turn := 1#usize, prepared := .Nothing }, out') ∧
        out'.length = 20 ∧ TcpSegmentRfc.tb out'.val = TcpProtoSpec.WireRoundTrip.encode
          (TcpSegmentRfc.netOf server.incarnation.ends.network)
          (TcpSegmentRfc.segOf (loopbackFinOutgoingWindow server sequence acknowledgment window) [] []) := by
  obtain ⟨sent, sequence, acknowledgment, seqWire, ackWire, state, next, max, una, fin,
    owes, recvNext, recvEdge, sendRing, recvRing, generation, ownership, positiveWake, _, prepare, emit⟩ :=
    loopback_native_reverse_fin_host_with_readback host server client extra ready rows clock turn
      owed deferred clientWake clientQuiet spareQuiet fits small
  exact ⟨sent, sequence, acknowledgment, seqWire, ackWire, state, next, max, una, fin,
    owes, recvNext, recvEdge, sendRing, recvRing, generation, ownership, positiveWake, prepare, emit⟩

#print axioms loopback_native_reverse_fin_host_with_readback
#print axioms loopback_native_reverse_fin_host

end StackGlue.Poll
