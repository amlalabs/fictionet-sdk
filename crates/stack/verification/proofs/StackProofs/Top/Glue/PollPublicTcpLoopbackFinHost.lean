import StackProofs.Top.Glue.PollPublicTcpLoopbackFinSent
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoAckHost
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoSchedule
import StackProofs.Top.Glue.PollPublicTcpLoopbackSendOpen
import StackProofs.Top.Glue.PollPublicTcpLoopbackWaitKept

/-! # Native first FIN on the two- and three-row loopback hosts -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpEffect

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

/-- Readback required from the reached row after native close queued a FIN. -/
structure LoopbackFinReady (row : LoopbackTcpRow) : Prop where
  state : row.incarnation.state = .FinWait1 ∨ row.incarnation.state = .CloseWait
  queued : row.incarnation.send.fin = .Queued
  sendEmpty : row.send_buffer.len = 0#usize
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
  warm : row.incarnation.cold_mask = 0#u8
  receiveShift : row.incarnation.agreed.receive_shift = 0#u8
  recvEdge : row.incarnation.recv.edge.val = row.incarnation.recv.next.val + 8186
  recvEmpty : row.recv_buffer.len = 0#usize
  recvCapacity : row.recv_buffer.storage.val.length = 8192
  sendMss : row.incarnation.agreed.send_mss = 1460#u64
  stamps : row.incarnation.agreed.stamps = .Off
  network : row.incarnation.ends.network = .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address
  checksum : TcpLayerTopInv.TxChecksumAndMtuOk row
  now : row.now = 0#u64
  wake : 0#u64 < row.incarnation.timers.wake
  owes : row.owes = true

/-- Readback used by the actual native FIN plan and emission. -/
structure LoopbackFinOperativeReady (row : LoopbackTcpRow) : Prop where
  state : row.incarnation.state = .FinWait1 ∨ row.incarnation.state = .CloseWait
  queued : row.incarnation.send.fin = .Queued
  sendEmpty : row.send_buffer.len = 0#usize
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
  planWarm : row.incarnation.cold_mask &&& TcpEffect.planNewColdMask = 0#u8
  receiveShift : row.incarnation.agreed.receive_shift = 0#u8
  recvEdge : row.incarnation.recv.edge.val = row.incarnation.recv.next.val + 8186
  recvEmpty : row.recv_buffer.len = 0#usize
  recvCapacity : row.recv_buffer.storage.val.length = 8192
  sendMss : row.incarnation.agreed.send_mss = 1460#u64
  stamps : row.incarnation.agreed.stamps = .Off
  network : row.incarnation.ends.network = .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address
  checksum : TcpLayerTopInv.TxChecksumAndMtuOk row
  now : row.now = 0#u64
  wake : 0#u64 < row.incarnation.timers.wake
  owes : row.owes = true

/-- The original all-clear readiness supplies the mask tested by native FIN output. -/
theorem LoopbackFinReady.toOperative {row : LoopbackTcpRow} (fields : LoopbackFinReady row) :
    LoopbackFinOperativeReady row :=
  {
    state := fields.state
    queued := fields.queued
    sendEmpty := fields.sendEmpty
    drainedUna := fields.drainedUna
    drainedMax := fields.drainedMax
    sendOpen := fields.sendOpen
    seqBound := fields.seqBound
    pastIss := fields.pastIss
    resend := fields.resend
    noPathRetry := fields.noPathRetry
    keepAlive := fields.keepAlive
    reset := fields.reset
    idle := fields.idle
    planWarm := by rw [fields.warm, TcpEffect.planNewColdMask_eq]; decide
    receiveShift := fields.receiveShift
    recvEdge := fields.recvEdge
    recvEmpty := fields.recvEmpty
    recvCapacity := fields.recvCapacity
    sendMss := fields.sendMss
    stamps := fields.stamps
    network := fields.network
    checksum := fields.checksum
    now := fields.now
    wake := fields.wake
    owes := fields.owes }

def loopbackFinBuiltWindow (row : LoopbackTcpRow) (window : U16) : output.Built :=
  { plan := loopbackFinPlan row, header := 20#usize, window }

private abbrev finBuilt (row : LoopbackTcpRow) := loopbackFinBuiltWindow row 8186#u16

/-- The actual selected slot and built 20-byte FIN segment. -/
def loopbackFinPreparedWindow (host : AppVecTcpHost) (row : LoopbackTcpRow) (slot : Usize) (window : U16) :
    AppVecTcpHost :=
  { host with prepared := .Row slot, built := loopbackFinBuiltWindow row window }

def loopbackFinPrepared (host : AppVecTcpHost) (row : LoopbackTcpRow) (slot : Usize) : AppVecTcpHost :=
  loopbackFinPreparedWindow host row slot 8186#u16

structure LoopbackFinCandidateFields (row : LoopbackTcpRow) (window : U16) : Prop where
  state : row.incarnation.state = .FinWait1 ∨ row.incarnation.state = .CloseWait
  queued : row.incarnation.send.fin = .Queued
  sendEmpty : row.send_buffer.len = 0#usize
  drainedUna : row.incarnation.send.una = row.incarnation.send.next
  drainedMax : row.incarnation.send.max = row.incarnation.send.next
  sendOpen : row.incarnation.send.window ≠ 0#u64 ∧ LoopbackSendOpen row.incarnation.send
  pastIss : row.incarnation.send.iss < row.incarnation.send.next
  resend : row.incarnation.resend = .No
  noPathRetry : row.flight.retry_end = 0#u64
  reset : row.reset = .None
  coldClear : row.incarnation.cold_mask &&& conn.COLD_TX = 0#u8
  planWarm : row.incarnation.cold_mask &&& TcpEffect.planNewColdMask = 0#u8
  windowField : output.Conn.window_field bRef bMut eRef eMut row (arrive.ACK ||| arrive.FIN) = ok window
  stamps : row.incarnation.agreed.stamps = .Off
  now : row.now = 0#u64
  wake : 0#u64 < row.incarnation.timers.wake
  owes : row.owes = true

private theorem clear_tx {row : LoopbackTcpRow} (fields : LoopbackFinReady row) :
    row.incarnation.cold_mask &&& conn.COLD_TX = 0#u8 := by
  rw [fields.warm, conn.COLD_TX_eq]
  decide

private theorem plan_fin_row (host : AppVecTcpHost) (row : LoopbackTcpRow) {window : U16} (fields : LoopbackFinCandidateFields row window) :
    plan_row bRef bMut eRef eMut row host.key host.micros host.built 0#u64 =
        ok (1#u8, row, loopbackFinBuiltWindow row window) := by
  have syn : user.Conn.syn_unsent bRef bMut eRef eMut row = ok false := by
    unfold user.Conn.syn_unsent
    rcases fields.state with h | h <;> rw [h] <;> cases row.incarnation.isn <;> simp
  have plan : output.Conn.plan bRef bMut eRef eMut row =
      ok (.Segment (loopbackFinPlan row)) :=
    loopback_native_fin_plan row fields.state fields.queued fields.sendEmpty fields.drainedUna
      fields.sendOpen fields.planWarm (ne_of_gt fields.pastIss) fields.resend fields.noPathRetry
  have build : output.Conn.build bRef bMut eRef eMut row (loopbackFinPlan row) =
      ok (some (loopbackFinBuiltWindow row window)) :=
    loopback_native_fin_build_window row window fields.windowField fields.stamps fields.coldClear
  have zero : ¬ (loopbackFinPlan row).text > 0#u64 := by change ¬ (0#u64 : U64) < 0#u64; decide
  have fresh : ¬ (loopbackFinPlan row).seq < row.incarnation.send.max := by
    rw [fields.drainedMax]
    exact lt_irrefl _
  have sameTime : ¬ (0#u64 : U64) > row.now := by rw [fields.now]; exact lt_irrefl _
  rw [plan_row_eq, ite_eq_right sameTime, Std.bind_ok, syn, Std.bind_ok, ite_eq_right (by decide : ¬ false = true), Std.bind_ok,
    loopback_wait_kept fields.sendEmpty (.inl fields.sendOpen.1), Std.bind_ok, plan, Std.bind_ok]
  dsimp only
  rw [ite_eq_right zero, ite_eq_right fresh, build, Std.bind_ok]

/-- The selected reached row offers the exact FIN even when it has a finite
wake scheduled after the current zero instant. -/
theorem loopback_native_fin_candidate (host : AppVecTcpHost) (row : LoopbackTcpRow) (slot : Usize)
    {window : U16} (fields : LoopbackFinCandidateFields row window) (clock : host.clock = 0#u64)
    (lookup : host.rows.slice.val[slot.val]? = some row) :
    Tcp.offer vecTcpMemory host slot 0#u64 = ok (some 20#usize, loopbackFinPreparedWindow host row slot window) := by
  let put := fun next => alloc.vec.Vec.mk (host.rows.slice.set_opt slot next)
  have mutableRow : vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut host.rows slot =
      ok (some row, put) := (loopback_vec_row_mut host.rows slot).trans (congrArg (fun found => ok (found, put)) lookup)
  have restore : put (some row) = host.rows := loopback_restore_tcp_row host.rows slot row lookup
  have etaOwes : ({ row with owes := true, reset := .None } : LoopbackTcpRow) = row := by
    rw [← fields.reset, ← fields.owes]
  have length : output.Built.length (loopbackFinBuiltWindow row window) = ok 20#usize := by
    unfold output.Built.length
    have cast : UScalar.cast .Usize (0#u64 : U64) = 0#usize :=
      UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; rfl)
    simp only [loopbackFinBuiltWindow, loopbackFinPlan, lift, Std.bind_ok, cast]
    exact StackDifftest.usize_add_eq 20#usize 0#usize 20#usize rfl
  have planOnce : (1#u8 : U8) ≠ PLAN_AGAIN := by unfold PLAN_AGAIN; decide
  have planned := plan_fin_row host row fields
  have future : ¬ row.incarnation.timers.wake ≤ 0#u64 := not_le_of_gt fields.wake
  rw [Tcp.offer_eq, mutableRow, Std.bind_ok, Std.uncurry_apply_pair]
  dsimp only
  cases TcpLayerTier1.offerWakeActive row <;>
    simp only [Bool.false_eq_true, ↓reduceIte, fields.owes, fields.reset, clock,
      show ¬ (0#u64 : U64) > 0#u64 by decide, future, Std.bind_ok, Std.uncurry_apply_pair] <;>
    rw [etaOwes, planned, Std.bind_ok, Std.uncurry_apply_pair] <;>
    simp only [planOnce, ↓reduceIte, Std.bind_ok, Std.uncurry_apply_pair, bne_self_eq_false, Bool.false_eq_true] <;>
    rw [length, Std.bind_ok, restore, loopbackFinPreparedWindow, clock]

/-- The original first-close FIN has the exact retained 8186 native window. -/
theorem loopback_native_fin_offer (host : AppVecTcpHost) (row : LoopbackTcpRow) (slot : Usize)
    (fields : LoopbackFinReady row) (clock : host.clock = 0#u64)
    (lookup : host.rows.slice.val[slot.val]? = some row) :
    Tcp.offer vecTcpMemory host slot 0#u64 = ok (some 20#usize, loopbackFinPrepared host row slot) := by
  have notSyn : (arrive.ACK ||| arrive.FIN) &&& arrive.SYN = 0#u8 := by
    rw [arrive.ACK_eq, arrive.FIN_eq, arrive.SYN_eq]
    decide
  have planWarm : row.incarnation.cold_mask &&& TcpEffect.planNewColdMask = 0#u8 := by
    rw [fields.warm, TcpEffect.planNewColdMask_eq]
    decide
  have candidate : LoopbackFinCandidateFields row 8186#u16 :=
    ⟨fields.state, fields.queued, fields.sendEmpty, fields.drainedUna, fields.drainedMax,
      fields.sendOpen, fields.pastIss, fields.resend,
      fields.noPathRetry, fields.reset, clear_tx fields, planWarm,
      loopback_echo_receive_window_field_8186 row _ fields.recvCapacity (Or.inl fields.recvEmpty)
        fields.recvEdge fields.sendMss fields.receiveShift notSyn,
      fields.stamps, fields.now, fields.wake, fields.owes⟩
  exact loopback_native_fin_candidate host row slot candidate clock lookup

/-- The client's FIN once the scan of the rows chose row 1, at whichever turn it began. Row 1 is
replaced; the other rows stay. -/
theorem loopback_native_client_fin_host_of_choice (host : AppVecTcpHost) (server client : LoopbackTcpRow)
    (extra : Option LoopbackTcpRow) (fields : LoopbackFinOperativeReady client)
    (rows : host.rows = loopbackTcpRowsOf server client extra)
    (clock : host.clock = 0#u64)
    (choice : Tcp.offer vecTcpMemory host 1#usize 0#u64 =
        ok (some 20#usize, loopbackFinPrepared host client 1#usize) →
      Tcp.choose_len vecTcpMemory host 0#u64 = ok (some 20#usize, loopbackFinPrepared host client 1#usize)) :
    let chosen := loopbackFinPrepared host client 1#usize
    ∃ (sent : LoopbackTcpRow) (sequence acknowledgment : U32),
      seq.wire client.incarnation.send.next = ok sequence ∧
      seq.wire client.incarnation.recv.next = ok acknowledgment ∧
      sent.incarnation.send.fin = .Sent client.incarnation.send.next ∧ sent.owes = false ∧
      LoopbackFinSentReadback client sent ∧
      (client.incarnation.timers.retransmit = seq.FAR →
        0#u64 < client.incarnation.timers.time_wait → 0#u64 < client.incarnation.timers.idle →
        0#u64 < rtoMs client → 0#u64 < sent.incarnation.timers.wake) ∧
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare vecTcpMemory host 0#u64 =
        ok (some { len := 20#usize, requested := loopbackHdr20IpSend, least := 0#usize }, chosen) ∧
      ∀ (out : Slice U8), out.length = 20 → ∃ out' : Slice U8,
        Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit vecTcpMemory chosen 0#u64 out =
          ok ({ chosen with
            rows := loopbackTcpRowsOf server sent extra
            turn := loopbackEchoClientTurn extra
            prepared := .Nothing }, out') ∧
        out'.length = 20 ∧ TcpSegmentRfc.tb out'.val = TcpProtoSpec.WireRoundTrip.encode
          (TcpSegmentRfc.netOf client.incarnation.ends.network)
          (TcpSegmentRfc.segOf (loopbackFinOutgoing client sequence acknowledgment) [] []) := by
  let chosen := loopbackFinPrepared host client 1#usize
  have clientAt : host.rows.slice.val[(1#usize).val]? = some client := by
    rw [rows]
    cases extra <;> rfl
  have coldClear : client.incarnation.cold_mask &&& conn.COLD_TX = 0#u8 := by
    apply UScalar.eq_of_val_eq
    have hot := congrArg UScalar.val fields.planWarm
    rw [UScalar.val_and, TcpEffect.planNewColdMask_eq] at hot
    rw [UScalar.val_and, conn.COLD_TX_val]
    change client.incarnation.cold_mask.val &&& 25 = 0 at hot
    change client.incarnation.cold_mask.val &&& 1 = 0
    calc
      _ = (client.incarnation.cold_mask.val &&& 25) &&& 1 := by
        rw [Nat.and_assoc]
        rfl
      _ = 0 := by rw [hot]; rfl
  have notSyn : (arrive.ACK ||| arrive.FIN) &&& arrive.SYN = 0#u8 := by
    rw [arrive.ACK_eq, arrive.FIN_eq, arrive.SYN_eq]
    decide
  have candidate : LoopbackFinCandidateFields client 8186#u16 :=
    ⟨fields.state, fields.queued, fields.sendEmpty, fields.drainedUna, fields.drainedMax,
      fields.sendOpen, fields.pastIss, fields.resend,
      fields.noPathRetry, fields.reset, coldClear, fields.planWarm,
      loopback_echo_receive_window_field_8186 client _ fields.recvCapacity (Or.inl fields.recvEmpty)
        fields.recvEdge fields.sendMss fields.receiveShift notSyn,
      fields.stamps, fields.now, fields.wake, fields.owes⟩
  have selected := loopback_native_fin_candidate host client 1#usize candidate clock clientAt
  have choose := choice selected
  have request : send_of_with client.incarnation.ends.network 20#usize 0#u8 none = ok loopbackHdr20IpSend := by
    rw [fields.network]
    simpa [loopbackAckIpSend, loopbackSynIpSend, loopbackHdr20IpSend, PROTOCOL_eq] using loopback_send_of_with_ack
  have prepare := loopback_echo_host_prepare_request host chosen client 1#usize 20#usize loopbackHdr20IpSend
    choose rfl clientAt coldClear request
  obtain ⟨_, sent, send, _, _, _, _, fin, _, noOwes, _, _, _, _, _, _, _, _, _, positiveWake, sentReadback⟩ :=
    loopback_native_fin_sent_with_frame client 8186#u16 fields.state fields.sendEmpty fields.drainedUna fields.drainedMax
      fields.seqBound fields.pastIss fields.resend fields.noPathRetry fields.keepAlive fields.reset fields.idle
      coldClear fields.receiveShift fields.recvEdge
  obtain ⟨sequence, seqWire, _⟩ := TcpEffect.wire_exists client.incarnation.send.next
  obtain ⟨acknowledgment, ackWire, _⟩ := TcpEffect.wire_exists client.incarnation.recv.next
  have wakeAfter (retrans : client.incarnation.timers.retransmit = seq.FAR)
      (timeWait : 0#u64 < client.incarnation.timers.time_wait)
      (idleTimer : 0#u64 < client.incarnation.timers.idle) (rto : 0#u64 < rtoMs client) :
      0#u64 < sent.incarnation.timers.wake :=
    positiveWake retrans timeWait idleTimer fields.wake rto
  refine ⟨sent, sequence, acknowledgment, seqWire, ackWire, fin, noOwes, sentReadback, wakeAfter, prepare, ?_⟩
  intro out outLen
  obtain ⟨built, out', _, planEq, hdrEq, build, write, writtenLen, _, _, _, _, _, _, _,
    seq', ack', seqRun, ackRun, encoded⟩ :=
    loopback_native_fin_write client out fields.recvCapacity fields.recvEmpty fields.recvEdge fields.sendMss
      fields.receiveShift coldClear fields.stamps fields.network fields.checksum outLen
  have exactBuild : output.Conn.build bRef bMut eRef eMut client (loopbackFinPlan client) =
      ok (some (finBuilt client)) :=
    loopback_native_fin_build client fields.recvCapacity fields.recvEmpty fields.recvEdge fields.sendMss
      fields.receiveShift fields.stamps coldClear
  have sameBuilt : built = finBuilt client := Option.some.inj (Library.ok_inj (build.symm.trans exactBuild))
  rw [sameBuilt] at write
  rw [seqWire, Result.ok.injEq] at seqRun
  rw [ackWire, Result.ok.injEq] at ackRun
  subst seq'
  subst ack'
  have emit := loopback_echo_six_bytes_host_emit chosen client sent 1#usize 2#usize out out'
    clock rfl clientAt fields.now write send (StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl)
  refine ⟨out', ?_, writtenLen, encoded⟩
  have table : chosen.rows = loopbackTcpRowsOf server client extra := rows
  dsimp only at emit
  rw [table] at emit
  cases extra <;> exact emit

/-- The native client FIN replaces row 1 in the exact two- or three-row
table and leaves the original server and optional listener unchanged. -/
theorem loopback_native_client_fin_host_with_frame (host : AppVecTcpHost) (server client : LoopbackTcpRow)
    (extra : Option LoopbackTcpRow) (fields : LoopbackFinOperativeReady client)
    (rows : host.rows = loopbackTcpRowsOf server client extra)
    (clock : host.clock = 0#u64) (turn : host.turn = loopbackEchoClientTurn extra)
    (owed : host.owed_len = 0#usize) (deferred : host.deferred_mask = 0#u8)
    (serverWake : 0#u64 < server.incarnation.timers.wake) (serverQuiet : server.owes = false)
    (spareQuiet : ∀ spare, extra = some spare → 0#u64 < spare.incarnation.timers.wake ∧ spare.owes = false) :
    let chosen := loopbackFinPrepared host client 1#usize
    ∃ (sent : LoopbackTcpRow) (sequence acknowledgment : U32),
      seq.wire client.incarnation.send.next = ok sequence ∧
      seq.wire client.incarnation.recv.next = ok acknowledgment ∧
      sent.incarnation.send.fin = .Sent client.incarnation.send.next ∧ sent.owes = false ∧
      LoopbackFinSentReadback client sent ∧
      (client.incarnation.timers.retransmit = seq.FAR →
        0#u64 < client.incarnation.timers.time_wait → 0#u64 < client.incarnation.timers.idle →
        0#u64 < rtoMs client → 0#u64 < sent.incarnation.timers.wake) ∧
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare vecTcpMemory host 0#u64 =
        ok (some { len := 20#usize, requested := loopbackHdr20IpSend, least := 0#usize }, chosen) ∧
      ∀ (out : Slice U8), out.length = 20 → ∃ out' : Slice U8,
        Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit vecTcpMemory chosen 0#u64 out =
          ok ({ chosen with
            rows := loopbackTcpRowsOf server sent extra
            turn := loopbackEchoClientTurn extra
            prepared := .Nothing }, out') ∧
        out'.length = 20 ∧ TcpSegmentRfc.tb out'.val = TcpProtoSpec.WireRoundTrip.encode
          (TcpSegmentRfc.netOf client.incarnation.ends.network)
          (TcpSegmentRfc.segOf (loopbackFinOutgoing client sequence acknowledgment) [] []) :=
  loopback_native_client_fin_host_of_choice host server client extra fields rows clock <| by
    have serverAt : host.rows.slice.val[(0#usize).val]? = some server := by
      rw [rows]
      cases extra <;> rfl
    have quiet0 := loopback_tcp_row_prepare_quiet_at host server 0#usize serverAt
      (loopback_restore_tcp_row host.rows 0#usize server serverAt) clock serverWake serverQuiet
    have quiet2 : extra.isSome = true → Tcp.offer vecTcpMemory host 2#usize 0#u64 = ok (none, host) := by
      cases extra with
      | none => intro h; cases h
      | some spare =>
        intro _
        have at2 : host.rows.slice.val[(2#usize).val]? = some spare := by rw [rows]; rfl
        exact loopback_tcp_row_prepare_quiet_at host spare 2#usize at2
          (loopback_restore_tcp_row host.rows 2#usize spare at2) clock
          (spareQuiet spare rfl).1 (spareQuiet spare rfl).2
    exact loopback_echo_choose_client host _ server client extra rows owed deferred turn quiet0 quiet2 20#usize

/-- The original operative host FIN runner. -/
theorem loopback_native_client_fin_host_operative (host : AppVecTcpHost) (server client : LoopbackTcpRow)
    (extra : Option LoopbackTcpRow) (fields : LoopbackFinOperativeReady client)
    (rows : host.rows = loopbackTcpRowsOf server client extra)
    (clock : host.clock = 0#u64) (turn : host.turn = loopbackEchoClientTurn extra)
    (owed : host.owed_len = 0#usize) (deferred : host.deferred_mask = 0#u8)
    (serverWake : 0#u64 < server.incarnation.timers.wake) (serverQuiet : server.owes = false)
    (spareQuiet : ∀ spare, extra = some spare → 0#u64 < spare.incarnation.timers.wake ∧ spare.owes = false) :
    let chosen := loopbackFinPrepared host client 1#usize
    ∃ (sent : LoopbackTcpRow) (sequence acknowledgment : U32),
      seq.wire client.incarnation.send.next = ok sequence ∧
      seq.wire client.incarnation.recv.next = ok acknowledgment ∧
      sent.incarnation.send.fin = .Sent client.incarnation.send.next ∧ sent.owes = false ∧
      (client.incarnation.timers.retransmit = seq.FAR →
        0#u64 < client.incarnation.timers.time_wait → 0#u64 < client.incarnation.timers.idle →
        0#u64 < rtoMs client → 0#u64 < sent.incarnation.timers.wake) ∧
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare vecTcpMemory host 0#u64 =
        ok (some { len := 20#usize, requested := loopbackHdr20IpSend, least := 0#usize }, chosen) ∧
      ∀ (out : Slice U8), out.length = 20 → ∃ out' : Slice U8,
        Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit vecTcpMemory chosen 0#u64 out =
          ok ({ chosen with
            rows := loopbackTcpRowsOf server sent extra
            turn := loopbackEchoClientTurn extra
            prepared := .Nothing }, out') ∧
        out'.length = 20 ∧ TcpSegmentRfc.tb out'.val = TcpProtoSpec.WireRoundTrip.encode
          (TcpSegmentRfc.netOf client.incarnation.ends.network)
          (TcpSegmentRfc.segOf (loopbackFinOutgoing client sequence acknowledgment) [] []) := by
  obtain ⟨sent, sequence, acknowledgment, seqWire, ackWire, fin, owes, _, wake, prepare, emit⟩ :=
    loopback_native_client_fin_host_with_frame host server client extra fields rows clock turn owed deferred
      serverWake serverQuiet spareQuiet
  exact ⟨sent, sequence, acknowledgment, seqWire, ackWire, fin, owes, wake, prepare, emit⟩

theorem loopback_native_client_fin_host_with_wake (host : AppVecTcpHost) (server client : LoopbackTcpRow)
    (extra : Option LoopbackTcpRow) (fields : LoopbackFinReady client)
    (rows : host.rows = loopbackTcpRowsOf server client extra)
    (clock : host.clock = 0#u64) (turn : host.turn = loopbackEchoClientTurn extra)
    (owed : host.owed_len = 0#usize) (deferred : host.deferred_mask = 0#u8)
    (serverWake : 0#u64 < server.incarnation.timers.wake) (serverQuiet : server.owes = false)
    (spareQuiet : ∀ spare, extra = some spare → 0#u64 < spare.incarnation.timers.wake ∧ spare.owes = false) :
    let chosen := loopbackFinPrepared host client 1#usize
    ∃ (sent : LoopbackTcpRow) (sequence acknowledgment : U32),
      seq.wire client.incarnation.send.next = ok sequence ∧
      seq.wire client.incarnation.recv.next = ok acknowledgment ∧
      sent.incarnation.send.fin = .Sent client.incarnation.send.next ∧ sent.owes = false ∧
      (client.incarnation.timers.retransmit = seq.FAR →
        0#u64 < client.incarnation.timers.time_wait → 0#u64 < client.incarnation.timers.idle →
        0#u64 < rtoMs client → 0#u64 < sent.incarnation.timers.wake) ∧
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare vecTcpMemory host 0#u64 =
        ok (some { len := 20#usize, requested := loopbackHdr20IpSend, least := 0#usize }, chosen) ∧
      ∀ (out : Slice U8), out.length = 20 → ∃ out' : Slice U8,
        Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit vecTcpMemory chosen 0#u64 out =
          ok ({ chosen with
            rows := loopbackTcpRowsOf server sent extra
            turn := loopbackEchoClientTurn extra
            prepared := .Nothing }, out') ∧
        out'.length = 20 ∧ TcpSegmentRfc.tb out'.val = TcpProtoSpec.WireRoundTrip.encode
          (TcpSegmentRfc.netOf client.incarnation.ends.network)
          (TcpSegmentRfc.segOf (loopbackFinOutgoing client sequence acknowledgment) [] []) :=
  loopback_native_client_fin_host_operative host server client extra fields.toOperative rows clock turn
    owed deferred serverWake serverQuiet spareQuiet

/-- Native client FIN selection and exact host emission in either arena. -/
theorem loopback_native_client_fin_host (host : AppVecTcpHost) (server client : LoopbackTcpRow)
    (extra : Option LoopbackTcpRow) (fields : LoopbackFinReady client)
    (rows : host.rows = loopbackTcpRowsOf server client extra)
    (clock : host.clock = 0#u64) (turn : host.turn = loopbackEchoClientTurn extra)
    (owed : host.owed_len = 0#usize) (deferred : host.deferred_mask = 0#u8)
    (serverWake : 0#u64 < server.incarnation.timers.wake) (serverQuiet : server.owes = false)
    (spareQuiet : ∀ spare, extra = some spare → 0#u64 < spare.incarnation.timers.wake ∧ spare.owes = false) :
    let chosen := loopbackFinPrepared host client 1#usize
    ∃ (sent : LoopbackTcpRow) (sequence acknowledgment : U32),
      seq.wire client.incarnation.send.next = ok sequence ∧
      seq.wire client.incarnation.recv.next = ok acknowledgment ∧
      sent.incarnation.send.fin = .Sent client.incarnation.send.next ∧ sent.owes = false ∧
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare vecTcpMemory host 0#u64 =
        ok (some { len := 20#usize, requested := loopbackHdr20IpSend, least := 0#usize }, chosen) ∧
      ∀ (out : Slice U8), out.length = 20 → ∃ out' : Slice U8,
        Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit vecTcpMemory chosen 0#u64 out =
          ok ({ chosen with
            rows := loopbackTcpRowsOf server sent extra
            turn := loopbackEchoClientTurn extra
            prepared := .Nothing }, out') ∧
        out'.length = 20 ∧ TcpSegmentRfc.tb out'.val = TcpProtoSpec.WireRoundTrip.encode
          (TcpSegmentRfc.netOf client.incarnation.ends.network)
          (TcpSegmentRfc.segOf (loopbackFinOutgoing client sequence acknowledgment) [] []) := by
  obtain ⟨sent, sequence, acknowledgment, seqWire, ackWire, fin, owns, _, prepare, emit⟩ :=
    loopback_native_client_fin_host_with_wake host server client extra fields rows clock turn owed deferred
      serverWake serverQuiet spareQuiet
  exact ⟨sent, sequence, acknowledgment, seqWire, ackWire, fin, owns, prepare, emit⟩

#print axioms loopback_native_client_fin_host_with_frame
#print axioms loopback_native_client_fin_host_operative
#print axioms loopback_native_client_fin_host_with_wake
#print axioms loopback_native_fin_candidate
#print axioms loopback_native_fin_offer
#print axioms loopback_native_client_fin_host

end StackGlue.Poll
