import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoDataInitial
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeAckTx
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangePureAckSent
import StackProofs.Top.Glue.PollPublicTcpLoopbackWaitKept

/-! # The exact pure ACK with six octets unread at the native TCP host boundary

It advertises the octets left to the row's right edge: 8186 after the first six. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpEffect TcpLayerTopInv

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

/-- The exact native receive and send readbacks needed to acknowledge six octets. -/
structure LoopbackTcpEchoAckFields (row : LoopbackTcpRow) (window : U16 := 8186#u16) : Prop where
  state : row.incarnation.state = .Established
  ackOwed : row.incarnation.ack_owed = true
  owes : row.owes = true
  past : row.incarnation.send.next ≠ row.incarnation.send.iss
  drained : row.incarnation.send.next = row.incarnation.send.una
  allAcked : row.incarnation.send.max = row.incarnation.send.una
  empty : row.send_buffer.len = 0#usize
  fin : row.incarnation.send.fin = .None
  keepAlive : row.incarnation.keep_alive_owed = .No
  resend : row.incarnation.resend = .No
  retry : row.flight.retry_end = 0#u64
  reset : row.reset = .None
  idle : row.incarnation.idle = .Off
  ackTimer : row.incarnation.timers.ack = seq.FAR
  persistTimer : row.incarnation.timers.persist = seq.FAR
  wake : row.incarnation.timers.wake = seq.FAR
  receiveShift : row.incarnation.agreed.receive_shift = 0#u8
  edge : row.incarnation.recv.edge.val = row.incarnation.recv.next.val + window.val
  near : 8192 < window.val + 6 + 1460 := by decide
  recvCap : LoopbackRing row.recv_buffer
  recvLen : row.recv_buffer.len = 6#usize
  sendMss : row.incarnation.agreed.send_mss = 1460#u64
  coldClear : row.incarnation.cold_mask &&& conn.COLD_TX = 0#u8
  stamps : row.incarnation.agreed.stamps = .Off
  network : row.incarnation.ends.network = .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address
  checksum : TxChecksumAndMtuOk row
  now : row.now = 0#u64

private def echoAckBuilt (row : LoopbackTcpRow) (window : U16) : output.Built :=
  { plan := ackPlan row, header := 20#usize, window }

/-- The native host marked prepared for an actual selected pure ACK. -/
def loopbackEchoAckPrepared (host : AppVecTcpHost) (row : LoopbackTcpRow) (slot : Usize) (window : U16 := 8186#u16) :
    AppVecTcpHost :=
  { host with prepared := .Row slot, built := echoAckBuilt row window }

private theorem plan_ack_row {window : U16} (host : AppVecTcpHost) (row : LoopbackTcpRow)
    (fields : LoopbackTcpEchoAckFields row window)
    (build : output.Conn.build bRef bMut eRef eMut row (ackPlan row) = ok (some (echoAckBuilt row window))) :
    plan_row bRef bMut eRef eMut row host.key host.micros host.built 0#u64 =
        ok (1#u8, row, echoAckBuilt row window) := by
  have syn : user.Conn.syn_unsent bRef bMut eRef eMut row = ok false := by
    unfold user.Conn.syn_unsent
    rw [fields.state]
    cases row.incarnation.isn <;> simp
  have plan := loopback_native_pure_ack_plan row fields.state fields.ackOwed fields.past
    fields.empty fields.fin fields.keepAlive fields.resend fields.retry
  have zero : ¬ (ackPlan row).text > 0#u64 := by change ¬ (0#u64 : U64) < 0#u64; decide
  have fresh : ¬ (ackPlan row).seq < row.incarnation.send.max := by
    have place : (ackPlan row).seq = row.incarnation.send.max := TcpEffect.emptySeqOf_idle fields.allAcked
    rw [place]; exact lt_irrefl _
  have sameTime : ¬ (0#u64 : U64) > row.now := by rw [fields.now]; exact lt_irrefl _
  rw [plan_row_eq, ite_eq_right sameTime, Std.bind_ok, syn, Std.bind_ok, ite_eq_right (by decide : ¬ false = true), Std.bind_ok,
    loopback_wait_kept fields.empty fields.drained fields.coldClear (.inr (TcpEffect.finUnsent_none _ fields.fin)), Std.bind_ok, plan, Std.bind_ok]
  dsimp only
  rw [ite_eq_right zero, ite_eq_right fresh, build, Std.bind_ok]

private theorem select_ack_row {window : U16} (host : AppVecTcpHost) (row : LoopbackTcpRow) (slot : Usize)
    (fields : LoopbackTcpEchoAckFields row window) (clock : host.clock = 0#u64)
    (lookup : host.rows.slice.val[slot.val]? = some row)
    (planned : plan_row bRef bMut eRef eMut row host.key host.micros host.built 0#u64 =
        ok (1#u8, row, echoAckBuilt row window)) :
    Tcp.offer vecTcpMemory host slot 0#u64 = ok (some 20#usize, loopbackEchoAckPrepared host row slot window) := by
  let put := fun next => alloc.vec.Vec.mk (host.rows.slice.set_opt slot next)
  have mutableRow : vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut host.rows slot =
      ok (some row, put) := (loopback_vec_row_mut host.rows slot).trans (congrArg (fun found => ok (found, put)) lookup)
  have restore : put (some row) = host.rows := loopback_restore_tcp_row host.rows slot row lookup
  have wakeInactive : TcpLayerTier1.offerWakeActive row = false := by
    simp [TcpLayerTier1.offerWakeActive, fields.wake, fields.state]
  have eta : ({ row with owes := true, reset := .None } : LoopbackTcpRow) = row := by
    rw [← fields.reset, ← fields.owes]
  have length : output.Built.length (echoAckBuilt row window) = ok 20#usize := by
    unfold output.Built.length
    have cast : UScalar.cast .Usize (0#u64 : U64) = 0#usize := UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; rfl)
    simp only [echoAckBuilt, ackPlan, lift, Std.bind_ok, cast]
    exact StackDifftest.usize_add_eq 20#usize 0#usize 20#usize rfl
  have planOnce : (1#u8 : U8) ≠ PLAN_AGAIN := by unfold PLAN_AGAIN; decide
  rw [Tcp.offer_eq, mutableRow, Std.bind_ok, Std.uncurry_apply_pair]
  dsimp only
  rw [wakeInactive]
  simp only [Bool.false_eq_true, ↓reduceIte, fields.owes, fields.reset, clock,
    show ¬ (0#u64 : U64) > 0#u64 by decide, Std.bind_ok, Std.uncurry_apply_pair]
  rw [eta, planned, Std.bind_ok, Std.uncurry_apply_pair]
  simp only [planOnce, ↓reduceIte, Std.bind_ok, Std.uncurry_apply_pair, bne_self_eq_false, Bool.false_eq_true]
  rw [length, Std.bind_ok, restore]
  unfold loopbackEchoAckPrepared
  rw [clock]

/-- Prepare and emit the exact reached row's 20-byte pure ACK with native
round-robin writeback. The same native selected row determines all wire bytes. -/
theorem loopback_echo_ack_host {window : U16} (host : AppVecTcpHost) (row : LoopbackTcpRow) (slot next : Usize)
    (fields : LoopbackTcpEchoAckFields row window) (clock : host.clock = 0#u64)
    (lookup : host.rows.slice.val[slot.val]? = some row) (increment : slot + 1#usize = ok next)
    (choose : Tcp.offer vecTcpMemory host slot 0#u64 = ok (some 20#usize, loopbackEchoAckPrepared host row slot window) →
      Tcp.choose_len vecTcpMemory host 0#u64 = ok (some 20#usize, loopbackEchoAckPrepared host row slot window)) :
    ∃ sequence acknowledgment,
      seq.wire row.incarnation.send.max = ok sequence ∧ seq.wire row.incarnation.recv.next = ok acknowledgment ∧
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare vecTcpMemory host 0#u64 =
        ok (some { len := 20#usize, requested := loopbackHdr20IpSend, least := 0#usize },
          loopbackEchoAckPrepared host row slot window) ∧
      ∀ (out : Slice U8), out.length = 20 → ∃ out' : Slice U8,
        let chosen := loopbackEchoAckPrepared host row slot window
        let rows := alloc.vec.Vec.mk (host.rows.slice.set_opt slot (some (loopbackPureAckSentRow row)))
        let turn := if next < rows.slice.len then next else 0#usize
        Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit vecTcpMemory chosen 0#u64 out =
          ok ({ chosen with rows := rows, reply_last := false, turn := turn, prepared := .Nothing }, out') ∧
        out'.length = 20 ∧ TcpSegmentRfc.tb out'.val = TcpProtoSpec.WireRoundTrip.encode
          (TcpSegmentRfc.netOf row.incarnation.ends.network)
          (TcpSegmentRfc.segOf (loopbackEchoAckOutgoing row sequence acknowledgment window) [] []) := by
  let chosen := loopbackEchoAckPrepared host row slot window
  have advertised := loopback_receive_window_field row arrive.ACK window 6#usize fields.recvCap fields.recvLen
    fields.edge fields.sendMss fields.receiveShift (by unfold arrive.ACK arrive.SYN; decide) (by decide) (by
      have near := fields.near
      change 8192 - 6 < window.val + 1460
      omega)
  have build := loopback_native_pure_ack_build row window advertised fields.coldClear fields.stamps
  have selected := select_ack_row host row slot fields clock lookup (plan_ack_row host row fields build)
  have request : send_of_with row.incarnation.ends.network 20#usize 0#u8 none = ok loopbackHdr20IpSend := by
    rw [fields.network]
    simpa [loopbackAckIpSend, loopbackSynIpSend, loopbackHdr20IpSend, PROTOCOL_eq] using loopback_send_of_with_ack
  have prepare := loopback_echo_host_prepare_request host chosen row slot 20#usize loopbackHdr20IpSend
    (choose selected) rfl lookup fields.coldClear request
  have sent := loopback_native_pure_ack_sent row (echoAckBuilt row window) 0#u64 rfl fields.drained fields.allAcked fields.past
    fields.empty fields.fin fields.keepAlive fields.resend fields.retry fields.reset fields.idle fields.ackTimer
    fields.persistTimer fields.receiveShift fields.edge
  obtain ⟨sequence, seqWire, _⟩ := TcpEffect.wire_exists row.incarnation.send.max
  obtain ⟨acknowledgment, ackWire, _⟩ := TcpEffect.wire_exists row.incarnation.recv.next
  refine ⟨sequence, acknowledgment, seqWire, ackWire, prepare, ?_⟩
  intro out outLen
  obtain ⟨built, out', _, _, _, builtRun, write, writtenLen, _, _, _, _, _, _, _,
    seq', ack', seqRun, ackRun, encoded⟩ := loopback_native_pure_ack_write_exact row window out advertised
      fields.coldClear fields.stamps fields.network fields.checksum fields.allAcked outLen
  have sameBuilt : built = echoAckBuilt row window := Option.some.inj (Library.ok_inj (builtRun.symm.trans build))
  rw [sameBuilt] at write
  rw [seqWire, Result.ok.injEq] at seqRun
  rw [ackWire, Result.ok.injEq] at ackRun
  subst seq'
  subst ack'
  exact ⟨out', loopback_echo_six_bytes_host_emit chosen row (loopbackPureAckSentRow row) slot next out out'
    clock rfl lookup fields.now write sent increment (.inl rfl), writtenLen, encoded⟩

#print axioms loopback_echo_ack_host

end StackGlue.Poll
