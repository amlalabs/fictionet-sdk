import TcpLayer.Lemmas.Flight.NoText
import StackProofs.Top.Glue.PollTcpUnsentEmpty
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangePureAck
import TcpLayer.Effect.Output.Sent
import TcpLayer.Effect.Arrive.Offered

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

private def ackBookkept (row : LoopbackTcpRow) : LoopbackTcpRow :=
  { row with incarnation := { row.incarnation with
      wait_v6 := 0#u128
      ack_owed := false
      last_ack_sent := row.incarnation.recv.next
      recv := { row.incarnation.recv with unacknowledged := 0#u8 } } }

/-- The entire native row after sending an ordinary ACK at the already
advertised receive edge, with no other transmission owed. -/
def loopbackPureAckSentRow (row : LoopbackTcpRow) : LoopbackTcpRow :=
  { TcpEffect.probesEnded (ackBookkept row) with owes := false }

/-- Exact native send bookkeeping for the same zero-length SND.MAX ACK
selected by the planner. The already advertised window edge, send and
receive sequence positions, timers, flight, and queues are preserved. -/
theorem loopback_native_pure_ack_sent_with_fin_state
    (row : LoopbackTcpRow) (built : output.Built) (now : U64)
    (planEq : built.plan = TcpEffect.ackPlan row)
    (drained : row.incarnation.send.next = row.incarnation.send.una)
    (allAcked : row.incarnation.send.max = row.incarnation.send.una)
    (past : row.incarnation.send.next ≠ row.incarnation.send.iss)
    (empty : row.send_buffer.len = 0#usize)
    (fin : TcpEffect.finUnsent row = false)
    (keepAlive : row.incarnation.keep_alive_owed = .No)
    (resend : row.incarnation.resend = .No)
    (retry : row.flight.retry_end = 0#u64)
    (reset : row.reset = .None)
    (idle : row.incarnation.idle = .Off)
    (ackTimer : row.incarnation.timers.ack = seq.FAR)
    (persistTimer : row.incarnation.timers.persist = seq.FAR)
    (receiveShift : row.incarnation.agreed.receive_shift = 0#u8)
    (edge : row.incarnation.recv.edge.val = row.incarnation.recv.next.val + built.window.val) :
    output.Conn.sent bRef bMut eRef eMut row built now = ok (loopbackPureAckSentRow row) := by
  let pos := row.incarnation.send.max
  have seqEq : built.plan.seq = pos := by
    rw [planEq]; exact TcpEffect.emptySeqOf_idle allAcked
  have textZero : built.plan.text = 0#u64 := by rw [planEq]
  have flags : built.plan.flags = arrive.ACK := by rw [planEq]
  have ackBit : (built.plan.flags &&& arrive.ACK) ≠ 0#u8 := by
    rw [flags, arrive.ACK_eq]; decide
  have noSynFin : TcpEffect.sentSynFin built.plan = 0#u8 := by
    unfold TcpEffect.sentSynFin
    rw [flags, arrive.ACK_eq, arrive.SYN_eq, arrive.FIN_eq]
    decide
  have textEnd : built.plan.seq + built.plan.text = ok pos := by
    rw [seqEq, textZero]
    obtain ⟨n, run, value⟩ := TableProofs.ok_of_spec
      (U64.add_spec (x := pos) (y := 0#u64) (by scalar_tac))
    have same : n = pos := UScalar.eq_of_val_eq (by simpa using value)
    simpa only [same] using run
  let cleared : LoopbackTcpRow := { row with incarnation.wait_v6 := 0#u128 }
  let advert := TcpEffect.sentPreOffered (TcpEffect.sentWithSend cleared built.plan pos row.flight)
  let window := core.convert.num.FromU64U16.from built.window
  have windowVal : window.val = built.window.val := core.convert.num.FromU64U16.from_val_eq _
  have shift : window <<< advert.incarnation.agreed.receive_shift = ok window := by
    change window <<< row.incarnation.agreed.receive_shift = ok window
    rw [receiveShift]
    obtain ⟨n, run, value, _⟩ := TableProofs.ok_of_spec
      (UScalar.ShiftLeft_spec window 0#u8 (UScalar.size .U64) (by decide) rfl)
    have same : n = window := UScalar.eq_of_val_eq (by
      have zero : (0#u8 : U8).val = 0 := rfl
      rw [value, zero, Nat.shiftLeft_zero]
      have size64 : UScalar.size .U64 = 2 ^ 64 := by simp only [UScalar.size, UScalarTy.numBits]
      rw [size64]
      exact Nat.mod_eq_of_lt window.hBounds)
    simpa only [same] using run
  have add : advert.incarnation.recv.next + window = ok row.incarnation.recv.edge := by
    change (row.incarnation.recv.next + window : Result U64) = ok row.incarnation.recv.edge
    obtain ⟨n, run, value⟩ := TableProofs.ok_of_spec
      (U64.add_spec (x := row.incarnation.recv.next) (y := window) (by
        rw [windowVal, ← edge]
        scalar_tac))
    have same : n = row.incarnation.recv.edge := UScalar.eq_of_val_eq
      (value.trans ((congrArg (row.incarnation.recv.next.val + ·) windowVal).trans edge.symm))
    simpa only [same] using run
  have unchanged : advert = ackBookkept row := by
    have nextEq : TcpEffect.sentNextSeq cleared built.plan pos = row.incarnation.send.next := by
      simp [TcpEffect.sentNextSeq, cleared, seqEq]
    have maxEq : TcpEffect.sentMaxSeq cleared pos = row.incarnation.send.max := by
      simp [TcpEffect.sentMaxSeq, cleared, pos]
    have clockEq : { row.incarnation.timers with ack := seq.FAR } = row.incarnation.timers := by
      rw [← ackTimer]
    dsimp only [advert, TcpEffect.sentPreOffered, cleared, ackBookkept]
    rw [nextEq, maxEq, clockEq]
  have offer : arrive.Conn.offered bRef bMut eRef eMut advert built.window = ok (ackBookkept row) := by
    have sameMax : seq.max64 advert.incarnation.recv.edge row.incarnation.recv.edge =
        ok row.incarnation.recv.edge := by
      change seq.max64 row.incarnation.recv.edge row.incarnation.recv.edge = _
      simp [seq.max64]
    have call := (TcpEffect.offered_effect bRef bMut eRef eMut advert built.window _).mpr
      (.offered shift add sameMax)
    simpa only [unchanged, ackBookkept] using call
  have noTimerChange :
      TcpEffect.sentAckTimerChanged (TcpEffect.sentWithSend cleared built.plan pos row.flight) false = false :=
    (TcpEffect.sentAckTimerChanged_eq_false _ false).mpr ⟨ackTimer, rfl⟩
  have noRetrans : TcpEffect.sentNeedsRetrans row (ackBookkept row) built.plan pos = false := by
    simp [TcpEffect.sentNeedsRetrans, textZero, seqEq]
  have unsent : conn.Conn.unsent bRef bMut eRef eMut (ackBookkept row) = ok 0#u64 :=
    tcp_unsent_empty _ _ _ _ empty
  have off : (ackBookkept row).incarnation.timers.persist = seq.FAR := persistTimer
  have still : TcpEffect.withPersist (ackBookkept row) seq.FAR = ackBookkept row := by rw [← off]
  have persist : TcpEffect.sentPersist (ackBookkept row) built.plan 0#u64 now false =
      (TcpEffect.probesEnded (ackBookkept row), false) := by
    rw [TcpEffect.sentPersist_of_done (show TcpEffect.finUnsent (ackBookkept row) = false from fin), still]
    simp [off]
  have clears : TcpEffect.sentClearsOwes (TcpEffect.probesEnded (ackBookkept row)) false = true := by
    have kept : TcpEffect.finUnsent (TcpEffect.probesEnded (ackBookkept row)) = false := fin
    rw [TcpEffect.sentClearsOwes, kept]
    simp [TcpEffect.probesEnded, ackBookkept, retry, resend, keepAlive, reset, past]
  have final : TcpEffect.sentFinalRow (TcpEffect.probesEnded (ackBookkept row)) false = loopbackPureAckSentRow row := by
    simp [TcpEffect.sentFinalRow, clears, loopbackPureAckSentRow]
  rw [← final, TcpEffect.sent_effect]
  refine .mk (.skip (by rw [seqEq]; exact fun repair => (lt_irrefl pos) repair.1))
    (.no_resend resend) (.off (by unfold alive.Conn.idle_on; rw [idle]))
    (.plain noSynFin textEnd)
    (.skip seqEq.symm) (by rw [← seqEq]; exact .no_text)
    (.of_newest _ _ _ _ (drained.trans allAcked.symm))
    (.ack ackBit (by rw [noSynFin, arrive.SYN_eq]; decide) offer)
    (by rw [noTimerChange]; exact .skip noRetrans)
    (.skip (Or.inl noSynFin)) ?_
  exact .mk unsent (by rw [persist]; exact .off rfl) (by rw [persist]; exact .unchanged rfl) (.no_unsent (by decide))

/-- Exact native send bookkeeping for the same zero-length SND.MAX ACK
selected by the planner. The already advertised window edge, send and
receive sequence positions, timers, flight, and queues are preserved. -/
theorem loopback_native_pure_ack_sent
    (row : LoopbackTcpRow) (built : output.Built) (now : U64)
    (planEq : built.plan = TcpEffect.ackPlan row)
    (drained : row.incarnation.send.next = row.incarnation.send.una)
    (allAcked : row.incarnation.send.max = row.incarnation.send.una)
    (past : row.incarnation.send.next ≠ row.incarnation.send.iss)
    (empty : row.send_buffer.len = 0#usize)
    (fin : row.incarnation.send.fin = .None)
    (keepAlive : row.incarnation.keep_alive_owed = .No)
    (resend : row.incarnation.resend = .No)
    (retry : row.flight.retry_end = 0#u64)
    (reset : row.reset = .None)
    (idle : row.incarnation.idle = .Off)
    (ackTimer : row.incarnation.timers.ack = seq.FAR)
    (persistTimer : row.incarnation.timers.persist = seq.FAR)
    (receiveShift : row.incarnation.agreed.receive_shift = 0#u8)
    (edge : row.incarnation.recv.edge.val = row.incarnation.recv.next.val + built.window.val) :
    output.Conn.sent bRef bMut eRef eMut row built now = ok (loopbackPureAckSentRow row) := by
  have noFin : TcpEffect.finUnsent row = false := by simp [TcpEffect.finUnsent, fin]
  exact loopback_native_pure_ack_sent_with_fin_state row built now planEq drained allAcked past empty noFin
    keepAlive resend retry reset idle ackTimer persistTimer receiveShift edge

/-- One native row-level execution from the selected pure ACK plan through
writing its bytes and recording that exact built segment as sent. -/
theorem loopback_native_pure_ack_write_and_sent
    (row : LoopbackTcpRow) (window : U16) (now : U64) (out : Slice U8)
    (state : row.incarnation.state = .Established)
    (ackOwed : row.incarnation.ack_owed = true)
    (past : row.incarnation.send.next ≠ row.incarnation.send.iss)
    (drained : row.incarnation.send.next = row.incarnation.send.una)
    (allAcked : row.incarnation.send.max = row.incarnation.send.una)
    (empty : row.send_buffer.len = 0#usize)
    (fin : row.incarnation.send.fin = .None)
    (keepAlive : row.incarnation.keep_alive_owed = .No)
    (resend : row.incarnation.resend = .No)
    (retry : row.flight.retry_end = 0#u64)
    (reset : row.reset = .None)
    (idle : row.incarnation.idle = .Off)
    (ackTimer : row.incarnation.timers.ack = seq.FAR)
    (persistTimer : row.incarnation.timers.persist = seq.FAR)
    (receiveShift : row.incarnation.agreed.receive_shift = 0#u8)
    (edge : row.incarnation.recv.edge.val = row.incarnation.recv.next.val + window.val)
    (windowField : output.Conn.window_field bRef bMut eRef eMut row arrive.ACK = ok window)
    (coldClear : (row.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8)
    (stamps : row.incarnation.agreed.stamps = .Off)
    (network : row.incarnation.ends.network = .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
    (checksum : TcpLayerTopInv.TxChecksumAndMtuOk row)
    (outLength : out.length = 20) :
    ∃ (built : output.Built) (written : Slice U8) (seg : TcpProtoSpec.Segment),
      output.Conn.plan bRef bMut eRef eMut row = ok (.Segment (TcpEffect.ackPlan row)) ∧
      built.plan = TcpEffect.ackPlan row ∧ built.header = 20#usize ∧ built.window = window ∧
      output.Conn.build bRef bMut eRef eMut row (TcpEffect.ackPlan row) = ok (some built) ∧
      output.Conn.write bRef bMut eRef eMut row built out = ok (true, written) ∧
      output.Conn.sent bRef bMut eRef eMut row built now = ok (loopbackPureAckSentRow row) ∧
      written.length = 20 ∧
      TcpProtoSpec.decode (TcpSegmentRfc.netOf row.incarnation.ends.network)
        (TcpSegmentRfc.tb written.val) = .ok seg ∧
      seg.header.seq = UInt32.ofNat row.incarnation.send.max.val ∧
      seg.header.ack = UInt32.ofNat row.incarnation.recv.next.val ∧
      seg.header.flags.ack = true ∧ seg.header.flags.syn = false ∧
      seg.header.flags.fin = false ∧ seg.data = [] := by
  obtain ⟨built, written, seg, planEq, header, build, write, length, decode, seq, ack, flags⟩ :=
    loopback_native_pure_ack_write row window out windowField coldClear stamps network checksum allAcked outLength
  have windowEq : built.window = window :=
    Result.ok_injective ((TcpEffect.build_window bRef bMut eRef eMut build).symm.trans windowField)
  have builtEdge : row.incarnation.recv.edge.val = row.incarnation.recv.next.val + built.window.val := by
    rw [windowEq]
    exact edge
  exact ⟨built, written, seg,
    loopback_native_pure_ack_plan row state ackOwed past empty fin keepAlive resend retry,
    planEq, header, windowEq, build, write,
    loopback_native_pure_ack_sent row built now planEq drained allAcked past empty fin keepAlive resend retry
      reset idle ackTimer persistTimer receiveShift builtEdge,
    length, decode, seq, ack, flags⟩

#print axioms loopback_native_pure_ack_sent_with_fin_state
#print axioms loopback_native_pure_ack_sent
#print axioms loopback_native_pure_ack_write_and_sent

end StackGlue.Poll
