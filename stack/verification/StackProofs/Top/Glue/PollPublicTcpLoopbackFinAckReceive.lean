import StackProofs.Top.Glue.PollPublicTcpLoopbackFinAdvancingAck
import TcpLayer.Lemmas.Data.General.Predicted.Spec
import TcpLayer.Effect.Arrive.ArriveOpenGeneralWith
import TcpLayer.Effect.Alive.Heard

/-! # The first pure FIN ACK executes the native general receive tail -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpEffect TcpLayerTopInv TcpLayerTopCloseArriveAckSyncSpec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

private theorem pure_fin_ack_flags (seg : arrive.Seg) (flags : seg.flags = arrive.ACK) :
    arrive.has seg.flags arrive.RST = ok false ∧ arrive.has seg.flags arrive.SYN = ok false ∧
    arrive.has seg.flags arrive.ACK = ok true ∧ arrive.has seg.flags arrive.URG = ok false ∧
    arrive.has seg.flags arrive.CWR = ok false ∧ arrive.has seg.flags arrive.FIN = ok false := by
  simp only [TcpLayerHas.has_eq, flags, arrive.ACK_eq, arrive.RST_eq,
    arrive.SYN_eq, arrive.URG_eq, arrive.CWR_eq, arrive.FIN_eq]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem fin_ack_unsent_zero (row : LoopbackTcpRow) (empty : row.send_buffer.len = 0#usize)
    (drained : row.incarnation.send.next = row.incarnation.send.una) :
    conn.Conn.unsent bRef bMut eRef eMut row = ok 0#u64 := by
  have zero : UScalar.cast .U64 (0#usize : Usize) = 0#u64 :=
    UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; rfl)
  rw [conn.Conn.unsent_eq, empty, zero, drained]
  simp only [TcpEffect.sub0_eq, lift, Std.bind_ok]
  congr 1
  apply UScalar.eq_of_val_eq
  simp [Library.u64_saturating_sub_val]

/-- The native ACK tail preserves the FIN-WAIT-2 receive state and flags a
sent FIN as owed. The scheduler will subsequently check whether it can send. -/
def loopbackFinAckHeardRow (afterAck : LoopbackTcpRow) : LoopbackTcpRow :=
  { afterAck with incarnation.last_keep_alive := seq.FAR }

def loopbackFinAckReceivedRow (afterAck : LoopbackTcpRow) : LoopbackTcpRow :=
  { loopbackFinAckHeardRow afterAck with owes := true }

theorem loopback_native_fin_ack_receive_row
    (row : LoopbackTcpRow) (seg : arrive.Seg) (bytes : Slice U8)
    (ready : LoopbackFinAdvancingAckReady row)
    (state : row.incarnation.state = .FinWait1)
    (idle : row.incarnation.idle = .Off)
    (stamps : row.incarnation.agreed.stamps = .Off)
    (sendEmpty : row.send_buffer.len = 0#usize)
    (sequence : seq.lift_seq row.incarnation.recv.next seg.seq = ok row.incarnation.recv.next)
    (acknowledgment : seq.lift_seq row.incarnation.send.una seg.ack = ok row.incarnation.send.max)
    (flags : seg.flags = arrive.ACK) (empty : seg.text = 0#usize) :
    ∃ afterAck,
      arrive.Conn.arrive_open_general_with bRef bMut eRef eMut row seg bytes
        (Array.repeat 4#usize { left := 0#u32, right := 0#u32 }) 0#u8 false =
          ok (.None, loopbackFinAckReceivedRow afterAck) ∧
      AckInRange bRef bMut eRef eMut (bufLaw vecTcpStorageLaws) (runsLaw vecTcpStorageLaws)
        row afterAck seg row.incarnation.send.max .Go ∧
      afterAck.incarnation.state = .FinWait2 ∧
      afterAck.incarnation.send.una = row.incarnation.send.max ∧
      afterAck.incarnation.send.next = row.incarnation.send.max ∧
      afterAck.incarnation.send.fin = row.incarnation.send.fin ∧ afterAck.send_buffer.len = 0#usize := by
  obtain ⟨step, after, ackStage, frame, una, next, moved, _⟩ :=
    loopback_native_fin_advancing_ack row seg ready acknowledgment
  obtain ⟨go, nowState, finKept⟩ := moved state
  subst step
  have advanced : row.incarnation.send.una.val < row.incarnation.send.max.val := by
    rw [ready.unitFlight]
    omega
  have inside : row.incarnation.send.una.val - row.incarnation.send.max_window.val ≤
      row.incarnation.send.max.val := Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_lt advanced)
  have issBound : row.incarnation.send.iss.val < seq.LIMIT.val :=
    Nat.lt_of_lt_of_le (Nat.lt_trans ready.pastIss advanced) ready.maxBound
  have unaBound : row.incarnation.send.una.val < seq.LIMIT.val :=
    Nat.lt_of_lt_of_le advanced ready.maxBound
  have transmitInRange := accept_ack_sync_detail_spec bRef bMut eRef eMut
    (bufLaw vecTcpStorageLaws) (runsLaw vecTcpStorageLaws)
  obtain ⟨step', other, rawRun, _, _, _, _, _, windowAndText, _⟩ := transmitInRange row seg
    (Array.repeat 4#usize { left := 0#u32, right := 0#u32 }) 0#u8 row.incarnation.send.max
    ⟨inside, Nat.le_refl _⟩ (Or.inr (Or.inl state)) ready.coldMask ready.sendRing ready.flight ready.sacked
    ready.issSpace issBound
    (Nat.le_of_lt ready.pastIss) (Nat.le_of_lt advanced) ready.maxBound
    unaBound ready.recvBound ready.shift ready.congestion ready.rttConfig
    ready.rttBound (by rw [ready.unitFlight, Nat.add_sub_cancel_left]; rcases System.Platform.numBits_eq with bits | bits
                       <;> simp [UScalarTy.numBits, bits])
  have inAck : AckInside row row.incarnation.send.max := .of_una_le (Nat.le_of_lt advanced) (Nat.le_refl _)
  have raw : arrive.Conn.accept_ack bRef bMut eRef eMut row seg
      (Array.repeat 4#usize { left := 0#u32, right := 0#u32 }) 0#u8 row.incarnation.send.max =
        ok (.Go, after) := by
    have noSyn : row.incarnation.state ≠ .SynReceived := by rw [state]; intro h; cases h
    rw [TcpEffect.arrive_ack_with_accept_eq bRef bMut eRef eMut row seg _ _ _ acknowledgment inAck
      (fun h => noSyn h.1)] at ackStage
    have notIss : row.incarnation.send.una ≠ row.incarnation.send.iss := by
      intro same
      have h := ready.pastIss
      rw [same] at h
      exact Nat.lt_irrefl _ h
    have isSyn : isSynReceived row = false := by unfold isSynReceived; rw [state]
    simpa only [isSyn, notIss, decide_false, Bool.or_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Std.bind_ok] using ackStage
  have same := Library.ok_inj (rawRun.symm.trans raw)
  have sameRow : other = after := congrArg Prod.snd same
  subst other
  have length : after.send_buffer.len = 0#usize := by
    apply UScalar.eq_of_val_eq
    rw [(windowAndText.2.2.1 advanced).1, sendEmpty]
    change 0 - _ = 0
    exact Nat.zero_sub _
  have recvKept : after.incarnation.recv = row.incarnation.recv := frame.recv_kept
  have agreedKept : after.incarnation.agreed = row.incarnation.agreed := frame.agreed_kept
  let heard := loopbackFinAckHeardRow after
  have heardRun : alive.Conn.heard bRef bMut eRef eMut after after.now = ok heard :=
    TcpLayerHeard.heard_off_eq bRef bMut eRef eMut after after.now (frame.idle_kept.trans idle)
  obtain ⟨noRst, noSyn, ackFlag, noUrg, noCwr, noFin⟩ := pure_fin_ack_flags seg flags
  have noCwrMark : GoMark bRef bMut eRef eMut heard false true false heard := by
    have h : GoMark bRef bMut eRef eMut heard false true false
        { heard with incarnation.ecn := ecnCleared heard false } := .unmarked (Or.inl rfl)
    rwa [ecnCleared_no_cwr] at h
  have heardPos : seq.lift_seq heard.incarnation.recv.next seg.seq = ok heard.incarnation.recv.next := by
    change seq.lift_seq after.incarnation.recv.next seg.seq = ok after.incarnation.recv.next
    rw [recvKept]
    exact sequence
  have noText : ¬ (0#usize : Usize) < seg.text := by rw [empty]; exact lt_irrefl _
  have nativeText := TcpLayerTopDataGeneralPredictedSpec.arrive_text_empty_eq bRef bMut eRef eMut
    heard seg bytes (Or.inr (Or.inr nowState)) noSyn noFin noUrg heardPos noText
  have limit : ¬ seq.LIMIT ≤ heard.incarnation.recv.next := by
    change ¬ seq.LIMIT ≤ after.incarnation.recv.next
    rw [recvKept]
    exact Nat.not_le_of_lt ready.recvBound
  rw [ite_eq_right limit] at nativeText
  have unsent := fin_ack_unsent_zero heard length (next.trans una.symm)
  have stillOwed : moreOwed heard 0#u64 = true := by
    have stored : heard.incarnation.send.fin = .Sent row.incarnation.send.una := finKept.trans ready.fin
    simp [moreOwed, finPending, stored]
  have owes : GoOwes bRef bMut eRef eMut (answerOutside true 0#u64 heard) (loopbackFinAckReceivedRow after) := by
    have notClosed : heard.incarnation.state ≠ .Closed := by
      change after.incarnation.state ≠ .Closed
      rw [nowState]
      intro h
      cases h
    have run := GoOwes.live (iR := bRef) (iM := bMut) (eR := eRef) (eM := eMut) notClosed unsent
    rwa [stillOwed] at run
  have heardStamps : heard.incarnation.agreed.stamps = .Off := by
    change after.incarnation.agreed.stamps = .Off
    rw [agreedKept]
    exact stamps
  have tail : GoTail bRef bMut eRef eMut after seg bytes false true 0#u64 (loopbackFinAckReceivedRow after) :=
    .run heardRun (.kept (Or.inr heardStamps)) noCwr noCwrMark nativeText owes
  have recvWindow : conn.Conn.receive_window bRef bMut eRef eMut row =
      ok (core.num.U64.saturating_sub row.incarnation.recv.edge row.incarnation.recv.next) := by
    rw [conn.Conn.receive_window_eq, TcpEffect.sub0_eq]
  have accepted : arrive.acceptable row.incarnation.recv.next
      (core.num.U64.saturating_sub row.incarnation.recv.edge row.incarnation.recv.next) seg.seq 0#u64 = ok true := by
    rw [TcpEffect.acceptable_eq, sequence]
    simp only [Std.bind_ok]
    have sub : core.num.U64.saturating_sub row.incarnation.recv.next row.incarnation.recv.next = 0#u64 :=
      UScalar.eq_of_val_eq (by rw [Library.u64_saturating_sub_val, Nat.sub_self]; rfl)
    have anyWindow : (0#u64 : U64) ≤ core.num.U64.saturating_sub row.incarnation.recv.edge row.incarnation.recv.next :=
      Nat.zero_le _
    simp only [sub, ite_true, le_refl, decide_true, anyWindow, Bool.true_and]
  have segLen : arrive.segment_length seg = ok 0#u64 := by
    have small : seg.text.val < 4294967296 := by rw [empty]; decide
    obtain ⟨n, len, val⟩ := TcpLayerAcceptable.ok_of_spec (TcpLayerArrive.segment_length_spec seg small)
    have same : n = 0#u64 := UScalar.eq_of_val_eq (by rw [val, flags, empty, arrive.ACK_eq]; rfl)
    rwa [same] at len
  have noPaws : arrive.Conn.paws_rejects bRef bMut eRef eMut row seg = ok false := by
    obtain ⟨b, run, facts⟩ := TcpLayerTopHandshakeSynRecvSpecs.paws_rejects_spec bRef bMut eRef eMut row seg
    cases b with
    | false => exact run
    | true =>
      have hc := ((facts.mp rfl).2.1)
      rw [stamps] at hc
      cases hc
  have sentSynAck : user.Conn.syn_ack_unsent bRef bMut eRef eMut row = ok false := by
    rw [TcpEffect.syn_ack_unsent_eq]
    simp [TcpEffect.synAckUnsent, state]
  let reads : OpenReads := ⟨false, 0#u64, false,
    core.num.U64.saturating_sub row.incarnation.recv.edge row.incarnation.recv.next,
    true, row.incarnation.recv.next, false, true, false⟩
  have checks : OpenChecks bRef bMut eRef eMut row seg reads :=
    ⟨noRst, sentSynAck, segLen, noPaws, recvWindow, accepted, sequence, noSyn, ackFlag, noUrg⟩
  have call := (arrive_open_general_with_effect bRef bMut eRef eMut row seg bytes
    (Array.repeat 4#usize { left := 0#u32, right := 0#u32 }) 0#u8 false .None (loopbackFinAckReceivedRow after)).2
    (.go checks rfl rfl rfl rfl ackStage tail)
  exact ⟨after, call, frame, nowState, una, next, finKept, length⟩

#print axioms loopback_native_fin_ack_receive_row

end StackGlue.Poll
