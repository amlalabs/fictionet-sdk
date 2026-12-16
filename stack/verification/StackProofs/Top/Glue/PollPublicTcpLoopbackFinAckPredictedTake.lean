import StackProofs.Top.Glue.PollPublicTcpLoopbackFinAckQuietReadback
import TcpLayer.Lemmas.Calls.TakePredictedStateAckBadSum
import TcpLayer.Effect.Tcp.TakePredicted

/-! # Native state-ACK prediction for the actual empty loopback FIN acknowledgment -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpEffect
open TcpLayerTopHandshakeDiscardedHelpers

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst
private abbrev tcpRows := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- Conditions read by the actual state-ACK branch at the zero fixture instant. -/
structure LoopbackFinAckPredictionReads (row : LoopbackTcpRow) : Prop where
  idle : row.incarnation.idle = .Off
  early : row.early.len = 0#usize
  keepAlive : row.incarnation.last_keep_alive = seq.FAR
  sendWindow : 0#u64 < row.incarnation.send.window
  wake : 0#u64 < row.incarnation.timers.wake
  noFar : row.incarnation.tw_at_far = false
  stamps : row.incarnation.agreed.stamps = .Off
  shift : row.incarnation.agreed.send_shift = 0#u8
  now : row.now = 0#u64

/-- The native predicted ACK accepts the exact first FIN's acknowledgment,
advances all one byte of sequence flight and writes the FinWait2 client. -/
theorem loopback_native_predict_client_fin_ack_with_quiet
    (host : AppVecTcpHost) (row : LoopbackTcpRow) (slot : Usize)
    (put : Option LoopbackTcpRow → alloc.vec.Vec LoopbackTcpRow)
    (selected : tcpRows.row_mut host.rows slot = ok (some row, put))
    (clientPort serverPort : U16)
    (ends : row.incarnation.ends =
      { network := loopbackFinalAckNet, local_port := clientPort, remote_port := serverPort })
    (state : row.incarnation.state = .FinWait1) (ready : LoopbackFinAdvancingAckReady row)
    (reads : LoopbackFinAckPredictionReads row) (empty : row.send_buffer.len = 0#usize)
    (bytes : Slice U8) (pos ack : U32)
    (wire : LoopbackFinalAckWireFields bytes clientPort serverPort pos ack 8185#u16)
    (seqWire : seq.wire row.incarnation.recv.next = ok pos)
    (seqLift : seq.lift_seq row.incarnation.recv.next pos = ok row.incarnation.recv.next)
    (ackLift : seq.lift_seq row.incarnation.send.una ack = ok row.incarnation.send.max) :
    ∃ after : LoopbackTcpRow,
      after.incarnation.state = .FinWait2 ∧ after.incarnation.send.una = row.incarnation.send.max ∧
      after.incarnation.send.next = row.incarnation.send.max ∧ after.incarnation.send.fin = row.incarnation.send.fin ∧
      after.send_buffer.len = 0#usize ∧
      (LoopbackFinQuietAckInput row → LoopbackFinWaitTwoAckReadback row after) ∧
      let out : LoopbackTcpRow := { after with owes := true }
      Tcp.take_predicted_state_ack vecTcpMemory host slot bytes 0#u64 =
        ok (some (.Row slot), { host with rows := put (some out), reports_owed := host.reports_owed || out.reports.pending }) := by
  let net := loopbackFinalAckNet
  have size := wire.size
  obtain ⟨pc, pseudo, pcBound⟩ := loopback_v4_pseudo_const
  obtain ⟨w0, h0, h0v, _⟩ := be32_mod bytes 0#usize 0 rfl (by omega)
  obtain ⟨w1, h1, _, h1m⟩ := be32_mod bytes 4#usize 4 rfl (by omega)
  obtain ⟨w2, h2, _, h2m⟩ := be32_mod bytes 8#usize 8 rfl (by omega)
  obtain ⟨w3, h3, _, h3m⟩ := be32_mod bytes 12#usize 12 rfl (by omega)
  obtain ⟨w4, h4, _, h4m⟩ := be32_mod bytes 16#usize 16 rfl (by omega)
  obtain rfl := Result.ok_injective (h0.symm.trans wire.ports)
  have seqM := Result.ok_injective (h1.symm.trans wire.sequence)
  have ackM := Result.ok_injective (h2.symm.trans wire.acknowledgment)
  have flagM := Result.ok_injective (h3.symm.trans wire.flagsWindow)
  have sumM := Result.ok_injective (h4.symm.trans wire.sum)
  rw [seqM] at h1m
  rw [ackM] at h2m
  rw [flagM] at h3m
  rw [sumM] at h4m
  have hi1 : wire.src16Word.val = wire.dstSrcWord.val >>> (16#i32 : I32).toNat := by
    obtain ⟨q, hq, hqVal, _⟩ := Library.ok_of_spec
      (UScalar.ShiftRight_IScalar_spec wire.dstSrcWord 16#i32 (by decide) (by decide))
    rw [← Result.ok_injective (hq.symm.trans wire.sourceShift)]
    exact hqVal
  obtain ⟨sumOne, base, sumOneRun, baseRun, baseVal⟩ :=
    TcpLayerTopHandshakeDiscardedHelpers.ends_sum_spec pc clientPort serverPort (by omega)
  have baseWire : base.val = pc.val + (UScalar.cast .U16 (wire.dstSrcWord &&& 65535#u32)).val +
      (UScalar.cast .U16 wire.src16Word).val := by
    rw [wire.destination, wire.source]
    exact baseVal
  obtain ⟨i20, i22, i24, i26, i28, hdrTotal, sumHdr, h20, h22, h24, h26, h28, hTotal, hSumHdr,
      holdsHdr⟩ :=
    predicted_hdr_total_spec net bytes pc base wire.dstSrcWord wire.src16Word
      pos ack wire.offsetFlagsWindowWord wire.checksumWord 0#u64 20#usize
      (by omega) (by omega) pseudo (by omega) baseWire h0v hi1 h1m h2m h3m h4m
      (by decide) (by
        change (0 : Nat) % 65535 =
          (Wire.words16 ((bytes.val.drop 20).take (20 - 20))).sum % 65535
        simp [Wire.words16]) (by rw [size]; decide) (Or.inl rfl)
  have whole : bytes.val.take (20#usize : Usize).val = bytes.val :=
    List.take_of_length_le (by change bytes.length ≤ 20; omega)
  rw [whole] at holdsHdr
  obtain ⟨v, hv, _⟩ := Library.ok_of_spec (CodecMeaning.value_spec sumHdr)
  have valid : v = 0#u16 :=
    (holds_value_iff_checksumOk net bytes (by omega) (by rw [size]; decide) sumHdr v holdsHdr hv).mpr
      wire.checksum
  have lenEq : bytes.len = 20#usize := UScalar.eq_of_val_eq (by rw [Slice.len_val, size]; rfl)
  have nativePseudo : fictionet_proto_tcp.segment.pseudo_const row.incarnation.ends.network = ok pc := by
    rw [ends]
    exact pseudo
  have nativeSumOne : pc + core.convert.num.FromU64U16.from row.incarnation.ends.local_port = ok sumOne := by
    rw [ends]
    exact sumOneRun
  have nativeBase : sumOne + core.convert.num.FromU64U16.from row.incarnation.ends.remote_port = ok base := by
    rw [ends]
    exact baseRun
  have short : ¬ (20#usize : Usize) < fictionet_proto_tcp.segment.FIXED_LEN := by
    unfold fictionet_proto_tcp.segment.FIXED_LEN
    decide
  have noWake : seq.reached row.incarnation.timers.wake 0#u64 = ok false :=
    TcpLayerTier1.reached_false (fun h => Nat.not_le_of_lt reads.wake h.1)
  have flagMask : arrive.ACK &&& ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
      arrive.ECE) ||| arrive.CWR) ||| arrive.ACK) = arrive.ACK := by
    rw [arrive.ACK_eq, arrive.SYN_eq, arrive.RST_eq, arrive.FIN_eq, arrive.URG_eq, arrive.ECE_eq, arrive.CWR_eq]
    decide
  have forward : row.incarnation.send.una < row.incarnation.send.max := by
    change row.incarnation.send.una.val < row.incarnation.send.max.val
    rw [ready.unitFlight]
    omega
  have notIss : row.incarnation.send.una ≠ row.incarnation.send.iss := by
    intro eq
    have past := ready.pastIss
    rw [eq] at past
    exact Nat.lt_irrefl _ past
  have offeredValue : (8185#u64).val = wire.seg.window.val * 2 ^ row.incarnation.agreed.send_shift.val := by
    rw [wire.segWindow, reads.shift]
    decide
  have offeredRun : core.convert.num.FromU64U16.from (8185#u16 : U16) <<< row.incarnation.agreed.send_shift =
      ok 8185#u64 := by
    rw [reads.shift]
    change ((8185#u64 : U64) <<< (0#u8 : U8)) = _
    obtain ⟨word, call, val, _⟩ := Library.ok_of_spec (U64.ShiftLeft_spec 8185#u64 0#u8 (by decide))
    have same : word = 8185#u64 := UScalar.eq_of_val_eq (val.trans (by change (8185 : Nat) % U64.size = 8185; rw [U64.size, U64.numBits]; decide))
    rwa [same] at call
  have seqRun : seq.lift_seq row.incarnation.recv.next wire.seg.seq = ok row.incarnation.recv.next := by
    rw [wire.segSequence]
    exact seqLift
  obtain ⟨z, y, step, after, advance, window, moved, outcome, _⟩ :=
    loopback_native_predicted_fin_ack_steps row wire.seg ready empty seqRun 8185#u64 offeredValue
  obtain ⟨go, nowState, una, next, fin, afterEmpty, agreed⟩ := outcome state
  subst step
  have afterStamps : after.incarnation.agreed.stamps = .Off := by rw [agreed]; exact reads.stamps
  have selectedAgain : tcpRows.row_mut host.rows slot = ok (some row, put) := selected
  let out : LoopbackTcpRow := { after with owes := true }
  have readback (before : LoopbackFinQuietAckInput row) : LoopbackFinWaitTwoAckReadback row after := by
    obtain ⟨exactZ, exactY, exactAfter, runZ, runY, runAfter, fields⟩ :=
      loopback_native_first_fin_ack_quiet row wire.seg state ready before empty seqRun offeredValue
    have sameZ := Result.ok_injective (runZ.symm.trans advance)
    subst exactZ
    have sameY := Result.ok_injective (runY.symm.trans window)
    subst exactY
    have sameAfter := (Prod.mk.inj (Result.ok_injective (runAfter.symm.trans moved))).2
    exact sameAfter ▸ fields
  refine ⟨after, nowState, una, next, fin, afterEmpty, readback, ?_⟩
  have blockLen : (5#usize : Usize) * 4#usize = ok 20#usize := loopback_echo_header_size
  rw [lenEq] at h20
  rw [TcpEffect.Tcp.take_predicted_state_ack_eq]
  simp only [short, ↓reduceIte, wire.sequence, wire.acknowledgment, wire.flagsWindow, wire.offsetShift,
    wire.flagsShift, wire.offset, wire.flags, wire.window, wire.sum, lift, Std.bind_ok, blockLen,
    selectedAgain, Std.uncurry_apply_pair, state, reads.idle, noWake, flagMask, seqWire, reads.early, reads.keepAlive,
    reads.sendWindow, reads.noFar, lenEq, not_false_eq_true, Bool.true_and, Bool.and_true,
    show ¬ (5#usize : Usize) = 8#usize by decide, show (8185#u16 : U16) > 0#u16 by decide,
    reads.stamps, Bool.true_or, le_refl, decide_true, ackLift, forward, nativePseudo, nativeSumOne, nativeBase,
    h20, h22, h24, h26, h28, hTotal, hSumHdr, hv, valid, bne_self_eq_false, Bool.false_eq_true]
  rw [reads.now, ite_eq_right (by decide : ¬ ((0#u64 : U64) > 0#u64))]
  simp only [notIss, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, offeredRun]
  have maximum : (if (8185#u64 : U64) > row.incarnation.send.max_window then ok 8185#u64
        else ok row.incarnation.send.max_window) =
      ok (if (8185#u64 : U64) > row.incarnation.send.max_window then 8185#u64
        else row.incarnation.send.max_window) := by split <;> rfl
  rw [maximum, Std.bind_ok]
  let actualInput : LoopbackTcpRow := { row with
    incarnation.state := .FinWait1
    incarnation.idle := .Off
    incarnation.agreed.stamps := .Off
    incarnation.tw_at_far := false
    incarnation.last_keep_alive := seq.FAR
    now := 0#u64
    incarnation.has_rx_ack_window := true
    incarnation.last_rx_ack_window := 8185#u16
    incarnation.send.max_window := if (8185#u64 : U64) > row.incarnation.send.max_window then 8185#u64
      else row.incarnation.send.max_window }
  have sameInput : actualInput = loopbackPredictedFinAckInput row wire.seg 8185#u64 := by
    unfold actualInput loopbackPredictedFinAckInput
    rw [← state, ← reads.idle, ← reads.stamps, ← reads.noFar, ← reads.keepAlive, ← reads.now, wire.segWindow]
  have adv : arrive.Conn.advance_una bRef bMut eRef eMut actualInput row.incarnation.send.max none =
      ok z := by rw [sameInput, ← wire.segStamps]; exact advance
  erw [adv, Std.bind_ok, window, Std.bind_ok, moved, Std.bind_ok, Std.uncurry_apply_pair]
  simp only [afterStamps, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
  have etaOff : ({ after with incarnation.agreed.stamps := .Off } : LoopbackTcpRow) = after := by
    rw [← afterStamps]
  erw [etaOff]
  have unsent : conn.Conn.unsent bRef bMut eRef eMut after = ok 0#u64 := by
    have zero : UScalar.cast .U64 (0#usize : Usize) = 0#u64 := UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; rfl)
    rw [conn.Conn.unsent_eq, afterEmpty, zero, next, una]
    simp only [TcpEffect.sub0_eq, lift, Std.bind_ok]
    congr 1
    apply UScalar.eq_of_val_eq
    simp [Library.u64_saturating_sub_val]
  rw [unsent, Std.bind_ok, fin, ready.fin, Std.bind_ok, Std.uncurry_apply_pair]
  cases hr : after.incarnation.resend <;> cases hk : after.incarnation.keep_alive_owed <;>
    cases after.reports.pending <;> simp <;>
    erw [← fin.trans ready.fin, ← afterStamps, ← hr, ← hk]

theorem loopback_native_predict_client_fin_ack
    (host : AppVecTcpHost) (row : LoopbackTcpRow) (slot : Usize)
    (put : Option LoopbackTcpRow → alloc.vec.Vec LoopbackTcpRow)
    (selected : tcpRows.row_mut host.rows slot = ok (some row, put))
    (clientPort serverPort : U16)
    (ends : row.incarnation.ends =
      { network := loopbackFinalAckNet, local_port := clientPort, remote_port := serverPort })
    (state : row.incarnation.state = .FinWait1) (ready : LoopbackFinAdvancingAckReady row)
    (reads : LoopbackFinAckPredictionReads row) (empty : row.send_buffer.len = 0#usize)
    (bytes : Slice U8) (pos ack : U32)
    (wire : LoopbackFinalAckWireFields bytes clientPort serverPort pos ack 8185#u16)
    (seqWire : seq.wire row.incarnation.recv.next = ok pos)
    (seqLift : seq.lift_seq row.incarnation.recv.next pos = ok row.incarnation.recv.next)
    (ackLift : seq.lift_seq row.incarnation.send.una ack = ok row.incarnation.send.max) :
    ∃ after : LoopbackTcpRow,
      after.incarnation.state = .FinWait2 ∧ after.incarnation.send.una = row.incarnation.send.max ∧
      after.incarnation.send.next = row.incarnation.send.max ∧ after.incarnation.send.fin = row.incarnation.send.fin ∧
      after.send_buffer.len = 0#usize ∧
      let out : LoopbackTcpRow := { after with owes := true }
      Tcp.take_predicted_state_ack vecTcpMemory host slot bytes 0#u64 =
        ok (some (.Row slot), { host with rows := put (some out), reports_owed := host.reports_owed || out.reports.pending }) := by
  obtain ⟨after, stateAfter, una, next, fin, length, _, run⟩ :=
    loopback_native_predict_client_fin_ack_with_quiet host row slot put selected clientPort serverPort ends
      state ready reads empty bytes pos ack wire seqWire seqLift ackLift
  exact ⟨after, stateAfter, una, next, fin, length, run⟩

#print axioms loopback_native_predict_client_fin_ack_with_quiet
#print axioms loopback_native_predict_client_fin_ack

end StackGlue.Poll
