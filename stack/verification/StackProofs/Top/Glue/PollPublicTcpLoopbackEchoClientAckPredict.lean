import TcpLayer.Top.Answers.NothingToSend
import TcpLayer.Lemmas.Data.General.Go.Host.Rto.AdvancingAckSentBefore
import TcpLayer.Lemmas.Arrive.AdvanceUnaHotFields
import TcpLayer.Lemmas.Arrive.AdvanceUnaDrained
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoClientAckFields
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeFinalAckWire
import TcpLayer.Lemmas.Arrive.UnaStepReceiveStorage
import TcpLayer.Lemmas.Data.General.Predicted.Rxw.Keeps
import TcpLayer.Effect.Arrive.TakeWindow
import TcpLayer.Effect.Arrive.AdvanceUna
import TcpLayer.Effect.Tcp.TakePredicted
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Arrive.RecordWindow
import StackProofs.Top.Glue.PollTcpUnsentEmpty
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Top.CallForm.AdvanceUnaInnerHotResend
import StackProofs.Top.Glue.PollPublicTcpLoopbackSendOpen

/-! # Native predicted pure ACK on the reached client row -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv
open TcpLayerTopHandshakeDiscardedHelpers

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst
private abbrev tcpRows := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- The ACK six octets past SND.UNA lifts to that position. -/
theorem loopback_echo_lift_six (una next : U64) (ack : U32)
    (low : una.val < 2 ^ 62) (step : next.val = una.val + 6) (ackWire : seq.wire next = ok ack) :
    seq.lift_seq una ack = ok next := by
  obtain ⟨p, run, val⟩ := Library.ok_of_spec (TcpLayerAcceptable.lift_seq_spec una ack low)
  rw [run]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [val]
  have ackVal := TcpEffect.wire_val ackWire
  unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
  rw [ackVal, step]
  have d : ((una.val + 6) % 4294967296 + 4294967296 - una.val % 4294967296) % 4294967296 = 6 := by
    omega
  rw [d]
  simp

/-- `take_window` after an ACK of six octets that offers six octets less than
SND.WND was takes that window on both native branches, moves at most the window
line, and keeps the row's owed flag. Nothing is left to send, so no timer starts. -/
theorem loopback_echo_take_window_less_six (x : LoopbackTcpRow) (position una ack before after : U64)
    (window : x.incarnation.send.window = before) (less : before.val = after.val + 6) (positive : 0 < after.val)
    (step : ack.val = una.val + 6) (some_ : x.incarnation.send.taken ≠ 0#u64)
    (room : ack.val + after.val ≤ x.incarnation.send.edge.val)
    (text : x.send_buffer.len = 0#usize) (fin : x.incarnation.send.fin = .None) :
    ∃ wl1 wl2 taken : U64,
      arrive.Conn.take_window bRef bMut eRef eMut x position una ack after =
        ok { x with incarnation := { x.incarnation with
          send := { x.incarnation.send with window := after, wl1 := wl1, wl2 := wl2, taken := taken } } } ∧
      taken ≠ 0#u64 := by
  have opens : after ≠ 0#u64 := by
    intro zero
    rw [zero] at positive
    exact absurd positive (by decide)
  have diff : ack - una = ok 6#u64 := by
    obtain ⟨n, hn, hv⟩ := Library.ok_of_spec (U64.sub_spec (x := ack) (y := una) (by omega))
    rw [hn]; congr 1; apply UScalar.eq_of_val_eq; have h := hv; change n.val = 6; omega
  have shrink : seq.sub0 x.incarnation.send.window 6#u64 = ok after := by
    rw [TcpEffect.sub0_eq, window]
    congr 1
    apply UScalar.eq_of_val_eq
    rw [Library.u64_saturating_sub_val]
    change before.val - 6 = after.val
    omega
  have idle : TcpLayerAnswers.FinSent x := .of_none fin
  by_cases newer : TcpEffect.updateWindowNewer x position ack = true
  · refine ⟨position, ack, after, ?_, opens⟩
    have upd := loopback_update_window_inside bRef bMut eRef eMut x position ack after room
    simp only [newer, ↓reduceIte] at upd
    have notWider : ¬ after > x.incarnation.send.window := by
      rw [window]
      intro wider
      change before.val < after.val at wider
      omega
    simp only [notWider, ↓reduceIte] at upd
    rw [TcpEffect.take_window_effect]
    refine ⟨.matched upd rfl rfl, Eq.symm (TcpLayerAnswers.no_wait_taken ?_ ?_ ?_)⟩
    exacts [fun _ => opens, text, idle]
  · refine ⟨x.incarnation.send.wl1, x.incarnation.send.wl2, x.incarnation.send.taken, ?_, some_⟩
    have upd := loopback_update_window_inside bRef bMut eRef eMut x position ack after room
    simp only [newer, Bool.false_eq_true, ↓reduceIte] at upd
    have stale : x.incarnation.send.wl1 ≠ position ∨ x.incarnation.send.wl2 ≠ ack := by
      by_contra both
      simp only [not_or, not_not, ne_eq] at both
      apply newer
      rw [TcpEffect.updateWindowNewer_iff, both.1, both.2]
      left; exact ⟨rfl, by omega⟩
    rw [TcpEffect.take_window_effect]
    refine ⟨.shrunk_nonzero upd stale diff shrink opens, Eq.symm (TcpLayerAnswers.no_wait_taken ?_ ?_ ?_)⟩
    exacts [fun _ => opens, text, idle]

/-- `take_window` after an ACK of six octets on a row whose send window is
8192 leaves SND.WND at 8186. -/
theorem loopback_echo_take_window_six (x : LoopbackTcpRow) (position una ack : U64)
    (window : x.incarnation.send.window = 8192#u64) (step : ack.val = una.val + 6)
    (some_ : x.incarnation.send.taken ≠ 0#u64)
    (room : ack.val + (8186#u64 : U64).val ≤ x.incarnation.send.edge.val)
    (text : x.send_buffer.len = 0#usize) (fin : x.incarnation.send.fin = .None) :
    ∃ wl1 wl2 taken : U64,
      arrive.Conn.take_window bRef bMut eRef eMut x position una ack 8186#u64 =
        ok { x with incarnation := { x.incarnation with
          send := { x.incarnation.send with window := 8186#u64, wl1 := wl1, wl2 := wl2, taken := taken } } } ∧
      taken ≠ 0#u64 :=
  loopback_echo_take_window_less_six x position una ack 8192#u64 8186#u64 window (by decide) (by decide) step some_ room
    text fin

/-- The row `advance_una` receives on the predicted pure-ACK branch: the
segment's window recorded, the window maximum raised to it. -/
def loopbackClientAckInput (pre : LoopbackTcpRow) (offered : U16 := 8186#u16) (window : U64 := 8186#u64) :
    LoopbackTcpRow :=
  { pre with incarnation := { pre.incarnation with
      has_rx_ack_window := true
      last_rx_ack_window := offered
      send := { pre.incarnation.send with
        max_window := if window > pre.incarnation.send.max_window then window
          else pre.incarnation.send.max_window } } }

theorem loopback_echo_ack_cold_mask {before after : U64} (row : LoopbackTcpRow) (ack wl1 wl2 taken : U64)
    (stamps : row.incarnation.agreed.stamps = .Off) (window : row.incarnation.send.window = before)
    (cold : ColdMaskSound row) (had : (before == 0#u64) = false := by decide)
    (has : (after == 0#u64) = false := by decide) :
    ColdMaskSound { row with incarnation := { row.incarnation with
      ack_owed := false, resend := .No, keep_alive_owed := .No,
      agreed := { row.incarnation.agreed with stamps := .Off },
      send := { row.incarnation.send with una := ack, next := ack, window := after, wl1, wl2, taken } } } := by
  let finished : LoopbackTcpRow := { row with incarnation := { row.incarnation with
    ack_owed := false, resend := .No, keep_alive_owed := .No,
    agreed := { row.incarnation.agreed with stamps := .Off },
    send := { row.incarnation.send with una := ack, next := ack, window := after, wl1, wl2, taken } } }
  change ColdMaskSound finished
  have tx : coldTx finished = coldTx row := by
    unfold coldTx conn.Conn.tos conn.Conn.hop_limit conn.Conn.ecn conn.Conn.agreed
      conn.Conn.send_cold conn.Conn.congestion conn.Conn.state conn.Conn.send
    dsimp only [finished]
    rw [stamps, window, had, has]
  have rx : coldRx finished = coldRx row := rfl
  exact ⟨fun active => cold.1 (tx ▸ active), fun active => cold.2 (rx ▸ active)⟩

theorem loopback_echo_client_predict_ack_with_reply_fields
    {localPort remotePort : U16} {sendSeq endSeq recvNext : U64} (pre : LoopbackTcpRow)
    (cf : LoopbackEchoClientAckRowFields pre localPort remotePort sendSeq endSeq recvNext)
    (host : AppVecTcpHost) (at_ : Usize) (put : Option LoopbackTcpRow → alloc.vec.Vec LoopbackTcpRow)
    (selected : tcpRows.row_mut host.rows at_ = ok (some pre, put))
    (bytes : Slice U8) (pos ack : U32)
    (wire : LoopbackFinalAckWireFields bytes localPort remotePort pos ack 8186#u16)
    (posWire : seq.wire recvNext = ok pos) (ackWire : seq.wire endSeq = ok ack) :
    ∃ acked : LoopbackTcpRow,
      Tcp.take_predicted vecTcpMemory host at_ bytes pos ack wire.offsetFlagsWindowWord
          wire.checksumWord 5#usize 20#usize arrive.ACK 8186#u16 0#u64 =
        ok (some (.Row at_), { host with rows := put (some acked) }) ∧
      LoopbackEchoReceiveRowFieldsAt acked localPort remotePort endSeq recvNext 8186#u16 ∧
      acked.incarnation.send.next = endSeq ∧ acked.send_buffer.len = 0#usize ∧
      acked.incarnation.ack_owed = false ∧ acked.incarnation.resend = .No ∧
      acked.owes = false ∧ 0#u64 < acked.incarnation.timers.wake ∧
      (LoopbackEchoClientReplyBeforeAck pre → LoopbackEchoClientReplyAfterAck acked) := by
  let net : fictionet_proto_tcp.segment.Network :=
    .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address
  have size := wire.size
  obtain ⟨pc, pseudo, pcBound⟩ := loopback_v4_pseudo_const
  obtain ⟨pc', pseudo', txSum⟩ := cf.txBaseSum
  rw [cf.ends] at pseudo'
  have pcEq : pc' = pc := Result.ok_injective (pseudo'.symm.trans pseudo)
  rw [pcEq] at txSum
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
  have txVal : pre.incarnation.tx_base_sum.val = pc.val +
      (UScalar.cast .U16 (wire.dstSrcWord &&& 65535#u32)).val + (UScalar.cast .U16 wire.src16Word).val := by
    rw [txSum, wire.destination, wire.source]
  obtain ⟨i20, i22, i24, i26, i28, hdrTotal, sumHdr, h20, h22, h24, h26, h28, hTotal, hSumHdr,
      holdsHdr⟩ :=
    predicted_hdr_total_spec net bytes pc pre.incarnation.tx_base_sum wire.dstSrcWord wire.src16Word
      pos ack wire.offsetFlagsWindowWord wire.checksumWord 0#u64 20#usize
      (by omega) (by omega) pseudo (by omega) txVal h0v hi1 h1m h2m h3m h4m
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
  have maxLen : pre.incarnation.tx_max_len = 65515#usize := by
    have run := cf.txMaxLen
    rw [cf.ends] at run
    have concrete : fictionet_proto_tcp.segment.max_segment_len net = ok 65515#usize := by
      unfold net fictionet_proto_tcp.segment.max_segment_len; rfl
    exact (Result.ok_injective (run.symm.trans concrete))
  have notReached : seq.reached pre.incarnation.timers.wake 0#u64 = ok false := by
    have later := cf.wakeLater
    rw [TcpLayerTier1.reached_eq_le_lt]
    have notLe : ¬ pre.incarnation.timers.wake ≤ 0#u64 := by
      intro le; change pre.incarnation.timers.wake.val ≤ 0 at le
      change 0 < pre.incarnation.timers.wake.val at later; omega
    simp [notLe]
  have notLater : ¬ (0#u64 : U64) > pre.now := by rw [cf.now]; decide
  have gLen : (20#usize : Usize) ≤ pre.incarnation.tx_max_len := by rw [maxLen]; decide
  have gKeep : pre.incarnation.last_keep_alive = seq.FAR := cf.keepAliveFar
  have gWin : pre.incarnation.send.window > 0#u64 := by rw [cf.sendWindow.1]; decide
  rw [lenEq] at h20
  rw [TcpEffect.Tcp.take_predicted_eq, selected, Std.bind_ok]
  simp only [Std.uncurry_apply_pair, cf.state, cf.sendFin, cf.idle, Std.bind_ok, cf.recvNextEq,
    posWire, notReached, lenEq, gLen, cf.earlyLen, gKeep, gWin, cf.stampsOff,
    decide_true, decide_false, Bool.true_and, Bool.and_true, Bool.not_false, ↓reduceIte,
    show ¬ (5#usize : Usize) = 8#usize by decide,
    show (8186#u16 : U16) > 0#u16 by decide]
  simp only [Bool.false_eq_true, not_false_eq_true, decide_true, ↓reduceIte, lift, Std.bind_ok,
    h20, h22, h24, h26, h28, hTotal, hSumHdr, hv, valid, le_refl, bne_self_eq_false, Bool.and_true,
    Bool.true_and, notLater]
  have text0 : ((20#usize : Usize) - 20#usize : Result Usize) = ok 0#usize := by
    obtain ⟨n, hn, hv⟩ := Library.ok_of_spec (Usize.sub_spec (x := 20#usize) (y := 20#usize) (by decide))
    rw [hn]; congr 1; apply UScalar.eq_of_val_eq; have h := hv; change n.val = 0; omega
  have unaLow : pre.incarnation.send.una.val < 2 ^ 62 := by
    rw [cf.sendUna]; have := cf.endVal; have := cf.endLimit; rw [seq.LIMIT_val] at *; omega
  have liftEq : seq.lift_seq pre.incarnation.send.una ack = ok endSeq :=
    loopback_echo_lift_six _ _ _ unaLow (by rw [cf.sendUna, cf.endVal]) ackWire
  have advances : pre.incarnation.send.una < endSeq := by
    change pre.incarnation.send.una.val < endSeq.val; rw [cf.sendUna, cf.endVal]; omega
  have withinMax : endSeq ≤ pre.incarnation.send.max := by rw [cf.sendMax]
  have advertised : (core.convert.num.FromU64U16.from 8186#u16 <<< pre.incarnation.agreed.send_shift) =
      ok 8186#u64 := by
    rw [cf.sendShift]
    obtain ⟨n, shift, val⟩ := Library.ok_of_spec
      (U64.ShiftLeft_spec (core.convert.num.FromU64U16.from 8186#u16) 0#u8 (by decide))
    rw [shift]
    congr 1
    apply UScalar.eq_of_val_eq
    rw [val.1]
    change (8186 : Nat) <<< 0 % U64.size = 8186
    rw [Nat.shiftLeft_zero, Nat.mod_eq_of_lt (by scalar_tac)]
  simp only [text0, show ¬ (0#usize : Usize) > 0#usize by decide, ↓reduceIte, Std.bind_ok, liftEq,
    advances, withinMax, decide_true, Bool.true_and, Bool.and_true, hSumHdr, hv, valid, bne_self_eq_false,
    Bool.false_eq_true, notLater, lift, advertised, TcpLayerTopDataTakePredictedRow.ite_ok]
  -- the native advance of SND.UNA by six
  let c : LoopbackTcpRow := { loopbackClientAckInput pre with recovery_exit := none }
  have issHi : c.incarnation.send.iss.val < seq.LIMIT.val := by
    have := cf.issBelow; have := cf.endVal; have := cf.endLimit
    change pre.incarnation.send.iss.val < seq.LIMIT.val; omega
  have unaGe : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val := by
    have := cf.issBelow; change pre.incarnation.send.iss.val ≤ pre.incarnation.send.una.val
    rw [cf.sendUna]; omega
  have unaLt : c.incarnation.send.una.val < endSeq.val := by
    change pre.incarnation.send.una.val < endSeq.val; rw [cf.sendUna, cf.endVal]; omega
  have ackLe : endSeq.val ≤ c.incarnation.send.max.val := by
    change endSeq.val ≤ pre.incarnation.send.max.val; rw [cf.sendMax]
  have maxLim : c.incarnation.send.max.val ≤ seq.LIMIT.val := by
    change pre.incarnation.send.max.val ≤ seq.LIMIT.val; rw [cf.sendMax]; exact cf.endLimit
  have room : min endSeq.val
      (match c.incarnation.send.fin with
        | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
      max c.incarnation.send.una.val (c.incarnation.send.iss.val + 1) = 6 := by
    change min endSeq.val
      (match pre.incarnation.send.fin with
        | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
      max pre.incarnation.send.una.val (pre.incarnation.send.iss.val + 1) = 6
    have below := cf.issBelow
    have lim := cf.endLimit
    have ev := cf.endVal
    rw [seq.LIMIT_val] at lim
    have far : seq.FAR.val = 18446744073709551615 := by unfold seq.FAR; rfl
    rw [cf.sendFin, cf.sendUna]
    simp only [far]
    rw [Nat.min_eq_left (by omega), Nat.max_eq_left (by omega)]
    omega
  have usizeRoom := (congrArg (fun n : Nat => n < 2 ^ UScalarTy.Usize.numBits) room).mpr
    (by scalar_tac)
  obtain ⟨adv, advInner, advState, advFlight, advAckOwed, _, _, advIdle, advKeepOwed, _, _, advCold, _, _,
      advNow, _, _, _, advEnds, advTxBase, advTxMax, advAgreed, advAckT, advTwT, advPersistT, advIdleT,
      advWake, advIss, advUna, advNext, advMax, advWindow, _, advLine, _, advFin, advRing, advCapacity, advLen, _, advRecv,
      advCongestion, advRtt, advConfig, _, _, _, _, _, advReset, _, _, _, _, _, _, _, advGeneration, advSettings, _, _,
      _, _, _, _, advReports, _, advEcn, _, _, _, _, advFar, _, advSacked, _⟩ :=
    TcpLayerTopCloseArriveUnaSpec.advance_una_inner_total_spec bRef bMut eRef eMut
      (bufLaw vecTcpStorageLaws) (runsLaw vecTcpStorageLaws) c endSeq none false
      cf.cold cf.sendRing cf.flight cf.sacked cf.issCycle issHi unaGe unaLt ackLe maxLim
      cf.congestion cf.rttConfig cf.rtt
      usizeRoom
  have advRun : arrive.Conn.advance_una bRef bMut eRef eMut (loopbackClientAckInput pre) endSeq none =
      ok adv := by
    rw [TcpEffect.advance_una_eq]; exact advInner
  have advAt : ∀ X : LoopbackTcpRow, X = loopbackClientAckInput pre →
      arrive.Conn.advance_una bRef bMut eRef eMut X endSeq none = ok adv := fun X h => h ▸ advRun
  have advWin : adv.incarnation.send.window = 8192#u64 := advWindow.trans cf.sendWindow.1
  have advSame : adv.incarnation.send.taken = pre.incarnation.send.taken ∧
      adv.incarnation.send.edge = pre.incarnation.send.edge := advLine.2
  have left : endSeq.val + (8186#u64 : U64).val ≤ pre.incarnation.send.una.val + pre.incarnation.send.window.val := by
    rw [cf.sendUna, cf.sendWindow.1, cf.endVal]
    change sendSeq.val + 6 + 8186 ≤ sendSeq.val + 8192
    omega
  have advStamps : adv.incarnation.agreed.stamps = .Off := by rw [advAgreed]; exact cf.stampsOff
  have advResend : adv.incarnation.resend = .No := by
    rw [TcpLayerTop.advance_una_inner_hot_resend bRef bMut eRef eMut advInner cf.coldHot
      (by change pre.incarnation.congestion.recovery ≠ .Fast; rw [cf.congNone]; decide)]
    split
    · rfl
    · exact cf.resend
  have advKeep : adv.incarnation.keep_alive_owed = .No := advKeepOwed.trans cf.keepAliveOwed
  have advAck : adv.incarnation.ack_owed = false := advAckOwed.trans cf.ackOwed
  have advNextEq : adv.incarnation.send.next = endSeq := by
    rw [advNext]; change (if pre.incarnation.send.next < endSeq then endSeq else pre.incarnation.send.next) = endSeq
    rw [cf.sendNext]; simp
  have advLenZero : adv.send_buffer.len = 0#usize := by
    apply UScalar.eq_of_val_eq
    have l := advLen
    have r := room
    change adv.send_buffer.len.val = pre.send_buffer.len.val - (min endSeq.val
      (match pre.incarnation.send.fin with
        | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
      max pre.incarnation.send.una.val (pre.incarnation.send.iss.val + 1)) at l
    change (min endSeq.val
      (match pre.incarnation.send.fin with
        | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
      max pre.incarnation.send.una.val (pre.incarnation.send.iss.val + 1)) = 6 at r
    rw [r, cf.sendBufLen] at l
    rw [l]; rfl
  obtain ⟨wl1, wl2, taken, tw, takenSome⟩ := loopback_echo_take_window_six adv adv.incarnation.recv.next
    pre.incarnation.send.una endSeq advWin (by rw [cf.sendUna]; exact cf.endVal)
    (by rw [advSame.1]; exact cf.sendWindow.2.1)
    (by rw [advSame.2]; exact Nat.le_trans left cf.sendWindow.2.2)
    advLenZero (advFin.trans cf.sendFin)
  have issNe : ¬ endSeq = adv.incarnation.send.iss := by
    intro h
    have := cf.issBelow; have := cf.endVal
    have hv := congrArg UScalar.val h
    rw [advIss] at hv
    change endSeq.val = pre.incarnation.send.iss.val at hv
    omega
  rw [advAt _ ?lit, Std.bind_ok, tw, Std.bind_ok]
  simp only [advStamps, tcp_unsent_empty, advNextEq, advUna, advLenZero, advResend, advKeep, advAck,
    Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
    Bool.false_or, Bool.or_false, decide_false, issNe]
  simp only [show ¬ (0#u64 : U64) > 0#u64 by decide, decide_false,
    not_true_eq_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  -- the frames the total spec leaves out
  have storage := TcpLayerArrive.una_step_receive_storage bRef bMut eRef eMut c wire.seg endSeq true
    (fun _ => false) false false adv (by simp only [↓reduceIte, wire.segStamps]; exact advInner)
  have keepAlive := TcpLayerTopDataGeneralPredictedRxw.advance_una_keeps_keep_alive bRef bMut eRef eMut
    _ _ _ _ advRun
  have control : adv.owes = false ∧ adv.flight = pre.flight := by
    obtain ⟨_, pending, _, _, acknowledged, owes⟩ := advFlight.updates
    have idleRetry : flight.Flight.acknowledge eRef eMut c.flight endSeq = ok (false, c.flight) := by
      change flight.Flight.acknowledge eRef eMut pre.flight endSeq = ok (false, pre.flight)
      unfold flight.Flight.acknowledge flight.Flight.has_retry
      simp only [cf.noPathRetry, bne_self_eq_false, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
    rw [idleRetry] at acknowledged
    have same := Prod.mk.inj (Library.ok_inj acknowledged)
    cases same.1
    exact ⟨owes.trans cf.owes, same.2.symm⟩
  have far : adv.incarnation.timers.retransmit = seq.FAR := by
    obtain ⟨row, rowRun, _, _, _, retransmit, _⟩ :=
      TcpLayerTopCloseArriveUnaSpec.advance_una_inner_keeps_recovery_point bRef bMut eRef eMut
        (bufLaw vecTcpStorageLaws) (runsLaw vecTcpStorageLaws) c endSeq none false
        cf.cold cf.sendRing cf.flight cf.sacked cf.issCycle issHi unaGe unaLt ackLe maxLim
        cf.congestion cf.rttConfig cf.rtt usizeRoom
    have same := Result.ok_injective (advInner.symm.trans rowRun)
    rw [same]
    exact retransmit (by change endSeq = pre.incarnation.send.max; rw [cf.sendMax]) cf.timerHold
  have wake : adv.incarnation.timers.wake = seq.FAR ∨
      adv.incarnation.timers = pre.incarnation.timers := by
    rcases advWake with wake | same
    · left
      have a : adv.incarnation.timers.ack = seq.FAR := advAckT.trans cf.ackTimer
      have t : adv.incarnation.timers.time_wait = seq.FAR := advTwT.trans cf.timeWaitTimer
      have q : adv.incarnation.timers.persist = seq.FAR := advPersistT.trans cf.persistTimer
      have i : adv.incarnation.timers.idle = seq.FAR := advIdleT.trans cf.idleTimer
      rw [far, a, t, q, i, Nat.min_self, Nat.min_self, Nat.min_self, Nat.min_self] at wake
      exact UScalar.eq_of_val_eq wake
    · exact Or.inr same
  have advWakeLater : 0#u64 < adv.incarnation.timers.wake := by
    rcases wake with farWake | same
    · rw [farWake, show seq.FAR = 18446744073709551615#u64 by unfold seq.FAR; rfl]
      decide
    · rw [same]
      exact cf.wakeLater
  have reply (before : LoopbackEchoClientReplyBeforeAck pre) :
      let finished := { adv with incarnation := { adv.incarnation with
        ack_owed := false, resend := .No, keep_alive_owed := .No,
        agreed := { adv.incarnation.agreed with stamps := .Off },
        send := { adv.incarnation.send with una := endSeq, next := endSeq, window := 8186#u64, wl1, wl2, taken } } }
      LoopbackEchoClientReplyAfterAck finished := by
    have wakeFar : adv.incarnation.timers.wake = seq.FAR := by
      rcases wake with known | same
      · exact known
      · exfalso
        apply before.retransmitActive
        rw [← same]
        exact far
    have kept := (TcpEffect.advance_una_inner_hot_fields bRef bMut eRef eMut advInner cf.coldHot
      (by change pre.incarnation.congestion.recovery ≠ .Fast; rw [cf.congNone]; decide)).1
    obtain ⟨ownerRow, ownerRun, _, owner⟩ :=
      TcpLayerTopCloseArriveUnaSpec.advance_una_inner_host_frame bRef bMut eRef eMut
        (bufLaw vecTcpStorageLaws) (runsLaw vecTcpStorageLaws) c endSeq none false
        cf.cold cf.sendRing cf.flight cf.sacked cf.issCycle issHi unaGe unaLt ackLe maxLim
        cf.congestion cf.rttConfig cf.rtt usizeRoom
    have ownerEq := Result.ok_injective (advInner.symm.trans ownerRun)
    let finished := { adv with incarnation := { adv.incarnation with
      ack_owed := false, resend := .No, keep_alive_owed := .No,
      agreed := { adv.incarnation.agreed with stamps := .Off },
      send := { adv.incarnation.send with una := endSeq, next := endSeq, window := 8186#u64, wl1, wl2, taken } } }
    change LoopbackEchoClientReplyAfterAck finished
    have sackLen : adv.sacked.len = 0#usize := by
      have bounds := TcpLayerSackInv.runsInv_to_sliceRunsOk advSacked
      have max : c.incarnation.send.max.val = endSeq.val := congrArg UScalar.val cf.sendMax
      rw [max] at bounds
      apply UScalar.eq_of_val_eq
      by_contra nonzero
      obtain ⟨_, _, _⟩ := bounds.bounds 0 (Nat.pos_of_ne_zero nonzero)
      omega
    have noFast : c.incarnation.congestion.recovery ≠ .Fast := by
      change pre.incarnation.congestion.recovery ≠ .Fast
      rw [cf.congNone]
      decide
    have cold : ColdMaskSound finished := loopback_echo_ack_cold_mask adv endSeq wl1 wl2 taken advStamps advWin advCold
    have range : 1000 ≤ adv.incarnation.rtt.rto.val ∧ adv.incarnation.rtt.rto.val ≤ 60000 := by
      obtain ⟨observed, observedRun, _, _, _, _, sample, _⟩ :=
        TcpLayerTopCloseArriveUnaSpec.advance_una_inner_retransmit_karn bRef bMut eRef eMut
          (bufLaw vecTcpStorageLaws) (runsLaw vecTcpStorageLaws) c endSeq none false
          cf.cold cf.sendRing cf.flight cf.sacked cf.issCycle issHi unaGe unaLt ackLe maxLim
          cf.congestion cf.rttConfig cf.rtt usizeRoom
      have same := Result.ok_injective (advInner.symm.trans observedRun)
      have pastSyn : c.incarnation.send.iss.val < c.incarnation.send.una.val := by
        change pre.incarnation.send.iss.val < pre.incarnation.send.una.val
        rw [cf.sendUna]
        exact cf.issBelow
      have actual := sample pastSyn
      rw [← wire.segStamps] at actual
      have config : c.incarnation.rtt_config =
          { granularity := 1#u64, initial_rto := 1000#u64,
            minimum := 1000#u64, maximum := some 60000#u64 } := by
        change pre.incarnation.rtt_config = _
        rw [before.rttConfig]
        unfold fictionet_core.rtt.TcpConfig.DEFAULT
        rfl
      have sampled := TcpLayerTopDataGeneralGoHost.rto_range_of_ack_observation (sg := wire.seg)
        (row := observed) actual config before.rtoFloor before.rtoCap
      rw [same]
      exact sampled
    have recovery : adv.incarnation.congestion.recovery = .None :=
      TcpEffect.advance_una_inner_hot_recovery_none bRef bMut eRef eMut (row := c) advInner cf.coldHot noFast
    have firstData : c.incarnation.send.una.val ≤ c.incarnation.send.iss.val + 1 := by
      change pre.incarnation.send.una.val ≤ pre.incarnation.send.iss.val + 1
      exact before.first
    have beyond : c.incarnation.send.iss.val + 1 < endSeq.val := by
      change pre.incarnation.send.iss.val + 1 < endSeq.val
      have below := cf.issBelow
      have length := cf.endVal
      omega
    have capped : c.incarnation.congestion.cwnd.val ≤ 1073725440 := by
      change pre.incarnation.congestion.cwnd.val ≤ _
      exact before.cwndCap
    have grown := (TcpEffect.advance_una_inner_hot_fields bRef bMut eRef eMut (row := c) advInner cf.coldHot noFast).2 capped
    change pre.incarnation.congestion.cwnd.val ≤ _ at grown
    have again : LoopbackEchoClientAgainFields adv := {
      generation := advGeneration.trans before.generation
      initialClear := TcpEffect.advance_una_inner_hot_iw_cleared bRef bMut eRef eMut (row := c) advInner cf.coldHot
        noFast firstData beyond
      cwnd := Nat.le_trans (Nat.le_trans (by decide) before.cwndFloor) grown
      sendStart := TcpEffect.advance_una_inner_hot_drained_start bRef bMut eRef eMut (row := c) advInner cf.coldHot
        noFast advLenZero
      sendCapacity := advCapacity.trans before.sendCapacity
      ackDelay := by rw [advSettings]; exact cf.ackDelayZero
      timerHold := by rw [advEcn]; exact cf.timerHold
      rttConfig := advConfig.trans before.rttConfig
      rtoRange := range }
    refine {
      past := issNe
      drained := rfl
      empty := advLenZero
      keepAlive := rfl
      resend := rfl
      retry := by change adv.flight.retry_end = _; rw [control.2]; exact cf.noPathRetry
      reset := advReset.trans before.reset
      ackTimer := advAckT.trans cf.ackTimer
      persistTimer := advPersistT.trans cf.persistTimer
      wake := wakeFar
      receiveShift := by change adv.incarnation.agreed.receive_shift = _; rw [advAgreed]; exact before.receiveShift
      sendMss := by change adv.incarnation.agreed.send_mss = _; rw [advAgreed]; exact before.sendMss
      coldTxClear := ?_
      coldRxClear := ?_
      owned := by change adv.orphaned = false; rw [ownerEq, owner]; exact before.owned
      noReports := by change adv.reports.pending = false; rw [advReports]; exact before.noReports
      drainedMax := advMax.trans cf.sendMax
      seqBound := by
        change endSeq.val + 1 ≤ U64.max
        have bound := cf.endLimit
        rw [seq.LIMIT_val] at bound
        rw [U64.max_eq]
        omega
      pastIss := by
        change adv.incarnation.send.iss.val < endSeq.val
        rw [advIss]
        have below := cf.issBelow
        have length := cf.endVal
        omega
      planHot := ?_
      retransmit := far
      timeWait := advTwT.trans cf.timeWaitTimer
      idleTimer := advIdleT.trans cf.idleTimer
      rtoPositive := ?_
      finFields := {
        cold := cold
        sendRing := advRing
        emptyFlight := by change ∀ iss una top text, FlightWf _ adv.flight iss una top text
                          rw [control.2]; exact before.emptyFlight
        sackedEmpty := sackLen
        issCycle := by change seq.CYCLE.val ≤ adv.incarnation.send.iss.val; rw [advIss]; exact cf.issCycle
        congestion := advCongestion
        recovery := recovery
        rttConfigValid := by change (RttProofs.config adv.incarnation.rtt_config).Valid
                             rw [advConfig]; exact cf.rttConfig
        rtt := advRtt
        earlyLen := (congrArg assemble.Runs.len storage.2).trans cf.earlyLen
        lastKeepAlive := keepAlive.trans cf.keepAliveFar
        twAtFar := advFar.trans before.twAtFar
        sendWindow := ⟨rfl, cf.sendWindow.2.acked advSame.2 takenSome left⟩
        sendShift := by change adv.incarnation.agreed.send_shift = _; rw [advAgreed]; exact cf.sendShift
        recvFin := by change adv.incarnation.recv.fin = false; rw [advRecv]; exact before.recvFin
        agreedEcn := by change adv.incarnation.agreed.ecn = .Off; rw [advAgreed]; exact before.agreedEcn
        again := ⟨again.generation, again.initialClear, again.cwnd, again.sendStart, again.sendCapacity, again.ackDelay, again.timerHold,
          again.rttConfig, again.rtoRange⟩ } }
    · apply UScalar.eq_of_val_eq
      change (adv.incarnation.cold_mask &&& conn.COLD_TX).val = _
      rw [UScalar.val_and]
      have clear := congrArg UScalar.val before.coldTxClear
      rw [UScalar.val_and] at clear
      exact (kept conn.COLD_TX.val (by rw [conn.COLD_TX_val, conn.COLD_IW_val]; decide)).trans clear
    · apply UScalar.eq_of_val_eq
      change (adv.incarnation.cold_mask &&& conn.COLD_RX).val = _
      rw [UScalar.val_and]
      have clear := congrArg UScalar.val cf.coldHot
      rw [UScalar.val_and, UScalar.val_or, conn.COLD_RX_val, conn.COLD_LIMITED_val] at clear
      change pre.incarnation.cold_mask.val &&& 18 = 0 at clear
      have rx : pre.incarnation.cold_mask.val &&& conn.COLD_RX.val = 0 := by
        rw [conn.COLD_RX_val]
        have slice : pre.incarnation.cold_mask.val &&& 18 &&& 2 =
            pre.incarnation.cold_mask.val &&& 2 := by
          rw [Nat.and_assoc, show (18 : Nat) &&& 2 = 2 by decide]
        rw [← slice, clear, Nat.zero_and]
      exact (kept conn.COLD_RX.val (by rw [conn.COLD_RX_val, conn.COLD_IW_val]; decide)).trans rx
    · change adv.incarnation.cold_mask.val &&& 17 = 0
      rw [kept 17 (by rw [conn.COLD_IW_val]; decide)]
      change pre.incarnation.cold_mask.val &&& (1 ||| 16) = 0
      rw [Nat.and_or_distrib_left]
      have tx := congrArg UScalar.val before.coldTxClear
      rw [UScalar.val_and, conn.COLD_TX_val] at tx
      have both := congrArg UScalar.val cf.coldHot
      rw [UScalar.val_and, UScalar.val_or, conn.COLD_RX_val, conn.COLD_LIMITED_val] at both
      have mask : pre.incarnation.cold_mask.val &&& 16 = 0 := by
        have slice : pre.incarnation.cold_mask.val &&& (2 ||| 16) &&& 16 =
            pre.incarnation.cold_mask.val &&& 16 := by
          rw [Nat.and_assoc, show ((2 : Nat) ||| 16) &&& 16 = 16 by decide]
        rw [← slice, both]
        rfl
      rw [tx, mask]
      rfl
    · change 0 < (TcpEffect.rtoMs adv).val
      rw [TcpEffect.rtoMs_val]
      exact Nat.lt_min.mpr ⟨Nat.lt_of_lt_of_le (by decide) range.1, by rw [seq.FAR_val]; decide⟩
  refine ⟨_, rfl, ?_, rfl, advLenZero, rfl, rfl, control.1, advWakeLater, reply⟩
  exact {
    state := advState.trans cf.state
    now := advNow.trans cf.now
    ends := advEnds.trans cf.ends
    idle := advIdle.trans cf.idle
    sendUna := rfl
    sendMax := advMax.trans cf.sendMax
    sendWindow := ⟨rfl, cf.sendWindow.2.acked advSame.2 takenSome left⟩
    sendFin := advFin.trans cf.sendFin
    sendBufLen := advLenZero
    recvNextEq := by rw [show adv.incarnation.recv = pre.incarnation.recv from advRecv]; exact cf.recvNextEq
    recvEdge := by rw [show adv.incarnation.recv = pre.incarnation.recv from advRecv]; exact cf.recvEdge
    sendShift := by rw [show adv.incarnation.agreed = pre.incarnation.agreed from advAgreed]; exact cf.sendShift
    stampsOff := rfl
    ackDelayZero := by rw [show adv.settings = pre.settings from advSettings]; exact cf.ackDelayZero
    txBaseSum := by
      rw [show adv.incarnation.ends = pre.incarnation.ends from advEnds,
        show adv.incarnation.tx_base_sum = pre.incarnation.tx_base_sum from advTxBase]
      exact cf.txBaseSum
    txMaxLen := by
      rw [show adv.incarnation.ends = pre.incarnation.ends from advEnds,
        show adv.incarnation.tx_max_len = pre.incarnation.tx_max_len from advTxMax]
      exact cf.txMaxLen
    recvBufStart := by rw [show adv.recv_buffer = pre.recv_buffer from storage.1]; exact cf.recvBufStart
    recvBufLen := by rw [show adv.recv_buffer = pre.recv_buffer from storage.1]; exact cf.recvBufLen
    recvBufCap := by rw [show adv.recv_buffer = pre.recv_buffer from storage.1]; exact cf.recvBufCap
    earlyLen := by rw [show adv.early = pre.early from storage.2]; exact cf.earlyLen
    wakeLater := advWakeLater
    keepAliveFar := keepAlive.trans cf.keepAliveFar
    recvBelowShift := cf.recvBelowShift
    windowPos := by decide }
  case lit =>
    unfold loopbackClientAckInput
    rw [← cf.state, ← cf.idle, ← cf.keepAliveFar, ← cf.sendFin, ← cf.stampsOff]

/-- Project the original native client predicted ACK result. -/
theorem loopback_echo_client_predict_ack
    {localPort remotePort : U16} {sendSeq endSeq recvNext : U64} (pre : LoopbackTcpRow)
    (cf : LoopbackEchoClientAckRowFields pre localPort remotePort sendSeq endSeq recvNext)
    (host : AppVecTcpHost) (at_ : Usize) (put : Option LoopbackTcpRow → alloc.vec.Vec LoopbackTcpRow)
    (selected : tcpRows.row_mut host.rows at_ = ok (some pre, put))
    (bytes : Slice U8) (pos ack : U32)
    (wire : LoopbackFinalAckWireFields bytes localPort remotePort pos ack 8186#u16)
    (posWire : seq.wire recvNext = ok pos) (ackWire : seq.wire endSeq = ok ack) :
    ∃ acked : LoopbackTcpRow,
      Tcp.take_predicted vecTcpMemory host at_ bytes pos ack wire.offsetFlagsWindowWord
          wire.checksumWord 5#usize 20#usize arrive.ACK 8186#u16 0#u64 =
        ok (some (.Row at_), { host with rows := put (some acked) }) ∧
      LoopbackEchoReceiveRowFieldsAt acked localPort remotePort endSeq recvNext 8186#u16 ∧
      acked.incarnation.send.next = endSeq ∧ acked.send_buffer.len = 0#usize ∧
      acked.incarnation.ack_owed = false ∧ acked.incarnation.resend = .No ∧
      acked.owes = false ∧ 0#u64 < acked.incarnation.timers.wake := by
  obtain ⟨acked, take, fields, next, empty, ackOwed, resend, owes, wake, _⟩ :=
    loopback_echo_client_predict_ack_with_reply_fields pre cf host at_ put selected bytes pos ack wire posWire ackWire
  exact ⟨acked, take, fields, next, empty, ackOwed, resend, owes, wake⟩

#print axioms loopback_echo_client_predict_ack_with_reply_fields

end StackGlue.Poll
