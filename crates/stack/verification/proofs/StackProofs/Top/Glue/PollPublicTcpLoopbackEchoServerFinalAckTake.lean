import TcpLayer.Lemmas.Data.General.Go.Host.Rto.AdvancingAckSentBefore
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoServerFinalAckFields
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoClientAckPredict
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoReceiveTable
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeFinalAckWire
import TcpLayer.Lemmas.Arrive.UnaStepReceiveStorage
import TcpLayer.Effect.Arrive.AdvanceUna
import TcpLayer.Effect.Tcp.TakePredicted
import TcpLayer.Effect.Seq.Reached
import StackProofs.Top.Glue.PollTcpUnsentEmpty
import TcpLayer.Effect.Tcp.TakeWithCe
import TcpLayer.Effect.Tcp.TakeWithMtu
import TcpLayer.Top.CallForm.AdvanceUnaInnerHotResend
import StackProofs.Top.Glue.PollPublicTcpLoopbackSendOpen

/-! # Native TCP take of the client's later advancing ACK on the server row

After the client receives the server's six reply octets, its pure ACK (window
8186) reaches server row 0 of the two- or three-row loopback table. The native
`Tcp.take_with_mtu` at zero clock advances the server's SND.UNA over the six
octets, empties its send ring, keeps its receive side, and owes nothing. -/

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

/-- Native `Tcp::take_predicted` on a slot holding the reached server row: the
client's pure ACK takes the native pure-ACK branch, which advances SND.UNA over
the six reply octets, empties the send ring, takes the offered window, six octets
less than the one before, on either ordering of the window line, and leaves the receive side as it was. -/
theorem loopback_echo_server_predict_final_ack_with_readback
    {serverPort clientPort : U16} {serverSeq endSeq clientNext before : U64} {offered : U16} (pre : LoopbackTcpRow)
    (sf : LoopbackEchoFinalAckFields pre serverPort clientPort serverSeq endSeq clientNext before)
    (host : AppVecTcpHost) (at_ : Usize) (put : Option LoopbackTcpRow → alloc.vec.Vec LoopbackTcpRow)
    (selected : tcpRows.row_mut host.rows at_ = ok (some pre, put))
    (bytes : Slice U8) (pos ack : U32)
    (wire : LoopbackFinalAckWireFields bytes serverPort clientPort pos ack offered)
    (posWire : seq.wire clientNext = ok pos) (ackWire : seq.wire endSeq = ok ack)
    (window : U64 := 8186#u64) (same : window.val = offered.val := by decide)
    (less : before.val = window.val + 6 := by decide) (positive : 0 < window.val := by decide) :
    ∃ acked : LoopbackTcpRow,
      Tcp.take_predicted vecTcpMemory host at_ bytes pos ack wire.offsetFlagsWindowWord
          wire.checksumWord 5#usize 20#usize arrive.ACK offered 0#u64 =
        ok (some (.Row at_), { host with rows := put (some acked) }) ∧
      acked.incarnation.send.una = endSeq ∧ acked.incarnation.send.next = endSeq ∧
      acked.incarnation.send.max = endSeq ∧
      (acked.incarnation.send.window = window ∧ LoopbackSendOpen acked.incarnation.send) ∧
      acked.send_buffer.len = 0#usize ∧
      acked.recv_buffer = pre.recv_buffer ∧ acked.incarnation.recv = pre.incarnation.recv ∧
      acked.owes = false ∧ 0#u64 < acked.incarnation.timers.wake ∧
      LoopbackEchoServerAckReadback pre acked window := by
  have offeredOpen : offered > 0#u16 := by change 0 < offered.val; omega
  have hadOpen : before > 0#u64 := by change 0 < before.val; omega
  have opened {w : U64} (some_ : 0 < w.val) : (w == 0#u64) = false := by
    rw [beq_eq_false_iff_ne]
    intro zero
    rw [zero] at some_
    exact absurd some_ (by decide)
  have had : (before == 0#u64) = false := opened (by omega)
  have has : (window == 0#u64) = false := opened positive
  let net : fictionet_proto_tcp.segment.Network :=
    .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address
  have size := wire.size
  obtain ⟨pc, pseudo, pcBound⟩ := loopback_v4_pseudo_const
  obtain ⟨pc', pseudo', txSum⟩ := sf.txBaseSum
  rw [sf.ends] at pseudo'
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
    have run := sf.txMaxLen
    rw [sf.ends] at run
    have concrete : fictionet_proto_tcp.segment.max_segment_len net = ok 65515#usize := by
      unfold net fictionet_proto_tcp.segment.max_segment_len; rfl
    exact (Result.ok_injective (run.symm.trans concrete))
  have notReached : seq.reached pre.incarnation.timers.wake 0#u64 = ok false := by
    have later := sf.wakeLater
    rw [TcpLayerTier1.reached_eq_le_lt]
    have notLe : ¬ pre.incarnation.timers.wake ≤ 0#u64 := by
      intro le; change pre.incarnation.timers.wake.val ≤ 0 at le
      change 0 < pre.incarnation.timers.wake.val at later; omega
    simp [notLe]
  have notLater : ¬ (0#u64 : U64) > pre.now := by rw [sf.now]; decide
  have gLen : (20#usize : Usize) ≤ pre.incarnation.tx_max_len := by rw [maxLen]; decide
  have gKeep : pre.incarnation.last_keep_alive = seq.FAR := sf.keepAliveFar
  have gWin : pre.incarnation.send.window > 0#u64 := by rw [sf.sendWindow.1]; exact hadOpen
  rw [lenEq] at h20
  rw [TcpEffect.Tcp.take_predicted_eq, selected, Std.bind_ok]
  simp only [Std.uncurry_apply_pair, sf.state, sf.sendFin, sf.idle, Std.bind_ok, sf.recvNextEq,
    posWire, notReached, lenEq, gLen, sf.earlyLen, gKeep, gWin, sf.stampsOff,
    decide_true, decide_false, Bool.true_and, Bool.and_true, Bool.not_false, ↓reduceIte,
    show ¬ (5#usize : Usize) = 8#usize by decide,
    offeredOpen]
  simp only [Bool.false_eq_true, not_false_eq_true, decide_true, ↓reduceIte, lift, Std.bind_ok,
    h20, h22, h24, h26, h28, hTotal, hSumHdr, hv, valid, le_refl, bne_self_eq_false, Bool.and_true,
    Bool.true_and, notLater]
  have text0 : ((20#usize : Usize) - 20#usize : Result Usize) = ok 0#usize := by
    obtain ⟨n, hn, hv⟩ := Library.ok_of_spec (Usize.sub_spec (x := 20#usize) (y := 20#usize) (by decide))
    rw [hn]; congr 1; apply UScalar.eq_of_val_eq; have h := hv; change n.val = 0; omega
  have unaLow : pre.incarnation.send.una.val < 2 ^ 62 := by
    rw [sf.sendUna]; have := sf.endVal; have := sf.endLimit; rw [seq.LIMIT_val] at *; omega
  have liftEq : seq.lift_seq pre.incarnation.send.una ack = ok endSeq :=
    loopback_echo_lift_six _ _ _ unaLow (by rw [sf.sendUna, sf.endVal]) ackWire
  have advances : pre.incarnation.send.una < endSeq := by
    change pre.incarnation.send.una.val < endSeq.val; rw [sf.sendUna, sf.endVal]; omega
  have withinMax : endSeq ≤ pre.incarnation.send.max := by rw [sf.sendMax]
  have advertised : (core.convert.num.FromU64U16.from offered <<< pre.incarnation.agreed.send_shift) =
      ok window := by
    rw [sf.sendShift]
    obtain ⟨n, shift, val⟩ := Library.ok_of_spec
      (U64.ShiftLeft_spec (core.convert.num.FromU64U16.from offered) 0#u8 (by decide))
    rw [shift]
    congr 1
    apply UScalar.eq_of_val_eq
    rw [val.1]
    have small := offered.hBounds
    change offered.val < 2 ^ 16 at small
    have widened : (core.convert.num.FromU64U16.from offered).val = offered.val := by
      change (UScalar.cast .U64 offered).val = offered.val
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by change offered.val < 2 ^ 64; omega)
    rw [widened, same]
    change offered.val <<< 0 % U64.size = offered.val
    rw [Nat.shiftLeft_zero, Nat.mod_eq_of_lt (by scalar_tac)]
  simp only [text0, show ¬ (0#usize : Usize) > 0#usize by decide, ↓reduceIte, Std.bind_ok, liftEq,
    advances, withinMax, decide_true, Bool.true_and, Bool.and_true, hSumHdr, hv, valid, bne_self_eq_false,
    Bool.false_eq_true, notLater, lift, advertised, TcpLayerTopDataTakePredictedRow.ite_ok]
  -- the native advance of SND.UNA by six
  let c : LoopbackTcpRow := { loopbackClientAckInput pre offered window with recovery_exit := none }
  have issHi : c.incarnation.send.iss.val < seq.LIMIT.val := by
    have := sf.issBelow; have := sf.endVal; have := sf.endLimit
    change pre.incarnation.send.iss.val < seq.LIMIT.val; omega
  have unaGe : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val := by
    have := sf.issBelow; change pre.incarnation.send.iss.val ≤ pre.incarnation.send.una.val
    rw [sf.sendUna]; omega
  have unaLt : c.incarnation.send.una.val < endSeq.val := by
    change pre.incarnation.send.una.val < endSeq.val; rw [sf.sendUna, sf.endVal]; omega
  have ackLe : endSeq.val ≤ c.incarnation.send.max.val := by
    change endSeq.val ≤ pre.incarnation.send.max.val; rw [sf.sendMax]
  have maxLim : c.incarnation.send.max.val ≤ seq.LIMIT.val := by
    change pre.incarnation.send.max.val ≤ seq.LIMIT.val; rw [sf.sendMax]; exact sf.endLimit
  have room : min endSeq.val
      (match c.incarnation.send.fin with
        | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
      max c.incarnation.send.una.val (c.incarnation.send.iss.val + 1) = 6 := by
    change min endSeq.val
      (match pre.incarnation.send.fin with
        | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
      max pre.incarnation.send.una.val (pre.incarnation.send.iss.val + 1) = 6
    have below := sf.issBelow
    have lim := sf.endLimit
    have ev := sf.endVal
    rw [seq.LIMIT_val] at lim
    have far : seq.FAR.val = 18446744073709551615 := by unfold seq.FAR; rfl
    rw [sf.sendFin, sf.sendUna]
    simp only [far]
    rw [Nat.min_eq_left (by omega), Nat.max_eq_left (by omega)]
    omega
  have usizeRoom := (congrArg (fun n : Nat => n < 2 ^ UScalarTy.Usize.numBits) room).mpr
    (by scalar_tac)
  obtain ⟨adv, advInner, advState, advFlight, advAckOwed, _, _, advIdle, advKeepOwed, _, _, advCold, _, _,
      advNow, _, _, _, advEnds, advTxBase, advTxMax, advAgreed, advAckT, advTwT, advPersistT, advIdleT,
      advWake, advIss, advUna, advNext, advMax, advWindow, _, advLine, _, advFin, advRing, advCapacity, advLen, _, advRecv,
      advCongestion, advRtt, advConfig, _, _, _, _, _, advReset, _, _, _, _, _, _, _, advGeneration, advSettings, _, _, _, _, _, _, advReports, _, advEcn, _, _, _, _, advFar, _, advSacked, _⟩ :=
    TcpLayerTopCloseArriveUnaSpec.advance_una_inner_total_spec bRef bMut eRef eMut
      (bufLaw vecTcpStorageLaws) (runsLaw vecTcpStorageLaws) c endSeq none false
      sf.cold sf.sendRing sf.sentSegments sf.sacked sf.issCycle issHi unaGe unaLt ackLe maxLim
      sf.congestion sf.rttConfig sf.rtt
      usizeRoom
  have advRun : arrive.Conn.advance_una bRef bMut eRef eMut (loopbackClientAckInput pre offered window) endSeq none =
      ok adv := by
    rw [TcpEffect.advance_una_eq]; exact advInner
  have advAt : ∀ X : LoopbackTcpRow, X = loopbackClientAckInput pre offered window →
      arrive.Conn.advance_una bRef bMut eRef eMut X endSeq none = ok adv := fun X h => h ▸ advRun
  have advWin : adv.incarnation.send.window = before := advWindow.trans sf.sendWindow.1
  have advSame : adv.incarnation.send.taken = pre.incarnation.send.taken ∧
      adv.incarnation.send.edge = pre.incarnation.send.edge := advLine.2
  have left : endSeq.val + window.val ≤ pre.incarnation.send.una.val + pre.incarnation.send.window.val := by
    rw [sf.sendUna, sf.sendWindow.1, sf.endVal]
    omega
  have advStamps : adv.incarnation.agreed.stamps = .Off := by rw [advAgreed]; exact sf.stampsOff
  have advResend : adv.incarnation.resend = .No := by
    rw [TcpLayerTop.advance_una_inner_hot_resend bRef bMut eRef eMut advInner sf.coldHot
      (by change pre.incarnation.congestion.recovery ≠ .Fast; rw [sf.congNone]; decide)]
    split
    · rfl
    · exact sf.resend
  have advKeep : adv.incarnation.keep_alive_owed = .No := advKeepOwed.trans sf.keepAliveOwed
  have advAck : adv.incarnation.ack_owed = false := advAckOwed.trans sf.ackOwed
  have advNextEq : adv.incarnation.send.next = endSeq := by
    rw [advNext]; change (if pre.incarnation.send.next < endSeq then endSeq else pre.incarnation.send.next) = endSeq
    rw [sf.sendNext]; simp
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
    rw [r, sf.sendBufLen] at l
    rw [l]; rfl
  obtain ⟨wl1, wl2, taken, tw, takenSome⟩ := loopback_echo_take_window_less_six adv adv.incarnation.recv.next
    pre.incarnation.send.una endSeq before window advWin less positive (by rw [sf.sendUna]; exact sf.endVal)
    (by rw [advSame.1]; exact sf.sendWindow.2.1)
    (by rw [advSame.2]; exact Nat.le_trans left sf.sendWindow.2.2)
    advLenZero (advFin.trans sf.sendFin)
  have stillOpen : ∀ line1 line2 : U64, LoopbackSendOpen { adv.incarnation.send with
      una := endSeq, next := endSeq, window := window, wl1 := line1, wl2 := line2, taken := taken } :=
    fun _ _ => sf.sendWindow.2.acked advSame.2 takenSome left
  have issNe : ¬ endSeq = adv.incarnation.send.iss := by
    intro h
    have := sf.issBelow; have := sf.endVal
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
    false false false adv (by simp only [↓reduceIte, wire.segStamps]; exact advInner)
  have keepAlive := TcpLayerTopDataGeneralPredictedRxw.advance_una_keeps_keep_alive bRef bMut eRef eMut
    _ _ _ _ advRun
  have control : adv.owes = false ∧ adv.flight = pre.flight := by
    obtain ⟨_, pending, _, _, acknowledged, owes⟩ := advFlight.updates
    have idleRetry : flight.Flight.acknowledge eRef eMut c.flight endSeq = ok (false, c.flight) := by
      change flight.Flight.acknowledge eRef eMut pre.flight endSeq = ok (false, pre.flight)
      unfold flight.Flight.acknowledge flight.Flight.has_retry
      simp only [sf.noPathRetry, bne_self_eq_false, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
    rw [idleRetry] at acknowledged
    have same := Prod.mk.inj (Library.ok_inj acknowledged)
    cases same.1
    exact ⟨owes.trans sf.owes, same.2.symm⟩
  have table := loopback_ack_keeps_flight (row := c) sf.sentSegments unaGe unaLt ackLe maxLim advInner
  have far : adv.incarnation.timers.retransmit = seq.FAR := by
    obtain ⟨row, rowRun, _, _, _, retransmit, _⟩ :=
      TcpLayerTopCloseArriveUnaSpec.advance_una_inner_keeps_recovery_point bRef bMut eRef eMut
        (bufLaw vecTcpStorageLaws) (runsLaw vecTcpStorageLaws) c endSeq none false
        sf.cold sf.sendRing sf.sentSegments sf.sacked sf.issCycle issHi unaGe unaLt ackLe maxLim
        sf.congestion sf.rttConfig sf.rtt usizeRoom
    have same := Result.ok_injective (advInner.symm.trans rowRun)
    rw [same]
    exact retransmit (by change endSeq = pre.incarnation.send.max; rw [sf.sendMax]) sf.timerHold
  have kept := (TcpEffect.advance_una_inner_hot_fields bRef bMut eRef eMut advInner sf.coldHot
    (by change pre.incarnation.congestion.recovery ≠ .Fast; rw [sf.congNone]; decide)).1
  have recovery : adv.incarnation.congestion.recovery = .None :=
    TcpEffect.advance_una_inner_hot_recovery_none bRef bMut eRef eMut (row := c) advInner sf.coldHot
      (by change pre.incarnation.congestion.recovery ≠ .Fast; rw [sf.congNone]; decide)
  have limited : adv.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val = 0 := by
    have prior := congrArg UScalar.val sf.coldHot
    rw [UScalar.val_and, UScalar.val_or, conn.COLD_RX_val, conn.COLD_LIMITED_val] at prior
    change pre.incarnation.cold_mask.val &&& 18 = 0 at prior
    have clear : pre.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val = 0 := by
      rw [conn.COLD_LIMITED_val, ← show pre.incarnation.cold_mask.val &&& 18 &&& 16 =
        pre.incarnation.cold_mask.val &&& 16 by rw [Nat.and_assoc]; rfl, prior, Nat.zero_and]
    exact (kept conn.COLD_LIMITED.val (by rw [conn.COLD_LIMITED_val, conn.COLD_IW_val]; decide)).trans clear
  have wakeFar : pre.incarnation.timers.retransmit ≠ seq.FAR → adv.incarnation.timers.wake = seq.FAR := by
    intro armed
    rcases advWake with wake | same
    · have a : adv.incarnation.timers.ack = seq.FAR := advAckT.trans sf.ackTimer
      have t : adv.incarnation.timers.time_wait = seq.FAR := advTwT.trans sf.timeWaitTimer
      have q : adv.incarnation.timers.persist = seq.FAR := advPersistT.trans sf.persistTimer
      have i : adv.incarnation.timers.idle = seq.FAR := advIdleT.trans sf.idleTimer
      rw [far, a, t, q, i] at wake
      simp only [Nat.min_self] at wake
      exact UScalar.eq_of_val_eq wake
    · exact absurd ((congrArg conn.Timers.retransmit same).symm.trans far) armed
  have advWakeLater : 0#u64 < adv.incarnation.timers.wake := by
    rcases advWake with wake | same
    · have a : adv.incarnation.timers.ack = seq.FAR := advAckT.trans sf.ackTimer
      have t : adv.incarnation.timers.time_wait = seq.FAR := advTwT.trans sf.timeWaitTimer
      have q : adv.incarnation.timers.persist = seq.FAR := advPersistT.trans sf.persistTimer
      have i : adv.incarnation.timers.idle = seq.FAR := advIdleT.trans sf.idleTimer
      rw [far, a, t, q, i] at wake
      have farVal : seq.FAR.val = 18446744073709551615 := by unfold seq.FAR; rfl
      rw [farVal, Nat.min_self, Nat.min_self, Nat.min_self, Nat.min_self] at wake
      change (0#u64 : U64).val < adv.incarnation.timers.wake.val
      rw [wake]; decide
    · rw [same]; exact sf.wakeLater
  obtain ⟨ownerRow, ownerRun, _, owner⟩ :=
    TcpLayerTopCloseArriveUnaSpec.advance_una_inner_host_frame bRef bMut eRef eMut
      (bufLaw vecTcpStorageLaws) (runsLaw vecTcpStorageLaws) c endSeq none false
      sf.cold sf.sendRing sf.sentSegments sf.sacked sf.issCycle issHi unaGe unaLt ackLe maxLim
      sf.congestion sf.rttConfig sf.rtt usizeRoom
  have ownerEq := Result.ok_injective (advInner.symm.trans ownerRun)
  have ownership : adv.orphaned = pre.orphaned := ownerEq ▸ owner
  have sackLen : adv.sacked.len = 0#usize := by
    have bounds := TcpLayerSackInv.runsInv_to_sliceRunsOk advSacked
    have max : c.incarnation.send.max.val = endSeq.val := congrArg UScalar.val sf.sendMax
    rw [max] at bounds
    apply UScalar.eq_of_val_eq
    by_contra nonzero
    obtain ⟨_, _, _⟩ := bounds.bounds 0 (Nat.pos_of_ne_zero nonzero)
    omega
  refine ⟨_, rfl, rfl, rfl, advMax.trans sf.sendMax, ⟨rfl, stillOpen wl1 wl2⟩, advLenZero, storage.1, advRecv, control.1,
    advWakeLater, ?_⟩
  · refine {
      state := advState
      now := advNow
      ends := advEnds
      agreed := ?_
      iss := advIss
      fin := advFin
      window := ⟨rfl, stillOpen wl1 wl2⟩
      idle := advIdle
      lastKeepAlive := keepAlive
      keepAlive := rfl
      resend := rfl
      retry := by change adv.flight.retry_end = _; rw [control.2]; exact sf.noPathRetry
      reset := advReset
      ownership := ownership
      generation := advGeneration
      reports := advReports
      ackTimer := advAckT.trans sf.ackTimer
      persistTimer := advPersistT.trans sf.persistTimer
      retransmit := far
      timeWait := advTwT.trans sf.timeWaitTimer
      idleTimer := advIdleT.trans sf.idleTimer
      limitedClear := limited
      rtoPositive := ?_
      txBaseSum := advTxBase
      txMaxLen := advTxMax
      warm := ?_
      cold := loopback_echo_ack_cold_mask adv endSeq wl1 wl2 taken advStamps advWin advCold had has
      sendRing := advRing
      sendCapacity := (loopback_ring_view_length _).symm.trans (advCapacity.trans (loopback_ring_view_length _))
      flight := RowFlightWf.of_frame table rfl rfl advUna.symm rfl rfl
      sackedEmpty := sackLen
      congestion := advCongestion
      rttConfig := by change (RttProofs.config adv.incarnation.rtt_config).Valid
                      rw [advConfig]; exact sf.rttConfig
      rtt := advRtt
      early := (congrArg assemble.Runs.len storage.2).trans sf.earlyLen
      noFar := advFar.trans sf.noFar
      settings := advSettings
      ackOwed := rfl
      timerHold := by change adv.incarnation.ecn.timer_hold = false; rw [advEcn]; exact sf.timerHold
      recovery := recovery
      wakeFar := wakeFar
      hot := ?_ }
    · change { adv.incarnation.agreed with stamps := .Off } = pre.incarnation.agreed
      have copied : { adv.incarnation.agreed with stamps := .Off } = adv.incarnation.agreed := by
        rw [← advStamps]
      exact copied.trans advAgreed
    · intro rttConfig rtoFloor rtoCap
      change 0 < (TcpEffect.rtoMs adv).val
      obtain ⟨observed, observedRun, _, _, _, _, sample, _⟩ :=
        TcpLayerTopCloseArriveUnaSpec.advance_una_inner_retransmit_karn bRef bMut eRef eMut
          (bufLaw vecTcpStorageLaws) (runsLaw vecTcpStorageLaws) c endSeq none false
          sf.cold sf.sendRing sf.sentSegments sf.sacked sf.issCycle issHi unaGe unaLt ackLe maxLim
          sf.congestion sf.rttConfig sf.rtt usizeRoom
      have same := Result.ok_injective (advInner.symm.trans observedRun)
      have pastSyn : c.incarnation.send.iss.val < c.incarnation.send.una.val := by
        change pre.incarnation.send.iss.val < pre.incarnation.send.una.val
        rw [sf.sendUna]
        exact sf.issBelow
      have actual := sample pastSyn
      rw [← wire.segStamps] at actual
      have config : c.incarnation.rtt_config =
          { granularity := 1#u64, initial_rto := 1000#u64,
            minimum := 1000#u64, maximum := some 60000#u64 } := by
        change pre.incarnation.rtt_config = _
        rw [rttConfig]
        unfold fictionet_core.rtt.TcpConfig.DEFAULT
        rfl
      have range := TcpLayerTopDataGeneralGoHost.rto_range_of_ack_observation (sg := wire.seg)
        (row := observed) actual (by change pre.now.val < _; rw [sf.now, seq.FAR_val]; decide) config rtoFloor rtoCap
      rw [same, TcpEffect.rtoMs_val]
      exact Nat.lt_min.mpr ⟨Nat.lt_of_lt_of_le (by decide) range.1, by rw [seq.FAR_val]; decide⟩
    · intro cleared
      have bit := (kept conn.COLD_TX.val (by rw [conn.COLD_TX_val, conn.COLD_IW_val]; decide)).trans cleared
      have warm : coldTx adv = false := by
        cases h : coldTx adv with
        | false => rfl
        | true => exact False.elim (advCold.1 h bit)
      simpa only [coldTx, advStamps, advWin, had, has] using warm
    · intro cleared
      change adv.incarnation.cold_mask.val &&& _ = 0
      rw [kept _ (by rw [conn.COLD_TX_val, conn.COLD_RX_val, conn.COLD_IW_val]; decide)]
      change pre.incarnation.cold_mask.val &&& _ = 0
      have rare := congrArg UScalar.val sf.coldHot
      rw [UScalar.val_and, UScalar.val_or, conn.COLD_RX_val, conn.COLD_LIMITED_val] at rare
      change pre.incarnation.cold_mask.val &&& 18 = 0 at rare
      rw [Nat.and_or_distrib_left, cleared, Nat.zero_or, conn.COLD_RX_val,
        ← show pre.incarnation.cold_mask.val &&& 18 &&& 2 = pre.incarnation.cold_mask.val &&& 2 by
          rw [Nat.and_assoc, show (18 : Nat) &&& 2 = 2 by decide], rare, Nat.zero_and]
  case lit =>
    unfold loopbackClientAckInput
    rw [← sf.state, ← sf.idle, ← sf.keepAliveFar, ← sf.sendFin, ← sf.stampsOff]

/-- The native take of a pure ACK, once the row it names and that row's predicted step are known. -/
theorem loopback_echo_take_of_predicted {localPort remotePort window : U16} {server client acked : LoopbackTcpRow}
    {extra : Option LoopbackTcpRow} (slot : Usize) (rowsAfter : alloc.vec.Vec LoopbackTcpRow)
    (distinct : server.incarnation.ends ≠ client.incarnation.ends)
    (listener : ∀ r, extra = some r → r.incarnation.state = .Listen)
    (host : AppVecTcpHost) (rows : host.rows = loopbackTcpRowsOf server client extra)
    (clock : host.clock = 0#u64) (cookie : host.cookie_sent_at = none)
    (chosen : Tcp.find_for vecTcpMemory host (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
      remotePort localPort = ok (some slot))
    (put : Option LoopbackTcpRow → alloc.vec.Vec LoopbackTcpRow) (putEq : put (some acked) = rowsAfter)
    (bytes : Slice U8) (pos ack : U32)
    (wire : LoopbackFinalAckWireFields bytes localPort remotePort pos ack window)
    (predicted : Tcp.take_predicted vecTcpMemory host slot bytes pos ack wire.offsetFlagsWindowWord
        wire.checksumWord 5#usize 20#usize arrive.ACK window 0#u64 =
      ok (some (.Row slot), { host with rows := put (some acked) })) :
    ∃ flows,
      Tcp.take_with_mtu vecTcpMemory host (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
          bytes .Taken false 0#u64 host.device_mtu = ok (.Row slot, { host with rows := rowsAfter, flows := flows }) ∧
      ∀ i, Tcp.find_filed vecTcpMemory host (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
          remotePort localPort = ok (some i) → flows = host.flows := by
  let net : fictionet_proto_tcp.segment.Network :=
    .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address
  obtain ⟨n, count⟩ : ∃ n, tcpRows.count host.rows = ok n := by
    rw [rows]; exact ⟨_, loopbackTcpRowsOf_count _ _ _⟩
  let written : AppVecTcpHost := { host with rows := put (some acked) }
  obtain ⟨host', filed⟩ := TcpLayerFlow.afterPredicted_ok vecTcpStorageLaws.rows count written
    net remotePort localPort slot (.Row slot)
  have result := TcpLayerFlow.afterPredicted_flows filed
  refine ⟨host'.flows, ?_, ?_⟩
  rotate_left
  · intro i found
    have after := filed
    unfold TcpLayerFlow.afterPredicted at after
    rw [found, Std.bind_ok] at after
    rw [← Result.ok_injective after]
  have hSize : Slice.len bytes = 20#usize :=
    UScalar.eq_of_val_eq (by rw [Slice.len_val, wire.size]; rfl)
  have long : fictionet_proto_tcp.segment.FIXED_LEN ≤ Slice.len bytes := by
    rw [hSize]; unfold fictionet_proto_tcp.segment.FIXED_LEN; decide
  have noSyn : arrive.ACK &&& arrive.SYN = 0#u8 := by unfold arrive.ACK arrive.SYN; decide
  have long20 : (20#usize : Usize) ≤ 20#usize := by decide
  have pureAck : arrive.ACK &&&
      (arrive.SYN ||| arrive.RST ||| arrive.FIN ||| arrive.URG ||| arrive.ECE ||| arrive.CWR |||
        arrive.ACK) = arrive.ACK := by
    unfold arrive.ACK arrive.SYN arrive.RST arrive.FIN arrive.URG arrive.ECE arrive.CWR
    decide
  rw [TcpEffect.Tcp.take_with_mtu_no_cookie _ _ _ _ _ _ _ _ long wire.byteFlags noSyn cookie,
    TcpLayerTakeWithCe.take_with_ce_eq,
    TcpLayerFlow.take_by_find_for vecTcpStorageLaws.rows ⟨_, count⟩ net
      (by rw [rows]; exact loopback_echo_one_connection distinct listener net)]
  unfold TcpLayerFlow.takeWith TcpLayerFlow.takeAfterClock
  simp only [loopback_step_clock_zero host clock, Std.bind_ok, lift, hSize, long20, ↓reduceIte,
    wire.ports, wire.sourceShift, wire.source, wire.destination, wire.sequence, wire.acknowledgment,
    wire.flagsWindow, wire.offsetShift, wire.flagsShift, wire.offset, wire.flags, wire.window,
    wire.sum, loopback_echo_header_size, pureAck, Bool.true_or, Bool.and_true, Bool.true_and, decide_true]
  unfold TcpLayerFlow.scanPredicted
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [chosen, Std.bind_ok]
  simp only [predicted, Std.bind_ok, Std.uncurry_apply_pair]
  rw [filed, Std.bind_ok, result]
  simp only [written, putEq]

/-- The native take of the client's later pure ACK on server row 0 of the two-
or three-row loopback table. It advances SND.UNA over the six reply octets,
empties the send ring and writes only the server row. -/
theorem loopback_echo_server_take_final_ack_with_readback
    {serverPort clientPort : U16} {serverSeq endSeq clientNext before : U64} {offered : U16}
    (server client : LoopbackTcpRow) (extra : Option LoopbackTcpRow)
    (sf : LoopbackEchoFinalAckFields server serverPort clientPort serverSeq endSeq clientNext before)
    (clientLocal : client.incarnation.ends.local_port = clientPort) (portsNe : serverPort ≠ clientPort)
    (listener : ∀ r, extra = some r → r.incarnation.state = .Listen)
    (host : AppVecTcpHost) (rows : host.rows = loopbackTcpRowsOf server client extra)
    (clock : host.clock = 0#u64) (cookie : host.cookie_sent_at = none)
    (bytes : Slice U8) (pos ack : U32)
    (posWire : seq.wire clientNext = ok pos) (ackWire : seq.wire endSeq = ok ack)
    (wire : LoopbackFinalAckWireFields bytes serverPort clientPort pos ack offered)
    (window : U64 := 8186#u64) (same : window.val = offered.val := by decide)
    (less : before.val = window.val + 6 := by decide) (positive : 0 < window.val := by decide) :
    ∃ serverAcked flows,
      Tcp.take_with_mtu vecTcpMemory host (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
          bytes .Taken false 0#u64 host.device_mtu =
        ok (.Row 0#usize, { host with
          rows := loopbackTcpRowsOf serverAcked client extra
          flows := flows }) ∧
      (∀ i, Tcp.find_filed vecTcpMemory host (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
          clientPort serverPort = ok (some i) → flows = host.flows) ∧
      serverAcked.incarnation.send.una = endSeq ∧ serverAcked.incarnation.send.next = endSeq ∧
      serverAcked.incarnation.send.max = endSeq ∧ serverAcked.send_buffer.len = 0#usize ∧
      serverAcked.recv_buffer = server.recv_buffer ∧
      serverAcked.incarnation.recv = server.incarnation.recv ∧
      serverAcked.owes = false ∧ 0#u64 < serverAcked.incarnation.timers.wake ∧
      LoopbackEchoServerAckReadback server serverAcked window := by
  obtain ⟨put, selected, putEq⟩ := loopbackTcpRowsOf_row_mut0 server client extra
  rw [← rows] at selected
  obtain ⟨acked, predicted, una, next, max, _, sendLen, recvBuffer, recv, owes, wake, readback⟩ :=
    loopback_echo_server_predict_final_ack_with_readback server sf host 0#usize put selected bytes pos ack wire
      posWire ackWire window same less positive
  have chosen := loopback_echo_find_server host server client extra rows sf.state sf.ends
  have distinct : server.incarnation.ends ≠ client.incarnation.ends := by
    intro same
    have ports := congrArg conn.Ends.local_port same
    rw [sf.ends, clientLocal] at ports
    exact portsNe ports
  obtain ⟨flows, took, filed⟩ := loopback_echo_take_of_predicted 0#usize (loopbackTcpRowsOf acked client extra) distinct
    listener host rows clock cookie chosen put (putEq acked) bytes pos ack wire predicted
  exact ⟨acked, flows, took, filed, una, next, max, sendLen, recvBuffer, recv, owes, wake, readback⟩

/-- The same take on client row 1, for the ACK of octets that the client sent. -/
theorem loopback_echo_client_take_final_ack_with_readback
    {serverPort clientPort : U16} {clientSeq endSeq serverNext before : U64} {offered : U16}
    (server client : LoopbackTcpRow) (extra : Option LoopbackTcpRow)
    (cf : LoopbackEchoFinalAckFields client clientPort serverPort clientSeq endSeq serverNext before)
    (serverLocal : server.incarnation.ends.local_port = serverPort) (portsNe : serverPort ≠ clientPort)
    (listener : ∀ r, extra = some r → r.incarnation.state = .Listen)
    (host : AppVecTcpHost) (rows : host.rows = loopbackTcpRowsOf server client extra)
    (clock : host.clock = 0#u64) (cookie : host.cookie_sent_at = none)
    (bytes : Slice U8) (pos ack : U32)
    (posWire : seq.wire serverNext = ok pos) (ackWire : seq.wire endSeq = ok ack)
    (wire : LoopbackFinalAckWireFields bytes clientPort serverPort pos ack offered)
    (window : U64) (same : window.val = offered.val)
    (less : before.val = window.val + 6) (positive : 0 < window.val) :
    ∃ clientAcked flows,
      Tcp.take_with_mtu vecTcpMemory host (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
          bytes .Taken false 0#u64 host.device_mtu =
        ok (.Row 1#usize, { host with
          rows := loopbackTcpRowsOf server clientAcked extra
          flows := flows }) ∧
      clientAcked.incarnation.send.una = endSeq ∧ clientAcked.incarnation.send.next = endSeq ∧
      clientAcked.incarnation.send.max = endSeq ∧ clientAcked.send_buffer.len = 0#usize ∧
      clientAcked.recv_buffer = client.recv_buffer ∧
      clientAcked.incarnation.recv = client.incarnation.recv ∧
      clientAcked.owes = false ∧ 0#u64 < clientAcked.incarnation.timers.wake ∧
      LoopbackEchoServerAckReadback client clientAcked window := by
  obtain ⟨put, selected, putEq⟩ := loopbackTcpRowsOf_row_mut1 server client extra
  rw [← rows] at selected
  obtain ⟨acked, predicted, una, next, max, _, sendLen, recvBuffer, recv, owes, wake, readback⟩ :=
    loopback_echo_server_predict_final_ack_with_readback client cf host 1#usize put selected bytes pos ack wire
      posWire ackWire window same less positive
  have chosen := loopback_echo_find_client host server client extra rows cf.state cf.ends serverLocal portsNe
  have distinct : server.incarnation.ends ≠ client.incarnation.ends := by
    intro equal
    have ports := congrArg conn.Ends.local_port equal
    rw [cf.ends, serverLocal] at ports
    exact portsNe ports
  obtain ⟨flows, took, _⟩ := loopback_echo_take_of_predicted 1#usize (loopbackTcpRowsOf server acked extra) distinct
    listener host rows clock cookie chosen put (putEq acked) bytes pos ack wire predicted
  exact ⟨acked, flows, took, una, next, max, sendLen, recvBuffer, recv, owes, wake, readback⟩

theorem loopback_echo_server_predict_final_ack
    {serverPort clientPort : U16} {serverSeq endSeq clientNext : U64} (pre : LoopbackTcpRow)
    (sf : LoopbackEchoServerFinalAckFields pre serverPort clientPort serverSeq endSeq clientNext)
    (host : AppVecTcpHost) (at_ : Usize) (put : Option LoopbackTcpRow → alloc.vec.Vec LoopbackTcpRow)
    (selected : tcpRows.row_mut host.rows at_ = ok (some pre, put))
    (bytes : Slice U8) (pos ack : U32)
    (wire : LoopbackFinalAckWireFields bytes serverPort clientPort pos ack 8186#u16)
    (posWire : seq.wire clientNext = ok pos) (ackWire : seq.wire endSeq = ok ack) :
    ∃ acked : LoopbackTcpRow,
      Tcp.take_predicted vecTcpMemory host at_ bytes pos ack wire.offsetFlagsWindowWord
          wire.checksumWord 5#usize 20#usize arrive.ACK 8186#u16 0#u64 =
        ok (some (.Row at_), { host with rows := put (some acked) }) ∧
      acked.incarnation.send.una = endSeq ∧ acked.incarnation.send.next = endSeq ∧
      acked.incarnation.send.max = endSeq ∧
      (acked.incarnation.send.window = 8186#u64 ∧ LoopbackSendOpen acked.incarnation.send) ∧
      acked.send_buffer.len = 0#usize ∧
      acked.recv_buffer = pre.recv_buffer ∧ acked.incarnation.recv = pre.incarnation.recv ∧
      acked.owes = false ∧ 0#u64 < acked.incarnation.timers.wake := by
  obtain ⟨acked, run, una, next, max, window, sent, buffer, recv, owes, wake, _⟩ :=
    loopback_echo_server_predict_final_ack_with_readback pre sf.toLoopbackEchoFinalAckFields host at_ put selected bytes pos ack wire posWire ackWire
  exact ⟨acked, run, una, next, max, window, sent, buffer, recv, owes, wake⟩

theorem loopback_echo_server_take_final_ack
    {serverPort clientPort : U16} {serverSeq endSeq clientNext : U64}
    (server client : LoopbackTcpRow) (extra : Option LoopbackTcpRow)
    (sf : LoopbackEchoServerFinalAckFields server serverPort clientPort serverSeq endSeq clientNext)
    (clientLocal : client.incarnation.ends.local_port = clientPort) (portsNe : serverPort ≠ clientPort)
    (listener : ∀ r, extra = some r → r.incarnation.state = .Listen)
    (host : AppVecTcpHost) (rows : host.rows = loopbackTcpRowsOf server client extra)
    (clock : host.clock = 0#u64) (cookie : host.cookie_sent_at = none)
    (bytes : Slice U8) (pos ack : U32)
    (posWire : seq.wire clientNext = ok pos) (ackWire : seq.wire endSeq = ok ack)
    (wire : LoopbackFinalAckWireFields bytes serverPort clientPort pos ack 8186#u16) :
    ∃ serverAcked flows,
      Tcp.take_with_mtu vecTcpMemory host (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
          bytes .Taken false 0#u64 host.device_mtu =
        ok (.Row 0#usize, { host with
          rows := loopbackTcpRowsOf serverAcked client extra
          flows := flows }) ∧
      (∀ i, Tcp.find_filed vecTcpMemory host (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
          clientPort serverPort = ok (some i) → flows = host.flows) ∧
      serverAcked.incarnation.send.una = endSeq ∧ serverAcked.incarnation.send.next = endSeq ∧
      serverAcked.incarnation.send.max = endSeq ∧ serverAcked.send_buffer.len = 0#usize ∧
      serverAcked.recv_buffer = server.recv_buffer ∧
      serverAcked.incarnation.recv = server.incarnation.recv ∧
      serverAcked.owes = false ∧ 0#u64 < serverAcked.incarnation.timers.wake := by
  obtain ⟨acked, flows, run, filed, una, next, max, sent, buffer, recv, owes, wake, _⟩ :=
    loopback_echo_server_take_final_ack_with_readback server client extra sf.toLoopbackEchoFinalAckFields clientLocal portsNe listener host rows clock cookie
      bytes pos ack posWire ackWire wire
  exact ⟨acked, flows, run, filed, una, next, max, sent, buffer, recv, owes, wake⟩

#print axioms loopback_echo_server_predict_final_ack_with_readback
#print axioms loopback_echo_take_of_predicted
#print axioms loopback_echo_server_take_final_ack_with_readback
#print axioms loopback_echo_client_take_final_ack_with_readback
#print axioms loopback_echo_server_predict_final_ack
#print axioms loopback_echo_server_take_final_ack

end StackGlue.Poll
