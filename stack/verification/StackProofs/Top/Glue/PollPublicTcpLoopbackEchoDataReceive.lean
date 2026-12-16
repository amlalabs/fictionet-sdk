import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoDataReceiveFields
import TcpLayer.Lemmas.Flow.TakeByFindFor
import TcpLayer.Effect.Tcp.TakeWithCe
import TcpLayer.Effect.Tcp.TakeWithMtu
import TcpLayer.Effect.Stream.ReadyOf
import TcpLayer.Effect.Ring.Front
import TcpLayer.Lemmas.Data.Ring.RingFrontSpec

/-! # Native TCP receive of the six echo octets

On the reached established loopback pair (`LoopbackTcpEstablishedPairAnchor`,
two- or three-row host), the native `Tcp.take_with_mtu` at the reached
1500-octet MTU and zero clock consumes the exact 26-octet PSH|ACK segment the
peer sends at its reached SND.NXT, acknowledging the server's reached cursor.
It answers `.Row 0` and writes only the server row: RCV.NXT advances by six,
the receive ring holds exactly the six echo octets, the immediate-ACK branch
(`ack_delay_ms = 0`) owes an ACK and the row owes output. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv TcpLayerTopDataRing
open TcpLayerTopHandshakeDiscardedHelpers

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst
private abbrev tcpRows := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- The row the native predicted data path writes on `pre` for the six echo
octets: receive ring `rx`, RCV.NXT `next`, window line `wl`, and the
immediate ACK (`ack_delay_ms = 0`). Every other field is `pre`'s. -/
def loopbackEchoReceivedRow (pre : LoopbackTcpRow) (rx : ring.Ring (alloc.vec.Vec U8))
    (next : U64) (wl : U64 × U64) : LoopbackTcpRow :=
  { pre with
    incarnation := { pre.incarnation with
      has_rx_ack_window := true
      last_rx_ack_window := 8192#u16
      send := { pre.incarnation.send with
        max_window := if 8192#u64 > pre.incarnation.send.max_window then 8192#u64
          else pre.incarnation.send.max_window
        wl1 := wl.1
        wl2 := wl.2 }
      recv := { pre.incarnation.recv with
        next := next
        unacknowledged := core.num.U8.saturating_add pre.incarnation.recv.unacknowledged 1#u8 }
      ack_owed := true }
    recovery_exit := none
    recv_buffer := rx
    changed := true
    owes := true }

/-- `update_window_scaled` on a row whose send window already is the advertised
8192 octets moves only the window line, as `loopbackEchoWindowLine` says. -/
theorem loopback_echo_update_window (x : LoopbackTcpRow) (position ack : U64) (wl : U64 × U64)
    (window : x.incarnation.send.window = 8192#u64)
    (line : loopbackEchoWindowLine x.incarnation.send.wl1 x.incarnation.send.wl2 position ack =
      ok wl) :
    arrive.Conn.update_window_scaled bRef bMut eRef eMut x position ack 8192#u64 =
      ok { x with incarnation := { x.incarnation with
        send := { x.incarnation.send with wl1 := wl.1, wl2 := wl.2 } } } := by
  unfold loopbackEchoWindowLine at line
  unfold arrive.Conn.update_window_scaled
  simp only [TcpEffect.wire_eq, seq.le32, lift, Std.bind_ok] at line ⊢
  have notWider : ¬ (8192#u64 : U64) > x.incarnation.send.window := by rw [window]; decide
  split_ifs at line ⊢ <;> simp only [Std.bind_ok, decide_eq_true_eq, notWider, ↓reduceIte] at line ⊢ <;>
    split_ifs at line ⊢ <;> (obtain rfl := Result.ok_injective line) <;>
    first | rfl | simp only [window]

/-- The storage view of an owned ring is its vector. -/
theorem loopback_ring_view_length (rb : ring.Ring (alloc.vec.Vec U8)) :
    ((bufLaw vecTcpStorageLaws).view rb.storage).length = rb.storage.val.length := by
  have read := (bufLaw vecTcpStorageLaws).as_ref rb.storage
  change ok rb.storage.slice = ok ((bufLaw vecTcpStorageLaws).view rb.storage) at read
  rw [← Library.ok_inj read]
  rfl

/-- The empty 8192-octet ring of a reached row is well formed. -/
theorem loopback_empty_ring_wf (rb : ring.Ring (alloc.vec.Vec U8))
    (start : rb.start = 0#usize) (len : rb.len = 0#usize)
    (cap : rb.storage.val.length = 8192) :
    RingWf (bufLaw vecTcpStorageLaws) rb := by
  have capacity := (loopback_ring_view_length rb).trans cap
  refine ⟨by rw [capacity]; scalar_tac, by rw [capacity, len]; decide,
    fun _ => by rw [capacity, start]; decide, fun h => by rw [capacity] at h; omega⟩

/-- The native predicted data path on an established loopback row at `at_`
takes the six echo octets at RCV.NXT acknowledging SND.UNA. -/
theorem loopback_echo_predict_data_reached
    {localPort remotePort : U16} {sendSeq recvNext : U64} (pre : LoopbackTcpRow)
    (est : LoopbackEchoReceiveRowFields pre localPort remotePort sendSeq recvNext)
    (host : AppVecTcpHost) (at_ : Usize) (put : Option LoopbackTcpRow → alloc.vec.Vec LoopbackTcpRow)
    (selected : tcpRows.row_mut host.rows at_ = ok (some pre, put))
    (bytes : Slice U8) (pos ack : U32)
    (wire : LoopbackEchoDataWireFields bytes remotePort localPort pos ack)
    (posWire : seq.wire recvNext = ok pos) (ackWire : seq.wire sendSeq = ok ack) :
    ∃ (rx : ring.Ring (alloc.vec.Vec U8)) (next : U64) (wl : U64 × U64),
      next.val = recvNext.val + 6 ∧
      loopbackEchoWindowLine pre.incarnation.send.wl1 pre.incarnation.send.wl2 recvNext sendSeq =
        ok wl ∧
      rx.start = 0#usize ∧ rx.len = 6#usize ∧
      ((bufLaw vecTcpStorageLaws).view rx.storage).length = 8192 ∧
      RingWf (bufLaw vecTcpStorageLaws) rx ∧
      ringBytes (bufLaw vecTcpStorageLaws) rx = loopbackEchoPayload.val ∧
      Tcp.take_predicted vecTcpMemory host at_ bytes pos ack wire.offsetFlagsWindowWord
          wire.checksumWord 5#usize 20#usize (arrive.ACK ||| arrive.PSH) 8192#u16 0#u64 =
        ok (some (.Row at_), { host with rows := put (some (loopbackEchoReceivedRow pre rx next wl)) }) := by
  have keepAlive := est.keepAliveFar
  have recvLow := est.recvBelowShift
  let net : fictionet_proto_tcp.segment.Network :=
    .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address
  have size := wire.size
  -- the checksum over the pseudo header and the 20-octet header
  obtain ⟨pc, pseudo, pcBound⟩ := loopback_v4_pseudo_const
  obtain ⟨pc', pseudo', txSum⟩ := est.txBaseSum
  rw [est.ends] at pseudo'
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
  -- the six octets after the header
  obtain ⟨text, textRun, textEq⟩ : ∃ text : Slice U8,
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) bytes
        { start := 20#usize } = ok text ∧ text = loopbackEchoPayload := by
    obtain ⟨t, ht, htv, _⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := 20#usize } bytes
        (by change 20 ≤ bytes.length; omega))
    refine ⟨t, by simpa only [Slice.index_SliceIndexRangeFromUsizeSliceInst] using ht, ?_⟩
    apply Slice.ext
    rw [htv]
    exact wire.payload
  have rxWf : RingWf (bufLaw vecTcpStorageLaws) pre.recv_buffer :=
    loopback_empty_ring_wf pre.recv_buffer est.recvBufStart est.recvBufLen est.recvBufCap
  have capView : ((bufLaw vecTcpStorageLaws).view pre.recv_buffer.storage).length = 8192 :=
    (loopback_ring_view_length _).trans est.recvBufCap
  obtain ⟨r', sum', copyRun, wf', cap', start', len', sumEq, _, at'⟩ :=
    ring_copy_into_free_spec (bufLaw vecTcpStorageLaws) pre.recv_buffer sumHdr text rxWf
      (by rw [textEq, loopbackEchoPayload_len, capView, est.recvBufLen]; decide)
      (by rw [textEq, loopbackEchoPayload_len]; scalar_tac)
  have holdsAll : CodecMeaning.Holds sum' (TcpSegmentRfc.pseudoBytes net bytes.length ++ bytes.val) := by
    have h := CodecMeaning.holds_foldl text.val _ _ holdsHdr
    have whole : List.take (20#usize : Usize).val bytes.val ++ List.drop 20 bytes.val = bytes.val :=
      List.take_append_drop 20 bytes.val
    rw [← sumEq, List.append_assoc, textEq, ← wire.payload, whole] at h
    exact h
  obtain ⟨v, hv, _⟩ := Library.ok_of_spec (CodecMeaning.value_spec sum')
  have valid : v = 0#u16 :=
    (holds_value_iff_checksumOk net bytes (by omega) (by rw [size]; decide) sum' v holdsAll hv).mpr
      wire.checksum
  -- the window line and RCV.NXT
  obtain ⟨wl, line⟩ : ∃ wl, loopbackEchoWindowLine pre.incarnation.send.wl1
      pre.incarnation.send.wl2 recvNext sendSeq = ok wl := by
    unfold loopbackEchoWindowLine
    simp only [TcpEffect.wire_eq, seq.le32, lift, Std.bind_ok]
    split <;> simp only [Std.bind_ok] <;> exact ⟨_, rfl⟩
  obtain ⟨next, nextRun, nextVal⟩ : ∃ next : U64, recvNext + 6#u64 = ok next ∧
      next.val = recvNext.val + 6 := by
    obtain ⟨n, hn, hv⟩ := Library.ok_of_spec
      (UScalar.add_spec (x := recvNext) (y := 6#u64) (by scalar_tac))
    exact ⟨n, hn, by simpa using hv⟩
  let rx : ring.Ring (alloc.vec.Vec U8) := { r' with len := 6#usize }
  have rxCap : ((bufLaw vecTcpStorageLaws).view rx.storage).length = 8192 := cap'.trans capView
  have rxBytes : ringBytes (bufLaw vecTcpStorageLaws) rx = loopbackEchoPayload.val := by
    have startZero : rx.start.val = 0 := by
      show r'.start.val = 0; rw [start', est.recvBufStart]; rfl
    have pos : 0 < ((bufLaw vecTcpStorageLaws).view rx.storage).val.length :=
      lt_of_lt_of_eq (by decide : 0 < 8192) rxCap.symm
    apply List.ext_getElem?
    intro j
    by_cases small : j < 6
    · unfold ringBytes
      rw [show rx.len.val = 6 from rfl, ringSlice_getElem? pos small, startZero, Nat.zero_add]
      have reach := at' j (by rw [textEq, loopbackEchoPayload_len]; exact small)
      rw [est.recvBufStart, est.recvBufLen, capView] at reach
      rw [show rx.storage = r'.storage from rfl]
      have len' : ((bufLaw vecTcpStorageLaws).view r'.storage).val.length = 8192 := cap'.trans capView
      rw [len', ← textEq]
      simpa using reach
    · have outA : (ringBytes (bufLaw vecTcpStorageLaws) rx).length = 6 := by
        unfold ringBytes; exact ringSlice_length _ _ _ pos
      have outB : loopbackEchoPayload.val.length = 6 := loopbackEchoPayload_len
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  refine ⟨rx, next, wl, nextVal, line, start'.trans est.recvBufStart, rfl, rxCap, ?_, rxBytes, ?_⟩
  · refine ⟨by rw [rxCap]; scalar_tac, by rw [rxCap]; show (6#usize : Usize).val ≤ 8192; scalar_tac,
      fun _ => by rw [rxCap]; change r'.start.val < 8192; rw [start', est.recvBufStart]; decide,
      fun h => by rw [rxCap] at h; omega⟩
  have lenEq : bytes.len = 26#usize := UScalar.eq_of_val_eq (by rw [Slice.len_val, size]; rfl)
  have maxLen : pre.incarnation.tx_max_len = 65515#usize := by
    have run := est.txMaxLen
    rw [est.ends] at run
    have concrete : fictionet_proto_tcp.segment.max_segment_len net = ok 65515#usize := by
      unfold net fictionet_proto_tcp.segment.max_segment_len; rfl
    exact (Result.ok_injective (run.symm.trans concrete))
  have notReached : seq.reached pre.incarnation.timers.wake 0#u64 = ok false := by
    have later := est.wakeLater
    rw [TcpLayerTier1.reached_eq_le_lt]
    have notLe : ¬ pre.incarnation.timers.wake ≤ 0#u64 := by
      intro le; change pre.incarnation.timers.wake.val ≤ 0 at le
      change 0 < pre.incarnation.timers.wake.val at later; omega
    simp [notLe]
  have windowVal : core.num.U64.saturating_sub pre.incarnation.recv.edge recvNext = 8192#u64 := by
    obtain ⟨d, hd, dv⟩ := Library.ok_of_spec (TcpLayerAcceptable.sub0_spec
      pre.incarnation.recv.edge recvNext)
    rw [TcpEffect.sub0_eq] at hd
    rw [Result.ok_injective hd]
    apply UScalar.eq_of_val_eq
    rw [dv, est.recvEdge]
    simp
  have ringRoom : ring.Ring.room bRef bMut pre.recv_buffer = ok 8192#usize := by
    have read : bRef.as_ref pre.recv_buffer.storage = ok pre.recv_buffer.storage.slice := rfl
    have cap : pre.recv_buffer.storage.slice.len = 8192#usize :=
      UScalar.eq_of_val_eq (by rw [Slice.len_val]; exact est.recvBufCap)
    obtain ⟨n, hn, hv⟩ := Library.ok_of_spec
      (Usize.sub_spec (x := 8192#usize) (y := 0#usize) (by scalar_tac))
    unfold ring.Ring.room
    rw [read, Std.bind_ok, cap, est.recvBufLen]
    change ((8192#usize : Usize) - 0#usize : Result Usize) = ok 8192#usize
    rw [hn]; congr 1; apply UScalar.eq_of_val_eq; simpa using hv
  have cast8192 : UScalar.cast .U64 (8192#usize : Usize) = 8192#u64 := by
    apply UScalar.eq_of_val_eq; rw [TcpLayerArrive.cast_usize_u64]; rfl
  have cast6 : UScalar.cast .U64 (6#usize : Usize) = 6#u64 := by
    apply UScalar.eq_of_val_eq; rw [TcpLayerArrive.cast_usize_u64]; rfl
  have high : recvNext >>> 61#i32 = ok 0#u64 := by
    obtain ⟨q, hq, hqv, _⟩ := Library.ok_of_spec
      (UScalar.ShiftRight_IScalar_spec recvNext 61#i32 (by decide) (by decide))
    rw [hq]
    congr 1
    apply UScalar.eq_of_val_eq
    rw [hqv]
    change recvNext.val >>> 61 = 0
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt recvLow
  have textLen : (26#usize : Usize) - 20#usize = ok 6#usize := by
    obtain ⟨n, hn, hv⟩ := Library.ok_of_spec
      (Usize.sub_spec (x := 26#usize) (y := 20#usize) (by scalar_tac))
    rw [hn]; congr 1; apply UScalar.eq_of_val_eq; simpa using hv
  have windowVal' : core.num.U64.saturating_sub pre.incarnation.recv.edge pre.incarnation.recv.next =
      8192#u64 := by rw [est.recvNextEq]; exact windowVal
  have advertised : (core.convert.num.FromU64U16.from 8192#u16 <<< pre.incarnation.agreed.send_shift) =
      ok 8192#u64 := by
    rw [est.sendShift]
    obtain ⟨n, shift, val⟩ := Library.ok_of_spec
      (U64.ShiftLeft_spec (core.convert.num.FromU64U16.from 8192#u16) 0#u8 (by decide))
    rw [shift]
    congr 1
    apply UScalar.eq_of_val_eq
    rw [val.1]
    change (8192 : Nat) <<< 0 % U64.size = 8192
    rw [Nat.shiftLeft_zero, Nat.mod_eq_of_lt (by scalar_tac)]
  have lenSix : r'.len + 6#usize = ok 6#usize := by
    rw [len', est.recvBufLen]
    obtain ⟨n, hn, hv⟩ := Library.ok_of_spec
      (Usize.add_spec (x := 0#usize) (y := 6#usize) (by scalar_tac))
    rw [hn]; congr 1; apply UScalar.eq_of_val_eq; simpa using hv
  have notLater : ¬ (0#u64 : U64) > pre.now := by rw [est.now]; decide
  rw [lenEq] at h20
  rw [TcpEffect.Tcp.take_predicted_eq, selected, Std.bind_ok]
  simp only [Std.uncurry_apply_pair, est.state, est.sendFin, est.idle, Std.bind_ok, est.recvNextEq,
    posWire, notReached, lenEq, maxLen, est.earlyLen, keepAlive, est.sendWindow, est.stampsOff,
    decide_true, decide_false, Bool.true_and, Bool.and_true, Bool.not_false, ↓reduceIte,
    show ¬ (5#usize : Usize) = 8#usize by decide, show (26#usize : Usize) ≤ 65515#usize by decide,
    show (8192#u64 : U64) > 0#u64 by decide, show (8192#u16 : U16) > 0#u16 by decide]
  simp only [Bool.false_eq_true, not_false_eq_true, decide_true, ↓reduceIte, lift, Std.bind_ok,
    h20, h22, h24, h26, h28, hTotal, textLen, show (6#usize : Usize) > 0#usize by decide,
    est.sendUna, est.sendMax, ackWire, conn.Conn.receive_window, TcpEffect.sub0_eq, windowVal,
    conn.Conn.room, ringRoom, cast8192, cast6, high, hSumHdr, textRun, copyRun,
    hv, valid, le_refl, bne_self_eq_false, Bool.and_true, Bool.true_and]
  simp only [windowVal', windowVal, show (6#u64 : U64) ≤ 8192#u64 by decide, decide_true, Bool.and_true,
    ↓reduceIte, Std.uncurry_apply_pair, hv, valid, bne_self_eq_false, Bool.false_eq_true, Std.bind_ok,
    notLater, advertised, TcpLayerTopDataTakePredictedRow.ite_ok, loopback_echo_update_window, line,
    len', lenSix, est.recvBufLen, est.recvNextEq, nextRun, arrive.Conn.text_taken, est.ackDelayZero,
    lift]
  rw [loopback_echo_update_window (wl := wl)]
  rotate_left
  · rfl
  · exact line
  simp only [Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte, est.ackDelayZero, decide_true,
    Bool.true_or, est.recvNextEq, nextRun, len', lenSix, est.recvBufLen]
  have add06 : ((0#usize : Usize) + 6#usize : Result Usize) = ok 6#usize := by
    obtain ⟨n, hn, hv⟩ := Library.ok_of_spec
      (Usize.add_spec (x := 0#usize) (y := 6#usize) (by scalar_tac))
    rw [hn]; congr 1; apply UScalar.eq_of_val_eq; simpa using hv
  have agreedEq : ({ pre.incarnation.agreed with stamps := .Off } : conn.Agreed) =
      pre.incarnation.agreed := by rw [← est.stampsOff]
  simp only [Bool.false_eq_true, ↓reduceIte, add06, Std.bind_ok, est.recvNextEq, nextRun,
    loopbackEchoReceivedRow, rx, est.state, est.idle, est.sendFin, est.sendUna, est.sendMax,
    est.sendWindow, keepAlive, maxLen, agreedEq, start']
  by_cases wider : (8192#u64 : U64) > pre.incarnation.send.max_window <;>
    simp only [wider, ↓reduceIte]
  all_goals simp only [Std.uncurry, Std.bind_ok, est.recvNextEq, nextRun]


/-- The predicted data path on the anchor's established row fields, given the
two native guards the anchor does not record. -/
theorem loopback_echo_predict_data
    {localPort remotePort : U16} {sendSeq recvNext : U64} (pre : LoopbackTcpRow)
    (est : LoopbackTcpEstablishedRowFields pre localPort remotePort sendSeq recvNext)
    (keepAlive : pre.incarnation.last_keep_alive = seq.FAR)
    (recvLow : recvNext.val < 2 ^ 61)
    (host : AppVecTcpHost) (at_ : Usize) (put : Option LoopbackTcpRow → alloc.vec.Vec LoopbackTcpRow)
    (selected : tcpRows.row_mut host.rows at_ = ok (some pre, put))
    (bytes : Slice U8) (pos ack : U32)
    (wire : LoopbackEchoDataWireFields bytes remotePort localPort pos ack)
    (posWire : seq.wire recvNext = ok pos) (ackWire : seq.wire sendSeq = ok ack) :
    ∃ (rx : ring.Ring (alloc.vec.Vec U8)) (next : U64) (wl : U64 × U64),
      next.val = recvNext.val + 6 ∧
      loopbackEchoWindowLine pre.incarnation.send.wl1 pre.incarnation.send.wl2 recvNext sendSeq =
        ok wl ∧
      rx.start = 0#usize ∧ rx.len = 6#usize ∧
      ((bufLaw vecTcpStorageLaws).view rx.storage).length = 8192 ∧
      RingWf (bufLaw vecTcpStorageLaws) rx ∧
      ringBytes (bufLaw vecTcpStorageLaws) rx = loopbackEchoPayload.val ∧
      Tcp.take_predicted vecTcpMemory host at_ bytes pos ack wire.offsetFlagsWindowWord
          wire.checksumWord 5#usize 20#usize (arrive.ACK ||| arrive.PSH) 8192#u16 0#u64 =
        ok (some (.Row at_), { host with rows := put (some (loopbackEchoReceivedRow pre rx next wl)) }) :=
  loopback_echo_predict_data_reached pre (.of_established est keepAlive recvLow) host at_ put selected
    bytes pos ack wire posWire ackWire

private theorem echo_rows_at (v : alloc.vec.Vec LoopbackTcpRow) (idx : Usize) :
    tcpRows.row v idx = ok v.slice.val[idx.val]? := by
  change layer.Rows.Blanket.row (alloc.vec.Vec.Insts.CoreConvertAsRefSlice LoopbackTcpRow)
    (alloc.vec.Vec.Insts.CoreConvertAsMutSlice LoopbackTcpRow) v idx = ok v.slice.val[idx.val]?
  unfold layer.Rows.Blanket.row
  rw [show (alloc.vec.Vec.Insts.CoreConvertAsRefSlice LoopbackTcpRow).as_ref v = ok v.slice from rfl,
    Std.bind_ok]
  rfl

/-- On the two- or three-row loopback table only the server row and the client
row can answer a segment as its connection: the third row listens. -/
private theorem echo_connection_rows {server client row : LoopbackTcpRow}
    {extra : Option LoopbackTcpRow} {net : fictionet_proto_tcp.segment.Network} {sp dp : U16}
    {i : Usize}
    (listen : ∀ r, extra = some r → r.incarnation.state = .Listen)
    (found : tcpRows.row (loopbackTcpRowsOf server client extra) i = ok (some row))
    (matched : TcpLayerTopHandshakeSpecs.MatchesPeerConn row net sp dp) :
    (i = 0#usize ∧ row = server) ∨ (i = 1#usize ∧ row = client) := by
  rw [echo_rows_at] at found
  have listOf : (loopbackTcpRowsOf server client extra).slice.val =
      server :: client :: extra.toList := by
    cases extra <;> rfl
  rw [listOf] at found
  have read := Result.ok_injective found
  obtain ⟨k, hk⟩ : ∃ k, i.val = k := ⟨_, rfl⟩
  rw [hk] at read
  rcases k with _ | _ | k
  · exact Or.inl ⟨UScalar.eq_of_val_eq hk, (Option.some.inj read).symm⟩
  · exact Or.inr ⟨UScalar.eq_of_val_eq hk, (Option.some.inj read).symm⟩
  · exfalso
    cases extra with
    | none => simp at read
    | some r =>
      rcases k with _ | k
      · have same : r = row := by simpa using read
        have state := listen r rfl
        have four := matched.1
        rw [← same] at four
        simp only [conn.Conn.state, state] at four
        exact four
      · simp at read

private theorem echo_one_connection {server client : LoopbackTcpRow}
    {extra : Option LoopbackTcpRow}
    (distinct : server.incarnation.ends ≠ client.incarnation.ends)
    (listen : ∀ r, extra = some r → r.incarnation.state = .Listen)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) :
    TcpLayerFlow.OneConnection vecTcpMemory (loopbackTcpRowsOf server client extra) net sp dp := by
  intro i j hi hj
  obtain ⟨ri, hri, mi⟩ := TcpLayerFlow.conn_row_of_answers hi
  obtain ⟨rj, hrj, mj⟩ := TcpLayerFlow.conn_row_of_answers hj
  have same := TcpLayerFlow.ends_eq_of_matches_conn mi mj
  rcases echo_connection_rows listen hri mi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases echo_connection_rows listen hrj mj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact False.elim (distinct same)
  · exact False.elim (distinct same.symm)
  · rfl

private theorem echo_find_server (host : AppVecTcpHost) (server client : LoopbackTcpRow)
    (extra : Option LoopbackTcpRow) {serverPort clientPort : U16}
    (rows : host.rows = loopbackTcpRowsOf server client extra)
    (state : server.incarnation.state = .Established)
    (ends : server.incarnation.ends =
      { network := .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address,
        local_port := serverPort, remote_port := clientPort }) :
    Tcp.find_for vecTcpMemory host (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
      clientPort serverPort = ok (some 0#usize) := by
  refine (TcpLayerFindFor.find_for_effect (mem := vecTcpMemory) host
    (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) clientPort serverPort
    (some 0#usize)).mpr ?_
  refine ⟨_, by rw [rows]; exact loopbackTcpRowsOf_count _ _ _, ?_⟩
  refine TcpLayerFindFor.Picks.connection (i := 0#usize) (by cases extra <;> simp) ?_ ?_
  · refine Or.inr ⟨server, by rw [rows]; exact loopbackTcpRowsOf_row0 _ _ _, ?_⟩
    rw [TcpEffect.matches_peer_eq, state, Std.bind_ok, Std.uncurry_apply_pair,
      ite_eq_right (by decide : ¬ false = true), ends]
    simp
  · intro j hj
    exact (Nat.not_lt_zero j.val hj).elim

private theorem echo_header_size : (5#usize * 4#usize : Result Usize) = ok 20#usize := by
  obtain ⟨n, run, val⟩ := Library.ok_of_spec
    (Usize.mul_spec (x := 5#usize) (y := 4#usize) (by scalar_tac))
  rwa [show n = 20#usize from UScalar.eq_of_val_eq (by simpa using val)] at run

/-- The readable front of a ring holding exactly the six echo octets from
offset zero is those octets, with an empty second run. -/
theorem loopback_echo_ready_of (row : LoopbackTcpRow)
    (start : row.recv_buffer.start = 0#usize) (len : row.recv_buffer.len = 6#usize)
    (cap : ((bufLaw vecTcpStorageLaws).view row.recv_buffer.storage).length = 8192)
    (wf : RingWf (bufLaw vecTcpStorageLaws) row.recv_buffer)
    (held : ringBytes (bufLaw vecTcpStorageLaws) row.recv_buffer = loopbackEchoPayload.val) :
    ∃ empty : Slice U8, empty.length = 0 ∧
      stream.ready_of bRef bMut eRef eMut row = ok (loopbackEchoPayload, empty) := by
  obtain ⟨a, b, run, joined⟩ := ring_front_spec (bufLaw vecTcpStorageLaws) row.recv_buffer wf
  have shape := (TcpEffect.front_effect bRef bMut row.recv_buffer row.recv_buffer.len (a, b)).mp run
  have emptyB : b.val = [] := by
    cases shape with
    | empty _ zero => rw [len] at zero; cases zero
    | whole => rfl
    | @split sv stop over hd tl view _ stopAt past _ _ _ =>
      exfalso
      have read : bRef.as_ref row.recv_buffer.storage =
          ok ((bufLaw vecTcpStorageLaws).view row.recv_buffer.storage) := by
        have read := (bufLaw vecTcpStorageLaws).as_ref row.recv_buffer.storage
        change ok row.recv_buffer.storage.slice = _ at read
        exact read
      rw [read] at view
      cases Result.ok_injective view
      rw [start, len] at stopAt
      obtain ⟨n, hn, hv⟩ := Library.ok_of_spec
        (Usize.add_spec (x := 0#usize) (y := 6#usize) (by scalar_tac))
      rw [hn] at stopAt
      have stopVal : stop.val = 6 := by
        rw [← Result.ok_injective stopAt]; simpa using hv
      apply past
      have lenVal := Slice.len_val ((bufLaw vecTcpStorageLaws).view row.recv_buffer.storage)
      have capVal := cap
      unfold Slice.length at capVal
      show stop.val ≤ (Slice.len _).val
      omega
  refine ⟨b, by simp [Slice.length, emptyB], ?_⟩
  rw [TcpEffect.ready_of_eq]
  unfold user.Conn.readable
  rw [run]
  have front : a = loopbackEchoPayload :=
    Slice.ext a loopbackEchoPayload (by rw [← held, ← joined, emptyB, List.append_nil])
  rw [front]

/-- The native TCP receive call consumes the peer's exact six-byte PSH|ACK at
its SND.NXT on an established server row 0 of a two- or three-row table given
only the fields the native path reads, and writes only that row plus the native
flow-table filing; when the table already files the segment's connection, the
flow table is unchanged too. -/
theorem loopback_echo_server_take_data_reached
    {serverPort clientPort : U16} {serverSeq clientSeq : U64}
    (server client : LoopbackTcpRow) (extra : Option LoopbackTcpRow)
    (rf : LoopbackEchoReceiveRowFields server serverPort clientPort serverSeq clientSeq)
    (listen : ∀ r, extra = some r → r.incarnation.state = .Listen)
    (distinct : server.incarnation.ends ≠ client.incarnation.ends)
    (host : AppVecTcpHost)
    (rows : host.rows = loopbackTcpRowsOf server client extra)
    (clock : host.clock = 0#u64)
    (cookie : host.cookie_sent_at = none)
    (bytes : Slice U8) (pos ack : U32)
    (posWire : seq.wire clientSeq = ok pos) (ackWire : seq.wire serverSeq = ok ack)
    (encoded : TcpSegmentRfc.tb bytes.val =
      TcpProtoSpec.WireRoundTrip.encode
        (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
        (loopbackEchoDataSpec clientPort serverPort pos ack)) :
    ∃ (rx : ring.Ring (alloc.vec.Vec U8)) (next : U64) (wl : U64 × U64) (flows : _),
      next.val = clientSeq.val + 6 ∧
      loopbackEchoWindowLine server.incarnation.send.wl1 server.incarnation.send.wl2
        clientSeq serverSeq = ok wl ∧
      rx.start = 0#usize ∧ rx.len = 6#usize ∧
      ((bufLaw vecTcpStorageLaws).view rx.storage).length = 8192 ∧
      RingWf (bufLaw vecTcpStorageLaws) rx ∧
      ringBytes (bufLaw vecTcpStorageLaws) rx = loopbackEchoPayload.val ∧
      Tcp.take_with_mtu vecTcpMemory host (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
          bytes .Taken false 0#u64 host.device_mtu =
        ok (.Row 0#usize, { host with
          rows := loopbackTcpRowsOf (loopbackEchoReceivedRow server rx next wl) client extra
          flows := flows }) ∧
      (∀ i, Tcp.find_filed vecTcpMemory host (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
          clientPort serverPort = ok (some i) → flows = host.flows) ∧
      ∃ empty : Slice U8, empty.length = 0 ∧
        stream.ready_of bRef bMut eRef eMut (loopbackEchoReceivedRow server rx next wl) =
          ok (loopbackEchoPayload, empty) := by
  let net : fictionet_proto_tcp.segment.Network :=
    .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address
  have est := rf
  obtain ⟨wire⟩ := loopback_echo_data_wire_fields clientPort serverPort pos ack bytes encoded
  obtain ⟨put, selected, putEq⟩ := loopbackTcpRowsOf_row_mut0 server client extra
  rw [← rows] at selected
  obtain ⟨rx, next, wl, nextVal, line, rxStart, rxLen, rxCap, rxWf, rxBytes, predicted⟩ :=
    loopback_echo_predict_data_reached server est host 0#usize put selected
      bytes pos ack wire posWire ackWire
  obtain ⟨n, count⟩ : ∃ n, tcpRows.count host.rows = ok n := by
    rw [rows]; exact ⟨_, loopbackTcpRowsOf_count _ _ _⟩
  have chosen := echo_find_server host server client extra rows est.state est.ends
  let written : AppVecTcpHost := { host with rows := put (some (loopbackEchoReceivedRow server rx next wl)) }
  obtain ⟨host', filed⟩ := TcpLayerFlow.afterPredicted_ok vecTcpStorageLaws.rows count written
    net clientPort serverPort 0#usize (.Row 0#usize)
  have result := TcpLayerFlow.afterPredicted_flows filed
  refine ⟨rx, next, wl, host'.flows, nextVal, line, rxStart, rxLen, rxCap, rxWf, rxBytes, ?_, ?_,
    loopback_echo_ready_of _ rxStart rxLen rxCap rxWf rxBytes⟩
  rotate_left
  · intro i found
    have after := filed
    unfold TcpLayerFlow.afterPredicted at after
    rw [found, Std.bind_ok] at after
    rw [← Result.ok_injective after]
  have size := wire.size
  have hSize : Slice.len bytes = 26#usize :=
    UScalar.eq_of_val_eq (by rw [Slice.len_val, size]; rfl)
  have long : fictionet_proto_tcp.segment.FIXED_LEN ≤ Slice.len bytes := by
    rw [hSize]; unfold fictionet_proto_tcp.segment.FIXED_LEN; decide
  have noSyn : (arrive.ACK ||| arrive.PSH) &&& arrive.SYN = 0#u8 := by
    unfold arrive.ACK arrive.PSH arrive.SYN; decide
  have long20 : (20#usize : Usize) ≤ 26#usize := by decide
  have pureAck : (arrive.ACK ||| arrive.PSH) &&&
      (arrive.SYN ||| arrive.RST ||| arrive.FIN ||| arrive.URG ||| arrive.ECE ||| arrive.CWR |||
        arrive.ACK) = arrive.ACK := by
    unfold arrive.ACK arrive.PSH arrive.SYN arrive.RST arrive.FIN arrive.URG arrive.ECE arrive.CWR
    decide
  rw [TcpEffect.Tcp.take_with_mtu_no_cookie _ _ _ _ _ _ _ _ long wire.byteFlags noSyn cookie,
    TcpLayerTakeWithCe.take_with_ce_eq,
    TcpLayerFlow.take_by_find_for vecTcpStorageLaws.rows ⟨_, count⟩ net
      (by rw [rows]; exact echo_one_connection distinct listen net)]
  unfold TcpLayerFlow.takeWith TcpLayerFlow.takeAfterClock
  simp only [loopback_step_clock_zero host clock, Std.bind_ok, lift, hSize, long20, ↓reduceIte,
    wire.ports, wire.sourceShift, wire.source, wire.destination, wire.sequence, wire.acknowledgment,
    wire.flagsWindow, wire.offsetShift, wire.flagsShift, wire.offset, wire.flags, wire.window,
    wire.sum, echo_header_size, pureAck, Bool.true_or, Bool.and_true, Bool.true_and, decide_true]
  unfold TcpLayerFlow.scanPredicted
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [chosen, Std.bind_ok]
  simp only [predicted, Std.bind_ok, Std.uncurry_apply_pair]
  rw [filed, Std.bind_ok, result]
  simp only [written, putEq]

/-- The native TCP receive call consumes the peer's exact six-byte PSH|ACK at
its reached SND.NXT on the reached server row, and writes only that row plus
the native flow-table filing; when the table already files the segment's
connection, the flow table is unchanged too. -/
theorem loopback_echo_server_take_data
    {serverPort clientPort : U16} {tail : LoopbackListenerReplenishTail serverPort}
    (a : LoopbackTcpEstablishedPairAnchor serverPort clientPort tail)
    (keepAlive : a.serverRow0.incarnation.last_keep_alive = seq.FAR)
    (recvLow : a.clientSeq0.val < 2 ^ 61)
    (host : AppVecTcpHost) (client : LoopbackTcpRow)
    (rows : host.rows = loopbackTcpRowsOf a.serverRow0 client tail.extraRow)
    (clientEnds : client.incarnation.ends = a.clientRow0.incarnation.ends)
    (clock : host.clock = 0#u64)
    (cookie : host.cookie_sent_at = none)
    (bytes : Slice U8) (pos ack : U32)
    (posWire : seq.wire a.clientSeq0 = ok pos) (ackWire : seq.wire a.serverSeq0 = ok ack)
    (encoded : TcpSegmentRfc.tb bytes.val =
      TcpProtoSpec.WireRoundTrip.encode
        (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
        (loopbackEchoDataSpec clientPort serverPort pos ack)) :
    ∃ (rx : ring.Ring (alloc.vec.Vec U8)) (next : U64) (wl : U64 × U64) (flows : _),
      next.val = a.clientSeq0.val + 6 ∧
      loopbackEchoWindowLine a.serverRow0.incarnation.send.wl1 a.serverRow0.incarnation.send.wl2
        a.clientSeq0 a.serverSeq0 = ok wl ∧
      rx.start = 0#usize ∧ rx.len = 6#usize ∧
      ((bufLaw vecTcpStorageLaws).view rx.storage).length = 8192 ∧
      RingWf (bufLaw vecTcpStorageLaws) rx ∧
      ringBytes (bufLaw vecTcpStorageLaws) rx = loopbackEchoPayload.val ∧
      Tcp.take_with_mtu vecTcpMemory host (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
          bytes .Taken false 0#u64 host.device_mtu =
        ok (.Row 0#usize, { host with
          rows := loopbackTcpRowsOf (loopbackEchoReceivedRow a.serverRow0 rx next wl) client
            tail.extraRow
          flows := flows }) ∧
      (∀ i, Tcp.find_filed vecTcpMemory host (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
          clientPort serverPort = ok (some i) → flows = host.flows) ∧
      ∃ empty : Slice U8, empty.length = 0 ∧
        stream.ready_of bRef bMut eRef eMut (loopbackEchoReceivedRow a.serverRow0 rx next wl) =
          ok (loopbackEchoPayload, empty) := by
  have listen : ∀ r, tail.extraRow = some r → r.incarnation.state = .Listen := by
    intro r h
    cases tail with
    | fullUnarmed => cases h
    | withRearm listenRow _ _ hState => cases h; exact hState
  have distinct : a.serverRow0.incarnation.ends ≠ client.incarnation.ends := by
    intro same
    rw [a.serverEst.ends, clientEnds, a.clientEst.ends] at same
    exact a.portsNe (congrArg conn.Ends.local_port same)
  exact loopback_echo_server_take_data_reached a.serverRow0 client tail.extraRow
    (.of_established a.serverEst keepAlive recvLow) listen distinct host rows clock cookie
    bytes pos ack posWire ackWire encoded

#print axioms loopback_echo_predict_data_reached
#print axioms loopback_echo_predict_data
#print axioms loopback_echo_ready_of
#print axioms loopback_echo_server_take_data_reached
#print axioms loopback_echo_server_take_data

end StackGlue.Poll
