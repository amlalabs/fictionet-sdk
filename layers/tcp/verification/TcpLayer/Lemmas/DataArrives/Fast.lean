import TcpLayer.Lemmas.DataArrives.Statement
import TcpLayer.Lemmas.Data.Ring.RingCopyIntoFreeSpec
import TcpLayer.Lemmas.Data.Take.Predicted.Ring
import TcpLayer.Effect.Arrive.TextTaken
import TcpLayer.Effect.Arrive.UpdateWindowScaled
import TcpLayer.Effect.Tcp.TakePredicted
import TcpLayer.Effect.Conn.Room
import TcpLayer.Effect.Ring.Room
import TcpLayer.Effect.Conn.Unsent
import TcpLayer.Lemmas.PureAck.RowStepsParts

/-! # Header prediction takes a segment with text

`predicted_takes_data`: on an ESTABLISHED row with RCV.NXT below 2^61, SND.FIN unset, the segment
at RCV.NXT acknowledging SND.UNA with text that fits the window and the free buffer, and a
checksum that folds to zero, `take_predicted` writes the row back as `DataTaken` says. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerPureAck TcpLayerTopDataRing
open TcpLayerAcceptable (ok_of_spec)

set_option autoImplicit false

namespace TcpLayerDataArrives

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

local notation "rowOps" => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- `textTaken` reads only the ACK delay, the clock, the count of unacknowledged segments, the
timers and the owed flag: two rows that agree on them get the same owed flag and timers. -/
theorem textTaken_reads {B E : Type} {x y : conn.Conn B E}
    (settings : x.settings = y.settings) (now : x.now = y.now)
    (unacked : x.incarnation.recv.unacknowledged = y.incarnation.recv.unacknowledged)
    (timers : x.incarnation.timers = y.incarnation.timers)
    (owed : x.incarnation.ack_owed = y.incarnation.ack_owed) :
    (TcpEffect.textTaken x).incarnation.ack_owed = (TcpEffect.textTaken y).incarnation.ack_owed ∧
      (TcpEffect.textTaken x).incarnation.timers = (TcpEffect.textTaken y).incarnation.timers := by
  have e1 : x.settings.ack_delay_ms = y.settings.ack_delay_ms := by rw [settings]
  have e2 : TcpEffect.textTakenUnacked x = TcpEffect.textTakenUnacked y := by
    unfold TcpEffect.textTakenUnacked; rw [unacked]
  have e3 : x.incarnation.timers.ack = y.incarnation.timers.ack := by rw [timers]
  unfold TcpEffect.textTaken
  simp only [e1, e2, now, e3]
  split_ifs <;> simp only [owed, timers, and_self]

/-- The row TCP writes back is `textTaken` of a row `y` that changed only the fields
`DataTaken` names, with `owes` set to anything. -/
theorem taken_of_row (laws : TcpStorageLaws mem) {b y : conn.Conn Bf Rn} {text : List U8}
    {window : U16} {clock : U64} (o : Bool)
    (frame : y = { b with
      now := y.now, recovery_exit := y.recovery_exit, changed := y.changed, owes := y.owes,
      recv_buffer := y.recv_buffer,
      incarnation := { b.incarnation with
        has_rx_ack_window := y.incarnation.has_rx_ack_window,
        last_rx_ack_window := y.incarnation.last_rx_ack_window, timers := y.incarnation.timers,
        send := { b.incarnation.send with
          max_window := y.incarnation.send.max_window, window := y.incarnation.send.window,
          wl1 := y.incarnation.send.wl1, wl2 := y.incarnation.send.wl2,
          taken := y.incarnation.send.taken, edge := y.incarnation.send.edge },
        recv := { b.incarnation.recv with next := y.incarnation.recv.next } } })
    (timers : y.incarnation.timers = (started b y clock).incarnation.timers)
    (now : y.now = rowTime b clock) (changed : y.changed = true)
    (next : y.recv.next.val = b.recv.next.val + text.length)
    (bytes : ringBytes (bufLaw laws) y.recv_buffer = ringBytes (bufLaw laws) b.recv_buffer ++ text)
    (ring : RingWf (bufLaw laws) y.recv_buffer)
    (storage : ((bufLaw laws).view y.recv_buffer.storage).length =
      ((bufLaw laws).view b.recv_buffer.storage).length)
    (newer : TcpEffect.updateWindowNewer b b.recv.next b.send.una = true →
      y.send.window.val = window.val * 2 ^ b.agreed.send_shift.val ∧
        y.send.wl1 = b.recv.next ∧ y.send.wl2 = b.send.una)
    (older : TcpEffect.updateWindowNewer b b.recv.next b.send.una = false →
      y.send.window = b.send.window ∧ y.send.wl1 = b.send.wl1 ∧ y.send.wl2 = b.send.wl2) :
    DataTaken laws b text window clock { TcpEffect.textTaken y with owes := o } := by
  have tf := TcpEffect.textTaken_frame y
  have reads := textTaken_reads (x := y) (y := started b y clock)
    (by rw [frame]; rfl) now (by rw [frame]; rfl) timers (by rw [frame]; rfl)
  have unacked : TcpEffect.textTakenUnacked y = TcpEffect.textTakenUnacked b := by
    unfold TcpEffect.textTakenUnacked; rw [frame]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tf]
    generalize TcpEffect.textTaken y = z
    rw [frame]
  · rw [tf]; exact now
  · rw [tf]; exact changed
  · rw [tf]; exact next
  · rw [tf]; exact bytes
  · rw [tf]; exact ring
  · rw [tf]; exact storage
  · rw [tf]; exact newer
  · rw [tf]; exact older
  · have same : started b { TcpEffect.textTaken y with owes := o } clock = started b y clock := by
      rw [tf]; rfl
    rw [same]
    refine ⟨reads.1, reads.2, ?_⟩
    rw [tf]; exact unacked

theorem predicted_takes_data (laws : TcpStorageLaws mem) {t : Tcp M Bf Rn Rw Ow} {i : Usize}
    {b : conn.Conn Bf Rn} {put : Option (conn.Conn Bf Rn) → Rw} {bytes : Slice U8}
    {seqWire ackWire w3 w4 : U32} {flags : U8} {window : U16} {clock : U64}
    (row : (rowOps).row_mut t.rows i = ok (some b, put))
    (state : b.state = .Established) (fin : b.send.fin = .None) (idle : b.idle = .Off)
    (keepAlive : b.last_keep_alive = seq.FAR) (early : b.early.len = 0#usize)
    (stamps : b.agreed.stamps = .Off) (sending : 0 < b.send.window.val) (opened : 0 < window.val)
    (awake : seq.reached b.incarnation.timers.wake clock = ok false)
    (at_ : seq.wire b.recv.next = ok seqWire) (acked : seq.wire b.send.una = ok ackWire)
    (unaMax : b.send.una.val ≤ b.send.max.val) (short : bytes.length ≤ b.tx_max_len.val)
    (shift : b.agreed.send_shift.val ≤ 14)
    (low : b.recv.next.val < 2 ^ 61) (recvRing : RingWf (bufLaw laws) b.recv_buffer)
    (long : 20 < bytes.length)
    (fitsWindow : bytes.length - 20 ≤ b.recv.edge.val - b.recv.next.val)
    (fitsRoom : bytes.length - 20 ≤ ((bufLaw laws).view b.recv_buffer.storage).length - b.recv_buffer.len.val)
    {i20 i22 i24 i26 i28 total : U64} {sum : fictionet_codec.checksum.Internet}
    (a20 : b.tx_base_sum + UScalar.cast .U64 (Slice.len bytes) = ok i20)
    (a22 : i20 + core.convert.num.FromU64U32.from seqWire = ok i22)
    (a24 : i22 + core.convert.num.FromU64U32.from ackWire = ok i24)
    (a26 : i24 + core.convert.num.FromU64U32.from w3 = ok i26)
    (a28 : i26 + core.convert.num.FromU64U32.from w4 = ok i28)
    (aTotal : i28 + 0#u64 = ok total)
    (sumRun : fictionet_codec.checksum.Internet.of_total total = ok sum)
    (zero : fictionet_codec.checksum.Internet.value ((bytes.val.drop 20).foldl CodecMeaning.ibyte sum) = ok 0#u16) :
    ∃ a, Tcp.take_predicted mem t i bytes seqWire ackWire w3 w4 5#usize 20#usize flags window clock =
      ok (some (.Row i), { t with rows := put (some a) }) ∧
      DataTaken laws b (bytes.val.drop 20) window clock a := by
  rw [TcpEffect.Tcp.take_predicted_eq, row, bind_ok]
  have lenLe : Slice.len bytes ≤ b.incarnation.tx_max_len := by
    show (Slice.len bytes).val ≤ _; rw [Slice.len_val]; exact short
  have st : b.incarnation.state = .Established := state
  have fn : b.incarnation.send.fin = .None := fin
  have il : b.incarnation.idle = .Off := idle
  have sp : b.incarnation.agreed.stamps = .Off := stamps
  have ka : decide (b.incarnation.last_keep_alive = seq.FAR) = true := decide_eq_true keepAlive
  have el : decide (b.early.len = 0#usize) = true := decide_eq_true early
  have sw : b.incarnation.send.window > 0#u64 := sending
  have ow : window > 0#u16 := opened
  have agreedEq : ({ b.incarnation.agreed with stamps := conn.Stamps.Off } : conn.Agreed) = b.incarnation.agreed := by
    rw [← sp]
  have noOpt : (5#usize = 8#usize) = False := by simp
  -- the text and its bounds
  obtain ⟨text, textRun, textVal, -⟩ := ok_of_spec (UScalar.sub_spec (x := Slice.len bytes) (y := 20#usize)
    (by rw [Slice.len_val]; show 20 ≤ bytes.length; omega))
  have textPos : text > 0#usize := by
    show 0 < text.val; rw [textVal, Slice.len_val]; show 0 < bytes.length - 20; omega
  have textLen : text.val = bytes.length - 20 := by rw [textVal, Slice.len_val]; rfl
  obtain ⟨room, roomRun, roomVal, -⟩ := ok_of_spec (UScalar.sub_spec
    (x := Slice.len ((bufLaw laws).view b.recv_buffer.storage)) (y := b.recv_buffer.len)
    (by rw [Slice.len_val]; exact recvRing.2.1))
  obtain ⟨hi, hiRun, hiVal, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec b.incarnation.recv.next 61#i32
    (by decide) (by decide))
  have hiZero : hi = 0#u64 := by
    apply UScalar.eq_of_val_eq
    rw [hiVal, Nat.shiftRight_eq_div_pow]
    show b.incarnation.recv.next.val / 2 ^ 61 = 0
    exact Nat.div_eq_of_lt low
  have windowFits : UScalar.cast .U64 text ≤ core.num.U64.saturating_sub b.incarnation.recv.edge b.incarnation.recv.next := by
    show (UScalar.cast .U64 text).val ≤ (core.num.U64.saturating_sub _ _).val
    rw [TcpLayerArrive.cast_usize_u64, Library.u64_saturating_sub_val, textLen]
    exact fitsWindow
  have roomFits : UScalar.cast .U64 text ≤ UScalar.cast .U64 room := by
    show (UScalar.cast .U64 text).val ≤ (UScalar.cast .U64 room).val
    rw [TcpLayerArrive.cast_usize_u64, TcpLayerArrive.cast_usize_u64, roomVal, Slice.len_val, textLen]
    exact fitsRoom
  simp only [uncurry_apply_pair, st, fn, il, sp, at_, awake, bind_ok, lenLe, el, ka, sw, ow,
    decide_true, Bool.true_and, Bool.and_true, ↓reduceIte, noOpt,
    Bool.false_eq_true, not_false_eq_true, lift, a20, a22, a24, a26, a28, aTotal, textRun, textPos,
    acked, conn.Conn.room_eq, TcpEffect.room_lawful (bufLaw laws), roomRun, hiRun, hiZero]
  have windowRun : ∀ x : conn.Conn Bf Rn, conn.Conn.receive_window mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst x =
      ok (core.num.U64.saturating_sub x.incarnation.recv.edge x.incarnation.recv.next) := fun _ => rfl
  have unaLe : b.incarnation.send.una ≤ b.incarnation.send.max := unaMax
  -- the text slice, its copy into the ring and the checksum
  obtain ⟨s1, s1Run, s1Val, s1Len⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := 20#usize } bytes
      (by show 20 ≤ bytes.length; omega))
  have s1Length : s1.length = text.val := by
    rw [s1Len, textLen]; rfl
  have sizeOk : s1.length + 8 ≤ Usize.max := by
    have hb : bytes.length ≤ Usize.max := bytes.property
    rw [s1Length, textLen]; omega
  obtain ⟨r, sum1, copyRun, ringWf', storage', start', len', sumVal, bytes', free'⟩ :=
    TcpLayerTopDataRing.ring_copy_into_free_spec (bufLaw laws) b.recv_buffer sum s1 recvRing
      (by rw [s1Length, textLen]; exact fitsRoom) sizeOk
  have value : fictionet_codec.checksum.Internet.value sum1 = ok 0#u16 := by
    rw [sumVal]; dsimp only at s1Val; rw [s1Val]; exact zero
  simp only [windowRun, unaLe, windowFits, roomFits, decide_true, Bool.true_and, ↓reduceIte, sumRun,
    Slice.index_SliceIndexRangeFromUsizeSliceInst, s1Run, copyRun, value, bind_ok, uncurry_apply_pair,
    bne_self_eq_false, Bool.false_eq_true]
  rw [← st, ← fn, ← il]
  simp only [agreedEq]
  -- the window, the clock and the text's place
  obtain ⟨scaled, shifted, scaledVal⟩ := TcpLayerPureAck.RowStepsParts.scaled_exists window b.agreed.send_shift shift
  have shifted' : core.convert.num.FromU64U16.from window <<< b.incarnation.agreed.send_shift = ok scaled :=
    shifted
  have nowRun : (if clock > b.now then ok clock else ok b.now : Result U64) = ok (rowTime b clock) := by
    unfold rowTime; split <;> rfl
  obtain ⟨m, maxRun⟩ : ∃ m : U64, (if scaled > b.incarnation.send.max_window then ok scaled
      else ok b.incarnation.send.max_window : Result U64) = ok m := by
    split <;> exact ⟨_, rfl⟩
  have textEq : Slice.len s1 = text := by
    apply UScalar.eq_of_val_eq; rw [Slice.len_val]; exact s1Length
  obtain ⟨n, nRun, nVal, writeRun⟩ := TcpLayerTopDataTakePredictedRing.write_of_copy_into_free (bufLaw laws)
    b.recv_buffer r sum sum1 s1 (by rw [s1Length, textLen]; omega) (by rw [s1Length, textLen]; exact fitsRoom)
    sizeOk copyRun
  have nRun' : r.len + text = ok n := by rw [len', ← textEq]; exact nRun
  obtain ⟨n25, n25Run, n25Val⟩ := ok_of_spec (UScalar.add_spec (x := b.incarnation.recv.next)
    (y := UScalar.cast .U64 text) (by
      rw [TcpLayerArrive.cast_usize_u64, textLen]
      have : b.incarnation.recv.next.val < 2 ^ 61 := low
      have : b.incarnation.recv.edge.val < 2 ^ 64 := b.incarnation.recv.edge.hBounds
      have e1 : b.recv.edge.val = b.incarnation.recv.edge.val := rfl
      have e2 : b.recv.next.val = b.incarnation.recv.next.val := rfl
      have : bytes.length ≤ Usize.max := bytes.property
      have : Usize.max < 2 ^ 64 := by
        rw [Usize.max_def]; rcases System.Platform.numBits_eq with e | e <;> simp [Usize.numBits, e]
      have : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
        rw [UScalar.max_def]; simp [UScalarTy.numBits]
      omega))
  obtain ⟨taken, r', writeRun', ringWf'', storage'', takenVal, -, -, ringBytes', -⟩ :=
    TcpLayerTopDataRing.ring_write_spec (bufLaw laws) b.recv_buffer s1 recvRing
  rw [writeRun] at writeRun'
  simp only [Result.ok.injEq, Prod.mk.injEq] at writeRun'
  obtain ⟨takenEq, rEq⟩ := writeRun'
  have textNext : n25.val = b.recv.next.val + (bytes.val.drop 20).length := by
    rw [n25Val, TcpLayerArrive.cast_usize_u64, textLen, List.length_drop]
  have ringAfter : ringBytes (bufLaw laws) { r with len := n } =
      ringBytes (bufLaw laws) b.recv_buffer ++ bytes.val.drop 20 := by
    rw [rEq, ringBytes', ← takenEq, Slice.len_val]
    dsimp only at s1Val
    rw [s1Val]
    congr 1
    apply List.take_of_length_le
    rw [List.length_drop]
    show bytes.length - 20 ≤ s1.length
    omega
  have ringOk : RingWf (bufLaw laws) { r with len := n } := by rw [rEq]; exact ringWf''
  have storageOk : ((bufLaw laws).view ({ r with len := n } : ring.Ring Bf).storage).length =
      ((bufLaw laws).view b.recv_buffer.storage).length := storage'
  simp only [nowRun, shifted', maxRun, bind_ok, TcpEffect.update_window_scaled_eq]
  generalize hU : TcpEffect.recordWindow _ _ _ _ = row1
  unfold TcpEffect.recordWindow at hU
  split at hU
  all_goals
    rename_i newerRun
    subst hU
    simp only [sp, uncurry_apply_pair, bind_ok, Bool.false_eq_true, ↓reduceIte, nRun', n25Run,
      TcpEffect.text_taken_eq]
    generalize hT : TcpEffect.textTaken _ = T
    have data : ∀ o, DataTaken laws b (bytes.val.drop 20) window clock { T with owes := o } := by
      subst hT
      intro o
      apply taken_of_row laws o
      · rw [← sp]
      · rw [← sp]; rfl
      · rfl
      · rfl
      · exact textNext
      · exact ringAfter
      · exact ringOk
      · exact storageOk
      · first
          | exact fun _ => ⟨scaledVal, rfl, rfl⟩
          | exact fun h => absurd h newerRun
      · first
          | exact fun _ => ⟨rfl, rfl, rfl⟩
          | exact fun h => absurd (newerRun.symm.trans h) (by decide)
    split
    · exact ⟨_, rfl, data true⟩
    · simp only [conn.Conn.unsent_eq, bind_ok]
      generalize hr : T.incarnation.resend = rs
      generalize hk : T.incarnation.keep_alive_owed = kk
      cases rs <;> cases kk <;> simp only [uncurry_apply_pair, bind_ok] <;> split
      all_goals
        rw [← hr, ← hk]
        exact ⟨_, rfl, data _⟩

end TcpLayerDataArrives
