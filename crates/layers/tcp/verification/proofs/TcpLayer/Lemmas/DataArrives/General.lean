import TcpLayer.Lemmas.DataArrives.Fast
import TcpLayer.Lemmas.Data.General.RowWith
import TcpLayer.Effect.Arrive.ArriveOpen
import TcpLayer.Effect.Arrive.PawsRejectsFields
import TcpLayer.Effect.Arrive.UpdateWindow
import TcpLayer.Lemmas.Data.Take.Predicted.Row.TakeWindowReports
import TcpLayer.Lemmas.Timers.WaitedStill

/-! # The general path takes a segment with text on an ESTABLISHED row

`general_row_takes_data`: `arrive_row_with_mtu` on an ESTABLISHED row whose clock the tick
moved up to `clock` when behind it, for a segment with ACK alone among the control bits (PSH aside), no
options, at RCV.NXT, acknowledging SND.UNA, with text that fits the window and the free
buffer: `arrive_open`'s own header prediction takes it, and the row it answers is the row
`DataTaken` describes. RCV.NXT may be anywhere below the window's edge, which is below
`seq.LIMIT`. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerPureAck TcpLayerTopDataRing
open TcpLayerAcceptable (ok_of_spec)

set_option autoImplicit false

namespace TcpLayerDataArrives

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

theorem general_row_takes_data {mtu : U32} (laws : TcpStorageLaws mem) {b : conn.Conn Bf Rn}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {bytes : Slice U8}
    {window : U16} {clock : U64} {key : Std.Array U8 32#usize} {micros : Std.U64}
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16} {twOffers : Bool}
    (state : b.state = .Established) (fin : b.send.fin = .None) (idle : b.idle = .Off)
    (keepAlive : b.last_keep_alive = seq.FAR) (early : b.early.len = 0#usize)
    (stamps : b.agreed.stamps = .Off) (sending : 0 < b.send.window.val) (opened : 0 < window.val)
    (atSeq : seq.wire b.recv.next = ok sg.seq) (atAck : seq.wire b.send.una = ok sg.ack)
    (flg : sg.flags &&& (arrive.SYN ||| arrive.RST ||| arrive.FIN ||| arrive.URG ||| arrive.ECE |||
      arrive.CWR ||| arrive.ACK) = arrive.ACK)
    (rst : arrive.has sg.flags arrive.RST = ok false)
    (win : sg.window = window) (at20 : sg.at = 20#usize) (textLen : sg.text.val = bytes.length - 20)
    (noStamps : sg.stamps = none) (sackLen : decoded.options.sack_len = 0#u8)
    (unaMax : b.send.una.val ≤ b.send.max.val) (shift : b.agreed.send_shift.val ≤ 14)
    (recvRing : RingWf (bufLaw laws) b.recv_buffer) (edgeLimit : b.recv.edge.val < seq.LIMIT.val)
    (longer : 20 < bytes.length)
    (fitsWindow : bytes.length - 20 ≤ b.recv.edge.val - b.recv.next.val)
    (fitsRoom : bytes.length - 20 ≤
      ((bufLaw laws).view b.recv_buffer.storage).length - b.recv_buffer.len.val)
    (wake : clock.val < b.timers.wake.val) :
    ∃ a, arrive_row_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { b with now := rowTime b clock } key micros decoded sg bytes net sp
            dp
        false twOffers clock mtu = ok (.None, a) ∧
      DataTaken laws b (bytes.val.drop 20) window clock a := by
  set c : conn.Conn Bf Rn := { b with now := rowTime b clock } with hc
  have st : c.incarnation.state = .Established := state
  have fn : c.incarnation.send.fin = .None := fin
  have il : c.incarnation.idle = .Off := idle
  have sp' : c.incarnation.agreed.stamps = .Off := stamps
  have tick : TcpLayerTopDataGeneralRowWith.rowTick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c clock = ok c := by
    unfold TcpLayerTopDataGeneralRowWith.rowTick
    have notDue : ¬ (c.incarnation.timers.wake ≤ clock) := by
      show ¬ (b.incarnation.timers.wake.val ≤ clock.val); have : clock.val < b.incarnation.timers.wake.val := wake; omega
    have notLater : ¬ (clock > c.now) := by
      show ¬ (clock > rowTime b clock)
      unfold rowTime; split
      · exact fun h => (lt_irrefl clock) h
      · assumption
    simp only [notDue, notLater, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec _ _ _ _ c c key decoded sg bytes net sp dp
      false twOffers clock tick (Or.inr (Or.inl st)),
    TcpLayerTopDataGeneralRowWith.arrive_open_with_open_spec _ _ _ _ c decoded sg bytes false twOffers
      (by rw [st]; exact conn.State.noConfusion) (Or.inl (by rw [st]; exact conn.State.noConfusion))]
  have noSack : decide (decoded.options.sack_len > 0#u8) = false := by rw [sackLen]; decide
  simp only [noSack, Bool.and_false, Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rw [TcpEffect.arrive_open_eq]
  have paws : ∀ x : conn.Conn Bf Rn, x.incarnation.agreed.stamps = .Off →
      arrive.Conn.paws_rejects_fields mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst x sg.flags sg.stamps = ok false :=
    fun x off => TcpEffect.paws_rejects_fields_of_run _ _ _ _ (.off rst off)
  have ka : decide (c.incarnation.last_keep_alive = seq.FAR) = true := decide_eq_true keepAlive
  have el : decide (c.early.len = 0#usize) = true := decide_eq_true early
  have sw : c.incarnation.send.window > 0#u64 := sending
  have ow : sg.window > 0#u16 := by rw [win]; exact opened
  have flg' : (sg.flags &&& ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
      arrive.ECE) ||| arrive.CWR) ||| arrive.ACK)) = arrive.ACK := flg
  have textPos : sg.text > 0#usize := by show 0 < sg.text.val; omega
  have atSeq' : seq.wire c.incarnation.recv.next = ok sg.seq := atSeq
  have atAck' : seq.wire c.incarnation.send.una = ok sg.ack := atAck
  have windowRun : ∀ x : conn.Conn Bf Rn, conn.Conn.receive_window mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst x =
      ok (core.num.U64.saturating_sub x.incarnation.recv.edge x.incarnation.recv.next) := fun _ => rfl
  obtain ⟨room, roomRun, roomVal, -⟩ := ok_of_spec (UScalar.sub_spec
    (x := Slice.len ((bufLaw laws).view b.recv_buffer.storage)) (y := b.recv_buffer.len)
    (by rw [Slice.len_val]; exact recvRing.2.1))
  have stamps0 : core.option.Option.is_some sg.stamps = false := by rw [noStamps]; rfl
  have unaLe : c.incarnation.send.una ≤ c.incarnation.send.max := unaMax
  have windowFits : UScalar.cast .U64 sg.text ≤
      core.num.U64.saturating_sub c.incarnation.recv.edge c.incarnation.recv.next := by
    show (UScalar.cast .U64 sg.text).val ≤ (core.num.U64.saturating_sub _ _).val
    rw [TcpLayerArrive.cast_usize_u64, Library.u64_saturating_sub_val, textLen]
    exact fitsWindow
  have roomFits : UScalar.cast .U64 sg.text ≤ UScalar.cast .U64 room := by
    show (UScalar.cast .U64 sg.text).val ≤ (UScalar.cast .U64 room).val
    rw [TcpLayerArrive.cast_usize_u64, TcpLayerArrive.cast_usize_u64, roomVal, Slice.len_val, textLen]
    exact fitsRoom
  obtain ⟨scaled, shifted, scaledVal⟩ := TcpLayerPureAck.RowStepsParts.scaled_exists window b.agreed.send_shift shift
  have shifted' : core.convert.num.FromU64U16.from sg.window <<< c.incarnation.agreed.send_shift = ok scaled := by
    rw [win]; exact shifted
  have shiftedCast : UScalar.cast .U64 sg.window <<< c.incarnation.agreed.send_shift = ok scaled := by
    rw [← TcpLayerTopDataTakePredictedRow.from_u16]; exact shifted'
  obtain ⟨m, maxRun⟩ : ∃ m : U64, (if scaled > c.incarnation.send.max_window then ok scaled
      else ok c.incarnation.send.max_window : Result U64) = ok m := by
    split <;> exact ⟨_, rfl⟩
  have maxBytes : bytes.length ≤ Usize.max := bytes.property
  obtain ⟨i15, i15Run, i15Val⟩ := ok_of_spec (UScalar.add_spec (x := sg.at) (y := sg.text) (by
    rw [at20]; have e : (20#usize).val = 20 := rfl; rw [e]; scalar_tac))
  have i15Len : i15.val = bytes.length := by rw [i15Val, at20, textLen]; show 20 + (bytes.length - 20) = _; omega
  obtain ⟨sl, slRun, slVal, slLen⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := sg.at, «end» := i15 } bytes
      (by change sg.at.val ≤ i15.val; omega) (by change i15.val ≤ bytes.length; omega))
  dsimp only at slVal slLen
  have slText : sl.val = bytes.val.drop 20 := by
    rw [slVal, i15Len, at20, List.slice]
    show List.take (bytes.length - 20) (List.drop 20 bytes.val) = _
    apply List.take_of_length_le; rw [List.length_drop]
  have slLength : sl.length = bytes.length - 20 := by rw [slLen, i15Len, at20]; rfl
  obtain ⟨taken, buf, writeRun, ringWf', storage', takenVal, -, -, ringBytes', -⟩ :=
    TcpLayerTopDataRing.ring_write_spec (bufLaw laws) b.recv_buffer sl recvRing
  have takenLen : taken.val = bytes.length - 20 := by rw [takenVal, slLength]; omega
  obtain ⟨nxt, nxtRun, nxtVal⟩ := ok_of_spec (UScalar.add_spec (x := b.incarnation.recv.next)
    (y := UScalar.cast .U64 taken) (by
      rw [TcpLayerArrive.cast_usize_u64, takenLen]
      have : seq.LIMIT.val < 2 ^ 64 := seq.LIMIT.hBounds
      have e1 : b.recv.edge.val = b.incarnation.recv.edge.val := rfl
      have e2 : b.recv.next.val = b.incarnation.recv.next.val := rfl
      have : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
        rw [UScalar.max_def]; simp [UScalarTy.numBits]
      omega))
  have nxtNext : nxt.val = b.recv.next.val + (bytes.val.drop 20).length := by
    rw [nxtVal, TcpLayerArrive.cast_usize_u64, takenLen, List.length_drop]
  have nxtRun' : c.incarnation.recv.next + UScalar.cast .U64 taken = ok nxt := nxtRun
  have keepsNext : ∀ x : conn.Conn Bf Rn,
      (TcpEffect.textTaken x).incarnation.recv.next = x.incarnation.recv.next := fun x => by
    rw [TcpEffect.textTaken_frame]
  have below : ¬ nxt ≥ seq.LIMIT := by
    show ¬ seq.LIMIT.val ≤ nxt.val
    have e1 : b.recv.edge.val = b.incarnation.recv.edge.val := rfl
    rw [nxtNext, List.length_drop]
    show ¬ seq.LIMIT.val ≤ b.recv.next.val + (bytes.length - 20)
    omega
  have ringAfter : ringBytes (bufLaw laws) buf = ringBytes (bufLaw laws) b.recv_buffer ++ bytes.val.drop 20 := by
    rw [ringBytes', ← slText]
    congr 1
    apply List.take_of_length_le
    show sl.length ≤ taken.val
    omega
  have recvBuf : c.recv_buffer = b.recv_buffer := rfl
  have uw : ∀ (x : conn.Conn Bf Rn) (p a : U64), x.incarnation.agreed.send_shift = c.incarnation.agreed.send_shift →
      arrive.Conn.update_window mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst x p a sg.window =
      arrive.Conn.update_window_scaled mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst x p a scaled := by
    intro x p a e
    exact TcpEffect.update_window_eq_scaled _ _ _ _ x p a sg.window (by rw [e]; exact shiftedCast)
  simp only [st, fn, il, sp', atSeq', bind_ok, uncurry_apply_pair, lift, flg', el, ka, sw, ow,
    Bool.true_and, Bool.and_true, ↓reduceIte, textPos, atAck', paws, windowRun, conn.Conn.room_eq,
    TcpEffect.room_lawful (bufLaw laws), roomRun, stamps0, Bool.false_or, decide_not,
    Bool.decide_true, decide_false, Bool.not_false, unaLe, windowFits, roomFits, shifted', maxRun,
    uw, TcpEffect.update_window_scaled_eq, recvBuf, Bool.false_eq_true, Bool.not_false, Bool.and_self]
  generalize hU : TcpEffect.recordWindow _ _ _ _ = row1
  unfold TcpEffect.recordWindow at hU
  split at hU
  all_goals
    rename_i newerRun
    subst hU
    simp only [uncurry_apply_pair, bind_ok, Bool.false_eq_true, ↓reduceIte, i15Run,
      Slice.index_SliceIndexRangeUsizeSliceInst, slRun, writeRun, nxtRun', TcpEffect.text_taken_eq,
      keepsNext, below]
    generalize hT : TcpEffect.textTaken _ = T
    have data : ∀ o, DataTaken laws b (bytes.val.drop 20) window clock { T with owes := o } := by
      subst hT
      intro o
      apply taken_of_row laws o
      · (try rw [← sp']); (try rw [← st]); (try rw [← fn]); (try rw [← il])
      · rfl
      · rfl
      · rfl
      · exact nxtNext
      · exact ringAfter
      · exact ringWf'
      · exact storage'
      · first
          | exact fun _ => ⟨scaledVal, rfl, rfl⟩
          | exact fun h => absurd h newerRun
      · first
          | exact fun _ => ⟨rfl, rfl, rfl⟩
          | exact fun h => absurd (newerRun.symm.trans h) (by decide)
    have still : ∀ o, TcpEffect.waitedRow { T with owes := o } = { T with owes := o } := by
      subst hT
      intro o
      refine waitedRow_still (waitedRow_twice _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (TcpEffect.textTaken_persist _) <;>
        rw [TcpEffect.textTaken_frame]
    simp only [conn.Conn.unsent_eq, bind_ok]
    generalize hr : T.incarnation.resend = rs
    generalize hk : T.incarnation.keep_alive_owed = kk
    cases rs <;> cases kk <;> simp only [uncurry_apply_pair, bind_ok] <;> split
    all_goals
      rw [← hr, ← hk]
      exact ⟨_, (TcpEffect.thenWaits_ok _ _).trans (congrArg (fun a => ok (arrive.Reply.None, a)) (still _)), data _⟩

end TcpLayerDataArrives
