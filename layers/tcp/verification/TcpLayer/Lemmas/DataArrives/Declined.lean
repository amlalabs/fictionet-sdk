import TcpLayer.Lemmas.DataArrives.Statement
import TcpLayer.Effect.Tcp.TakePredicted
import TcpLayer.Effect.Conn.Room
import TcpLayer.Effect.Ring.Room

/-! # Header prediction declines a segment with text when RCV.NXT is at 2^61 or past it

`predicted_declines_high`: on an ESTABLISHED row with SND.FIN unset and RCV.NXT at 2^61 or
past it, `take_predicted` on a segment with text writes the row back unchanged and answers
nothing, so the general path takes the segment. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerPureAck
open TcpLayerAcceptable (ok_of_spec)

set_option autoImplicit false

namespace TcpLayerDataArrives

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

local notation "rowOps" => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

theorem predicted_declines_high (laws : TcpStorageLaws mem) {t : Tcp M Bf Rn Rw Ow} {i : Usize}
    {b : conn.Conn Bf Rn} {put : Option (conn.Conn Bf Rn) → Rw} {bytes : Slice U8}
    {seqWire ackWire w3 w4 : U32} {flags : U8} {window : U16} {clock : U64}
    (row : (rowOps).row_mut t.rows i = ok (some b, put))
    (state : b.state = .Established) (fin : b.send.fin = .None) (idle : b.idle = .Off)
    (keepAlive : b.last_keep_alive = seq.FAR) (early : b.early.len = 0#usize)
    (stamps : b.agreed.stamps = .Off) (sending : 0 < b.send.window.val) (opened : 0 < window.val)
    (awake : seq.reached b.incarnation.timers.wake clock = ok false)
    (at_ : seq.wire b.recv.next = ok seqWire) (acked : seq.wire b.send.una = ok ackWire)
    (short : bytes.length ≤ b.tx_max_len.val)
    (high : 2 ^ 61 ≤ b.recv.next.val) (recvRing : RingWf (bufLaw laws) b.recv_buffer)
    (long : 20 < bytes.length)
    {i20 i22 i24 i26 i28 total : U64}
    (a20 : b.tx_base_sum + UScalar.cast .U64 (Slice.len bytes) = ok i20)
    (a22 : i20 + core.convert.num.FromU64U32.from seqWire = ok i22)
    (a24 : i22 + core.convert.num.FromU64U32.from ackWire = ok i24)
    (a26 : i24 + core.convert.num.FromU64U32.from w3 = ok i26)
    (a28 : i26 + core.convert.num.FromU64U32.from w4 = ok i28)
    (aTotal : i28 + 0#u64 = ok total) :
    Tcp.take_predicted mem t i bytes seqWire ackWire w3 w4 5#usize 20#usize flags window clock =
      ok (none, { t with rows := put (some b) }) := by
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
  obtain ⟨text, textRun, textVal, -⟩ := ok_of_spec (UScalar.sub_spec (x := Slice.len bytes) (y := 20#usize)
    (by rw [Slice.len_val]; show 20 ≤ bytes.length; omega))
  have textPos : text > 0#usize := by
    show 0 < text.val; rw [textVal, Slice.len_val]; show 0 < bytes.length - 20; omega
  obtain ⟨room, roomRun, -, -⟩ := ok_of_spec (UScalar.sub_spec
    (x := Slice.len ((bufLaw laws).view b.recv_buffer.storage)) (y := b.recv_buffer.len)
    (by rw [Slice.len_val]; exact recvRing.2.1))
  obtain ⟨hi, hiRun, hiVal, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec b.incarnation.recv.next 61#i32
    (by decide) (by decide))
  have hiNonzero : decide (hi = 0#u64) = false := by
    apply decide_eq_false
    intro zero
    have : hi.val = 0 := by rw [zero]; rfl
    rw [hiVal, Nat.shiftRight_eq_div_pow] at this
    have : b.incarnation.recv.next.val / 2 ^ 61 = 0 := this
    have : b.recv.next.val = b.incarnation.recv.next.val := rfl
    have := Nat.div_pos high (by decide : 0 < 2 ^ 61)
    omega
  have windowRun : ∀ x : conn.Conn Bf Rn, conn.Conn.receive_window mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst x =
      ok (core.num.U64.saturating_sub x.incarnation.recv.edge x.incarnation.recv.next) := fun _ => rfl
  simp only [uncurry_apply_pair, st, fn, il, sp, at_, windowRun, awake, bind_ok, lenLe, el, ka, sw, ow,
    decide_true, Bool.true_and, Bool.and_true, ↓reduceIte, noOpt,
    Bool.false_eq_true, not_false_eq_true, lift, a20, a22, a24, a26, a28, aTotal, textRun, textPos,
    acked, conn.Conn.room_eq, TcpEffect.room_lawful (bufLaw laws), roomRun, hiRun, hiNonzero,
    Bool.and_false]
  rw [← st, ← fn, ← il]
  simp only [agreedEq]

end TcpLayerDataArrives
