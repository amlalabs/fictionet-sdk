import TcpLayer.Lemmas.DataArrives.Fast
import TcpLayer.Lemmas.SegmentRead.Words
import TcpLayer.Effect.Tcp.TakePredictedStateAck
import TcpLayer.Lemmas.Walk

/-! # What header prediction answers to a segment with text

`predicted_text`: when header prediction answers a segment with text and a good checksum, the row was one that it takes
text on, and the row takes all of the text. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerSegmentRead

set_option autoImplicit false

namespace TcpLayerDataArrives

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

local notation "rowOps" => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- The path for a bare ACK answers no segment with text. -/
private theorem state_ack_no_text {t after : Tcp M Bf Rn Rw Ow} {i : Usize} {sp dp window : U16} {bytes : Slice U8}
    {seqWire ackWire w0 w3 w4 i1 i3 i4 : U32} {clock : U64} {out : Arrived}
    (words : HeaderWords bytes sp dp window seqWire ackWire w0 w3 w4 i1 i3 i4) (long : 20 < bytes.length) :
    Tcp.take_predicted_state_ack mem t i bytes clock ≠ ok (some out, after) := by
  intro run
  have bare : ∀ {q a w w' : U32} {o h : Usize} {f : U8} {v : U16}, TcpEffect.PredictedHeader bytes q a w w' o f v h →
      Slice.len bytes ≠ h := by
    intro q a w w' o h f v header same
    obtain ⟨x, shifted, rfl⟩ := header.offset_ok
    obtain rfl := Library.ok_inj (header.w3_ok.symm.trans words.w3_ok)
    obtain rfl := Library.ok_inj (shifted.symm.trans words.i3_ok)
    have five := header.len_ok
    rw [words.offset, five_words, ← same] at five
    have size := congrArg UScalar.val (Library.ok_inj five)
    rw [Slice.len_val] at size
    exact absurd (show 20 = bytes.length from size) (by omega)
  cases (TcpEffect.Tcp.take_predicted_state_ack_effect mem t i bytes clock _).mp run with
  | bad_sum _ header _ _ _ tests | taken_go _ header _ _ _ tests | taken_other _ header _ _ _ tests =>
    exact bare header tests.2.2.1

/-- **Header prediction takes all of a text that it answers.** -/
theorem predicted_text (laws : TcpStorageLaws mem) {t after : Tcp M Bf Rn Rw Ow} {i : Usize}
    {b : conn.Conn Bf Rn} {put : Option (conn.Conn Bf Rn) → Rw} {net : fictionet_proto_tcp.segment.Network}
    {sp dp : U16} {bytes : Slice U8} {seqWire ackWire w0 w3 w4 i1 i3 i4 : U32} {window : U16} {clock : U64}
    {out : Arrived} (row : (rowOps).row_mut t.rows i = ok (some b, put))
    (ends : TcpLayerTopHandshakeSpecs.MatchesPeerConn b net sp dp) (tx : TxChecksumAndMtuOk b)
    (words : HeaderWords bytes sp dp window seqWire ackWire w0 w3 w4 i1 i3 i4)
    (fits : bytes.length ≤ TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net))
    (good : TcpProtoSpec.checksumOk (TcpSegmentRfc.netOf net) (TcpSegmentRfc.tb bytes.val) = true)
    (shift : b.agreed.send_shift.val ≤ 14) (recvRing : RingWf (bufLaw laws) b.recv_buffer)
    (long : 20 < bytes.length)
    (run : Tcp.take_predicted mem t i bytes seqWire ackWire w3 w4 5#usize 20#usize
      (UScalar.cast .U8 (i4 &&& 255#u32)) window clock = ok (some out, after)) :
    ∃ a, after = { t with rows := put (some a) } ∧ DataTaken laws b (bytes.val.drop 20) window clock a := by
  obtain ⟨i20, i22, i24, i26, i28, total, sum, a20, a22, a24, a26, a28, aTotal, sumRun, zero⟩ :=
    data_sum ends tx (by omega) words fits good
  have whole := run
  rw [TcpEffect.Tcp.take_predicted_eq, row, bind_ok] at run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨state, live⟩, isLive, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨next, nextRun, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨fin, open_⟩, isOpen, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨idle, still⟩, isStill, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨due, dueRun, run⟩ := Library.bind_ok_inv run
  rcases TcpLayerWalk.ite_cases run with ⟨fast, takes⟩ | ⟨-, run⟩
  · clear run
    simp only [Bool.and_eq_true, decide_eq_true_eq] at fast
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨short, rfl⟩, rfl⟩, early⟩, rfl⟩, rfl⟩, keepAlive⟩, sending⟩, opened⟩, awake⟩ := fast
    have est : b.incarnation.state = .Established := by
      cases e : b.incarnation.state <;> simp [e] at isLive ⊢
    have noFin : b.incarnation.send.fin = .None := by
      cases e : b.incarnation.send.fin <;> simp [e] at isOpen ⊢
    have off : b.incarnation.idle = .Off := by
      cases e : b.incarnation.idle <;> simp [e] at isStill ⊢
    obtain ⟨⟨agreed, passed, optSum, stamps⟩, options, run⟩ := Library.bind_ok_inv takes
    simp only [uncurry_apply_pair] at run
    rcases TcpLayerWalk.ite_cases run with ⟨passes, run⟩ | ⟨-, run⟩
    swap
    · cases (Library.ok_pair_inj run).1
    have bare : b.incarnation.agreed.stamps = .Off := by
      rw [ite_eq_right_of_eq_false _ _ (by simp)] at options
      cases e : b.incarnation.agreed.stamps <;> simp [e, passes] at options ⊢
    iterate 11 obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨text, textRun, run⟩ := Library.bind_ok_inv run
    have textLen : text.val = bytes.length - 20 := by
      obtain ⟨x, there, size, -⟩ := ok_of_spec (UScalar.sub_spec (x := Slice.len bytes) (y := 20#usize)
        (by rw [Slice.len_val]; show 20 ≤ bytes.length; omega))
      rw [Library.ok_inj (textRun.symm.trans there), size, Slice.len_val]
      rfl
    rcases TcpLayerWalk.ite_cases run with ⟨-, run⟩ | ⟨none_, -⟩
    swap
    · exact absurd (show 0 < text.val by omega) none_
    obtain ⟨_, textRun, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj textRun
    obtain ⟨una, unaRun, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, edge, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj edge
    obtain ⟨_, freeRun, run⟩ := Library.bind_ok_inv run
    rw [conn.Conn.room_eq, TcpEffect.room_lawful (bufLaw laws)] at freeRun
    obtain ⟨room, roomRun, wide⟩ := Library.bind_ok_inv freeRun
    cases Library.ok_inj wide
    obtain ⟨high, highRun, run⟩ := Library.bind_ok_inv run
    rcases TcpLayerWalk.ite_cases run with ⟨takes, -⟩ | ⟨-, run⟩
    swap
    · cases (Library.ok_pair_inj run).1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at takes
    obtain ⟨⟨⟨⟨rfl, unaMax⟩, fitsWindow⟩, fitsRoom⟩, rfl⟩ := takes
    have low : b.incarnation.recv.next.val < 2 ^ 61 := by
      obtain ⟨x, there, size, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec b.incarnation.recv.next 61#i32
        (by decide) (by decide))
      rw [← Library.ok_inj (highRun.symm.trans there), Nat.shiftRight_eq_div_pow] at size
      replace size : 0 = b.incarnation.recv.next.val / 2 ^ 61 := size
      omega
    replace fitsWindow : bytes.length - 20 ≤ b.incarnation.recv.edge.val - b.incarnation.recv.next.val := by
      rw [← textLen, ← TcpLayerArrive.cast_usize_u64 text, ← Library.u64_saturating_sub_val]
      exact fitsWindow
    replace fitsRoom : bytes.length - 20 ≤
        ((bufLaw laws).view b.recv_buffer.storage).length - b.recv_buffer.len.val := by
      obtain ⟨x, there, size, -⟩ := ok_of_spec (UScalar.sub_spec
        (x := Slice.len ((bufLaw laws).view b.recv_buffer.storage)) (y := b.recv_buffer.len)
        (by rw [Slice.len_val]; exact recvRing.2.1))
      have same := Library.ok_inj (roomRun.symm.trans there)
      rw [Slice.len_val] at size
      rw [← textLen, ← TcpLayerArrive.cast_usize_u64 text]
      refine le_trans (show (UScalar.cast .U64 text).val ≤ (UScalar.cast .U64 room).val from fitsRoom) ?_
      rw [TcpLayerArrive.cast_usize_u64, same, size]
    obtain ⟨a, taken, data⟩ := predicted_takes_data (flags := UScalar.cast .U8 (i4 &&& 255#u32)) (window := window)
      laws row est noFin off keepAlive early bare sending opened
      (Bool.eq_false_of_not_eq_true awake ▸ dueRun) nextRun unaRun unaMax
      (by have := show (Slice.len bytes).val ≤ _ from short; rwa [Slice.len_val] at this) shift low recvRing long
      fitsWindow fitsRoom a20 a22 a24 a26 a28 aTotal sumRun zero
    exact ⟨a, (Library.ok_pair_inj (whole.symm.trans taken)).2, data⟩
  · obtain ⟨bare, -, run⟩ := Library.bind_ok_inv run
    rcases TcpLayerWalk.ite_cases run with ⟨-, run⟩ | ⟨-, run⟩
    · exact absurd run (state_ack_no_text words long)
    · cases (Library.ok_pair_inj run).1

end TcpLayerDataArrives
