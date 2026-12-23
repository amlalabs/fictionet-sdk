import FictionetLayerTcp
import TcpLayer.Effect.Arrive.ArriveText
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Arrive.NoteUrgent
import TcpLayer.Effect.Arrive.TakeText
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Scoreboard.LostEdge

/-! # The text of an old SYN

RFC 9293 section 3.10.7.4 trims a segment that starts below RCV.NXT, "including SYN and FIN". The
text of a SYN starts one past SEG.SEQ. `textSeg` is the segment without its SYN: the same text and
FIN, one sequence number later. `arrive_text_textSeg`: on a row whose receive buffer is empty and
whose urgent pointer is not below RCV.NXT, the text stage does the same with an old SYN and with
its `textSeg`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerAcceptable (dist lifted)
open TcpLayerArrive (ok_inj)

set_option autoImplicit false

namespace TcpLayerOldSyn

/-- The segment past its SYN: SEG.SEQ one later, no SYN, the urgent pointer at the same number.
A segment without SYN is unchanged. -/
def textSeg (sg : arrive.Seg) : arrive.Seg :=
  if (TcpProtoSpec.Flags.ofNat sg.flags.val).syn then
    { sg with
      seq := core.num.U32.wrapping_add sg.seq 1#u32
      flags := sg.flags &&& 253#u8
      urgent := core.num.U16.saturating_sub sg.urgent 1#u16 }
  else sg

theorem textSeg_of_no_syn {sg : arrive.Seg}
    (noSyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false) : textSeg sg = sg := by
  simp only [textSeg, noSyn, Bool.false_eq_true, ↓reduceIte]

theorem textSeg_at (sg : arrive.Seg) : (textSeg sg).at = sg.at := by
  unfold textSeg; split <;> rfl

theorem textSeg_text (sg : arrive.Seg) : (textSeg sg).text = sg.text := by
  unfold textSeg; split <;> rfl

theorem masked_testBit (flags : U8) (k : Nat) :
    (flags &&& 253#u8).val.testBit k = (flags.val.testBit k && (253 : Nat).testBit k) := by
  rw [UScalar.val_and, Nat.testBit_and]
  rfl

/-- Without the SYN bit every other flag stays. -/
theorem masked_flags (flags : U8) :
    TcpProtoSpec.Flags.ofNat (flags &&& 253#u8).val =
      { TcpProtoSpec.Flags.ofNat flags.val with syn := false } := by
  have keep : ∀ k, (253 : Nat).testBit k = true →
      (flags &&& 253#u8).val.testBit k = flags.val.testBit k := fun k on => by
    rw [masked_testBit, on, Bool.and_true]
  have clear : (flags &&& 253#u8).val.testBit 1 = false := by
    rw [masked_testBit, show (253 : Nat).testBit 1 = false by decide, Bool.and_false]
  simp only [TcpProtoSpec.Flags.ofNat]
  rw [keep 7 (by decide), keep 6 (by decide), keep 5 (by decide), keep 4 (by decide),
    keep 3 (by decide), keep 2 (by decide), clear, keep 0 (by decide)]

theorem textSeg_flags (sg : arrive.Seg) :
    TcpProtoSpec.Flags.ofNat (textSeg sg).flags.val =
      { TcpProtoSpec.Flags.ofNat sg.flags.val with syn := false } := by
  cases syn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn
  · rw [textSeg_of_no_syn syn, ← syn]
  · unfold textSeg
    rw [syn]
    exact masked_flags sg.flags

theorem textSeg_fin (sg : arrive.Seg) :
    arrive.has (textSeg sg).flags arrive.FIN = arrive.has sg.flags arrive.FIN := by
  rw [TcpLayerArrive.has_fin, TcpLayerArrive.has_fin, textSeg_flags]

theorem textSeg_urg (sg : arrive.Seg) :
    arrive.has (textSeg sg).flags arrive.URG = arrive.has sg.flags arrive.URG := by
  rw [TcpLayerArrive.has_urg, TcpLayerArrive.has_urg, textSeg_flags]

theorem textSeg_syn (sg : arrive.Seg) :
    arrive.has (textSeg sg).flags arrive.SYN = ok false := by
  rw [TcpLayerArrive.has_syn, textSeg_flags]

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem size_u32 : UScalar.size UScalarTy.U32 = 4294967296 := by
  rw [UScalar.size_def, UScalarTy.U32_numBits_eq]
  rfl

/-- One number later, below the base: the lifted position is one later too. -/
theorem lifted_succ {base wire : Nat} (large : 4294967296 ≤ base) (below : lifted base wire < base) :
    lifted base ((wire + 1) % 4294967296) = lifted base wire + 1 := by
  unfold lifted dist at *
  split at below <;> split <;> omega

theorem lift_seq_ok {base : U64} {wire : U32} {position : U64} (limit : base.val < 2 ^ 62)
    (run : seq.lift_seq base wire = ok position) : position.val = lifted base.val wire.val := by
  obtain ⟨p, call, value⟩ := Library.ok_of_spec (TcpLayerAcceptable.lift_seq_spec base wire limit)
  rw [ok_inj (run.symm.trans call), value]

theorem lift_seq_run {base : U64} {wire : U32} {position : U64} (limit : base.val < 2 ^ 62)
    (value : position.val = lifted base.val wire.val) : seq.lift_seq base wire = ok position := by
  obtain ⟨p, call, same⟩ := Library.ok_of_spec (TcpLayerAcceptable.lift_seq_spec base wire limit)
  rw [call, UScalar.eq_of_val_eq (same.trans value.symm)]

theorem textSeg_seq {sg : arrive.Seg} (syn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = true) :
    (textSeg sg).seq.val = (sg.seq.val + 1) % 4294967296 := by
  unfold textSeg
  simp only [syn, ↓reduceIte, core.num.U32.wrapping_add_val_eq, size_u32]
  rfl

theorem textSeg_urgent {sg : arrive.Seg}
    (syn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = true) :
    (textSeg sg).urgent.val = sg.urgent.val - 1 := by
  have taken : (textSeg sg).urgent = core.num.U16.saturating_sub sg.urgent 1#u16 := by
    unfold textSeg
    simp only [syn, ↓reduceIte]
  rw [taken]
  simp only [core.num.U16.saturating_sub, UScalar.saturating_sub, UScalar.val,
    BitVec.toNat_ofNat, Nat.zero_max]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) sg.urgent.bv.isLt)

/-- `take_text` reads only the place, the length and the FIN of a segment. -/
theorem take_text_textSeg {row out : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8} {at_ : U64}
    {whole : Bool} (run : arrive.Conn.take_text iR iM eR eM row sg bytes at_ = ok (whole, out)) :
    arrive.Conn.take_text iR iM eR eM row (textSeg sg) bytes at_ = ok (whole, out) := by
  have fin : ((textSeg sg).flags &&& arrive.FIN != 0#u8) = (sg.flags &&& arrive.FIN != 0#u8) :=
    ok_inj (by rw [← TcpLayerHas.has_eq, ← TcpLayerHas.has_eq]; exact textSeg_fin sg)
  refine (TcpEffect.take_text_effect iR iM eR eM _ _ _ _ _ _).mpr ?_
  cases (TcpEffect.take_text_effect iR iM eR eM _ _ _ _ _ _).mp run with
  | early past hold => exact .early past (by rw [textSeg_at, textSeg_text]; exact hold)
  | old notPast gap noneNew =>
    rw [← textSeg_text sg] at noneNew ⊢
    exact .old notPast gap noneNew
  | new fit receive acked =>
    refine .new ⟨fit.notPast, fit.skipped, by rw [textSeg_text]; exact fit.someNew,
      by rw [textSeg_text]; exact fit.offered_val, fit.count_val,
      by rw [textSeg_at]; exact fit.start_val⟩ ?_ acked
    cases receive with
    | plain noneHeld text write next => exact .plain noneHeld text write next
    | around someHeld finRun capped text write extend next join =>
      exact .around someHeld finRun capped text write extend next (by rw [fin]; exact join)

/-- The sequence number the urgent pointer names, `SEG.SEQ + SEG.UP`. -/
def urgentWire (sg : arrive.Seg) : U32 :=
  core.num.U32.wrapping_add sg.seq (UScalar.cast .U32 sg.urgent)

theorem urgentWire_val (sg : arrive.Seg) :
    (urgentWire sg).val = (sg.seq.val + sg.urgent.val) % 4294967296 := by
  have small : sg.urgent.val < 65536 := by have := sg.urgent.hBounds; simpa using this
  have cast : (UScalar.cast .U32 sg.urgent).val = sg.urgent.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le small (by decide))
  unfold urgentWire
  rw [core.num.U32.wrapping_add_val_eq, cast, size_u32]

/-- On a row that holds no octets the urgent pointer of a segment at or below RCV.NXT changes only
the row's urgent pointer, to the larger one: two such segments whose pointers name the same number,
or numbers at or below RCV.NXT, do the same. -/
theorem note_urgent_same {row out : conn.Conn B E} {sg sg' : arrive.Seg}
    (limit : row.recv.next.val < 2 ^ 62)
    (empty : row.recv_buffer.len.val = 0) (noFin : row.recv.fin = false)
    (urgent : row.recv.next.val ≤ row.recv.urgent.val)
    (same : (urgentWire sg').val = (urgentWire sg).val ∨
      (lifted row.recv.next.val (urgentWire sg).val ≤ row.recv.next.val ∧
        lifted row.recv.next.val (urgentWire sg').val ≤ row.recv.next.val))
    (run : arrive.Conn.note_urgent iR iM eR eM row sg row.incarnation.recv.next = ok out) :
    arrive.Conn.note_urgent iR iM eR eM row sg' row.incarnation.recv.next = ok out := by
  rcases same with same | ⟨low, low'⟩
  · have wire : urgentWire sg' = urgentWire sg := UScalar.eq_of_val_eq same
    unfold urgentWire at wire
    refine (TcpEffect.note_urgent_effect iR iM eR eM _ _ _ _).mpr ?_
    cases (TcpEffect.note_urgent_effect iR iM eR eM _ _ _ _).mp run with
    | within heldOk consumedOk upOk notPast =>
      exact .within heldOk consumedOk (by rw [wire]; exact upOk) notPast
    | known heldOk consumedOk upOk past stale =>
      exact .known heldOk consumedOk (by rw [wire]; exact upOk) past stale
    | signal heldOk consumedOk upOk past fresh remainingOk refresh =>
      exact .signal heldOk consumedOk (by rw [wire]; exact upOk) past fresh remainingOk refresh
  · have consumedNext {held consumed : U64}
        (heldOk : UScalar.cast .U64 row.recv_buffer.len +
          UScalar.cast_fromBool .U64 row.incarnation.recv.fin = ok held)
        (consumedOk : seq.sub0 row.incarnation.recv.next held = ok consumed) :
        consumed.val = row.recv.next.val := by
      have heldZero : held.val = 0 := by
        rw [Library.add_val heldOk, show row.incarnation.recv.fin = false from noFin,
          UScalar.cast_val_eq, empty]
        rfl
      rw [TcpEffect.sub0_eq] at consumedOk
      rw [← ok_inj consumedOk, Library.u64_saturating_sub_val, heldZero]
      rfl
    have pointer {up : U64} (upLow : up.val ≤ row.recv.next.val) :
        TcpEffect.urgentPointer row up = row.incarnation.recv.urgent := by
      unfold TcpEffect.urgentPointer
      exact ite_eq_right_iff.mpr fun above => by
        have above' : row.recv.urgent.val < up.val := above
        omega
    refine (TcpEffect.note_urgent_effect iR iM eR eM _ _ _ _).mpr ?_
    obtain ⟨up', lift', value'⟩ := Library.ok_of_spec
      (TcpLayerAcceptable.lift_seq_spec row.recv.next (urgentWire sg') limit)
    cases (TcpEffect.note_urgent_effect iR iM eR eM _ _ _ _).mp run with
    | @within _ consumed up heldOk consumedOk upOk notPast =>
      have at_ := consumedNext heldOk consumedOk
      have value := lift_seq_ok limit upOk
      have same : TcpEffect.urgentNoted row up consumed = TcpEffect.urgentNoted row up' consumed := by
        unfold TcpEffect.urgentNoted
        rw [pointer (by rw [value]; exact low), pointer (by rw [value']; exact low')]
      rw [same]
      refine .within heldOk consumedOk lift' fun above => ?_
      have above' : consumed.val < up'.val := above
      omega
    | known heldOk consumedOk upOk past stale =>
      have at_ := consumedNext heldOk consumedOk
      have value : _ = lifted row.recv.next.val (urgentWire sg).val := lift_seq_ok limit upOk
      have past' : _ < _ := UScalar.lt_equiv _ _ |>.mp past
      omega
    | signal heldOk consumedOk upOk past fresh remainingOk refresh =>
      have at_ := consumedNext heldOk consumedOk
      have value : _ = lifted row.recv.next.val (urgentWire sg).val := lift_seq_ok limit upOk
      have past' : _ < _ := UScalar.lt_equiv _ _ |>.mp past
      omega

/-- **The text stage takes an old SYN as the segment past it.** -/
theorem arrive_text_textSeg {row row' : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    (large : 4294967296 ≤ row.recv.next.val) (limit : row.recv.next.val < 2 ^ 62)
    (old : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = true →
      lifted row.recv.next.val sg.seq.val < row.recv.next.val ∧ row.recv_buffer.len.val = 0 ∧
        row.recv.next.val ≤ row.recv.urgent.val)
    (run : arrive.Conn.arrive_text iR iM eR eM row sg bytes = ok row') :
    arrive.Conn.arrive_text iR iM eR eM row (textSeg sg) bytes = ok row' := by
  cases syn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn
  · rw [textSeg_of_no_syn syn]; exact run
  obtain ⟨below, empty, urgentHigh⟩ := old syn
  have small : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
  refine (TcpEffect.arrive_text_effect iR iM eR eM _ _ _ _).mpr ?_
  cases (TcpEffect.arrive_text_effect iR iM eR eM _ _ _ _).mp run with
  | @run position textPos _ whole row1 row2 row3 _ liftSeq readSyn textAt urgent text fin last =>
  rw [TcpLayerArrive.has_syn, syn] at readSyn
  obtain rfl := ok_inj readSyn
  have positionValue : position.val = lifted row.recv.next.val sg.seq.val :=
    lift_seq_ok limit liftSeq
  have textValue : textPos.val = position.val + 1 := Library.add_val textAt
  have liftText : seq.lift_seq row.incarnation.recv.next (textSeg sg).seq = ok textPos := by
    refine lift_seq_run limit ?_
    rw [textSeg_seq syn]
    exact (textValue.trans (by rw [positionValue])).trans (lifted_succ large below).symm
  have textAt' : textPos + core.convert.num.FromU64Bool.from false = ok textPos := by
    obtain ⟨z, sum, value⟩ := Library.ok_of_spec
      (U64.add_spec (x := textPos) (y := core.convert.num.FromU64Bool.from false)
        (by
          have := textPos.hBounds
          have zero : (core.convert.num.FromU64Bool.from false).val = 0 := rfl
          rw [zero]; scalar_tac))
    rw [sum, UScalar.eq_of_val_eq (value.trans (Nat.add_zero _))]
  refine .run (row1 := row1) (row2 := row2) (row3 := row3) (whole := whole) liftText
    (textSeg_syn sg) textAt' ?_ ?_ ?_ last
  · cases urgent with
    | noted readUrg takes noFin note =>
      refine .noted (by rw [textSeg_urg]; exact readUrg) takes noFin ?_
      refine note_urgent_same iR iM eR eM limit empty noFin urgentHigh ?_ note
      rw [urgentWire_val, urgentWire_val, textSeg_seq syn, textSeg_urgent syn]
      by_cases zero : sg.urgent.val = 0
      · right
        rw [zero]
        simp only [Nat.add_zero, Nat.zero_sub, Nat.mod_mod, Nat.mod_eq_of_lt small]
        rw [lifted_succ large below]
        omega
      · left
        omega
    | kept readUrg skip => exact .kept (by rw [textSeg_urg]; exact readUrg) skip
  · cases text with
    | taken takes some readWindow opened take =>
      exact .taken takes (by rw [textSeg_text]; exact some) readWindow opened
        (take_text_textSeg iR iM eR eM take)
    | shut takes some readWindow shut =>
      exact .shut takes (by rw [textSeg_text]; exact some) readWindow shut
    | atNext takes none atNext => exact .atNext takes (by rw [textSeg_text]; exact none) atNext
    | away takes none away readFin =>
      exact .away takes (by rw [textSeg_text]; exact none) away
        (by rw [textSeg_fin]; exact readFin)
    | ignored takes => exact .ignored takes
  · cases fin with
    | arrived readFin wholeText pending taken =>
      exact .arrived (by rw [textSeg_fin]; exact readFin) wholeText pending taken
    | acked readFin wholeText noFin atEdge =>
      exact .acked (by rw [textSeg_fin]; exact readFin) wholeText noFin atEdge
    | held readFin part takes finAt hold =>
      exact .held (by rw [textSeg_fin]; exact readFin) part takes
        (by rw [textSeg_text]; exact finAt) hold
    | kept readFin skip => exact .kept (by rw [textSeg_fin]; exact readFin) skip

#print axioms arrive_text_textSeg

end TcpLayerOldSyn
