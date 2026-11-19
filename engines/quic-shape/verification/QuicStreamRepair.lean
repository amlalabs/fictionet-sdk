module
public import QuicStreamSend
import Table
import all Aeneas.Std.Scalar.SaturatingOps
@[expose] public section

open Aeneas Aeneas.Std Result
open alloc.vec (Vec)
open fictionet_engine_quic_shape.stream.send
open TableProofs (ok_of_spec)

namespace QuicStreamRepair

private theorem and_one_eq_zero (word : U64) :
    word &&& 1#u64 = 0#u64 ↔ (UScalar.bv word).getLsbD 0 = false := by
  have value : (word &&& 1#u64).val = word.val % 2 := by simp [Nat.and_one_is_mod]
  rw [← BitVec.testBit_toNat, UScalar.bv_toNat, Nat.testBit_zero]
  constructor
  · intro eq
    rw [eq] at value
    simp at value ⊢
    omega
  · intro clear
    apply UScalar.eq_of_val_eq
    simp at clear
    rw [value]
    simp
    omega

private theorem mask_spec (start limit : Usize) (nonempty : start.val < limit.val)
    (width : limit.val ≤ 64) :
    mask start limit ⦃ bits =>
      ∀ i, (UScalar.bv bits).getLsbD i = decide (start.val ≤ i ∧ i < limit.val) ⦄ := by
  have startFits : start.val < 64 := by omega
  have wordWidth : (64#usize).val = 64 := rfl
  unfold mask
  step with U64.ShiftLeft_spec core.num.U64.MAX start startFits as ⟨left, _, leftBits⟩
  step with Usize.sub_spec (x := 64#usize) (y := limit) (by omega) as ⟨shift, shifted, _⟩
  have shiftFits : shift.val < 64 := by omega
  step with U64.ShiftRight_spec core.num.U64.MAX shift shiftFits as ⟨right, _, rightBits⟩
  intro i
  rw [UScalar.bv_and, BitVec.getLsbD_and, leftBits, rightBits]
  change (((BitVec.allOnes 64) <<< start.val).getLsbD i &&
      ((BitVec.allOnes 64) >>> shift.val).getLsbD i) = decide (start.val ≤ i ∧ i < limit.val)
  have withinEnd : shift.val + i < 64 ↔ i < limit.val := by omega
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes]
  by_cases before : i < start.val
  · simp [before, Nat.not_le.mpr before]
  · by_cases through : i < limit.val
    · have widthHere : i < 64 := by omega
      have shortened : i - start.val < 64 := by omega
      have keep : shift.val + i < 64 := withinEnd.mpr through
      simp [before, through, Nat.le_of_not_gt before, widthHere, shortened, keep]
    · have clipped : ¬ shift.val + i < 64 := fun h => through (withinEnd.mp h)
      simp [through, clipped]

private theorem clear_end_loop_spec (word : U64) (limit : Usize) (width : limit.val ≤ 64) :
    ∀ (fuel : Nat) (start : Usize), limit.val - start.val = fuel → start.val ≤ limit.val →
      clear_end_loop word limit start ⦃ stop =>
        start.val ≤ stop.val ∧ stop.val ≤ limit.val ∧
        (∀ i, start.val ≤ i → i < stop.val → (UScalar.bv word).getLsbD i = false) ∧
        (stop.val < limit.val → (UScalar.bv word).getLsbD stop.val = true) ⦄ := by
  intro fuel
  induction fuel with
  | zero =>
    intro start distance fits
    have exhausted : ¬ start < limit := by scalar_tac
    rw [clear_end_loop.eq_1, ite_eq_right exhausted, WP.spec_ok]
    exact ⟨fits, le_rfl, fun _ _ _ => by omega, fun h => False.elim (Nat.lt_irrefl _ h)⟩
  | succ fuel ih =>
    intro start distance fits
    have scan : start < limit := by scalar_tac
    have shiftFits : start.val < 64 := by scalar_tac
    rw [clear_end_loop.eq_1, ite_eq_left scan]
    obtain ⟨shifted, ran, _, shiftedBits⟩ := ok_of_spec (U64.ShiftRight_spec word start shiftFits)
    have zeroBit : (shifted &&& 1#u64 = 0#u64) ↔ (UScalar.bv word).getLsbD start.val = false := by
      rw [and_one_eq_zero, shiftedBits, BitVec.getLsbD_ushiftRight, Nat.add_zero]
    simp only [ran, lift, bind_ok]
    cases bit : (UScalar.bv word).getLsbD start.val with
    | true =>
      have marked : ((shifted &&& 1#u64) != 0#u64) = true := by
        apply bne_iff_ne.mpr
        intro eq
        have no := zeroBit.mp eq
        rw [bit] at no
        contradiction
      simp only [marked, ↓reduceIte, WP.spec_ok]
      exact ⟨le_rfl, fits, fun _ _ _ => by omega, fun _ => bit⟩
    | false =>
      simp only [zeroBit.mpr bit, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      step as ⟨next, advanced⟩
      step with ih next (by scalar_tac) (by scalar_tac) as ⟨stop, lower, upper, clear, marked⟩
      refine ⟨by scalar_tac, upper, ?_, marked⟩
      intro i ge lt
      by_cases first : i = start.val
      · simpa only [first] using bit
      · exact clear i (by scalar_tac) lt

/-- Scan exactly the specified interval of one acknowledgement word. -/
theorem clear_end_spec (word : U64) (start limit : Usize) (nonempty : start.val < limit.val)
    (width : limit.val ≤ 64) :
    clear_end word start limit ⦃ stop =>
      start.val ≤ stop.val ∧ stop.val ≤ limit.val ∧
      (∀ i, start.val ≤ i → i < stop.val → (UScalar.bv word).getLsbD i = false) ∧
      (stop.val < limit.val → (UScalar.bv word).getLsbD stop.val = true) ⦄ := by
  unfold clear_end
  step with mask_spec start limit nonempty width as ⟨bits, selected⟩
  simp only [lift, bind_ok]
  split
  · rename_i zero
    rw [WP.spec_ok]
    refine ⟨by omega, le_rfl, ?_, fun h => False.elim (Nat.lt_irrefl _ h)⟩
    intro i lo hi
    have test := congrArg (fun value : U64 => (UScalar.bv value).getLsbD i) zero
    simpa [UScalar.bv_and, selected, lo, hi] using test
  · exact clear_end_loop_spec word limit width _ start rfl (by omega)

/-- The byte position is relative to the beginning of the owned write. -/
def markedAt {B : Type} (slot : Slot B) (offset : Nat) : Bool :=
  (slot.acknowledged.val.getD (offset / 64) 0#u64).bv.getLsbD (offset % 64)

def sought (find : FirstByte) (marked : Bool) : Bool :=
  match find with
  | .Acknowledged => marked
  | .Unacknowledged => !marked

private theorem bits_spec (find : FirstByte) (word : U64) :
    FirstByte.bits find word ⦃ masked =>
      ∀ i, i < 64 → masked.bv.getLsbD i = sought find (word.bv.getLsbD i) ⦄ := by
  cases find
  · simp [FirstByte.bits, sought, WP.spec_ok]
  · rw [FirstByte.bits, WP.spec_ok]
    intro i width
    simp [sought, width]

private theorem first_byte_loop_spec {B : Type} (slot : Slot B) (limit : Usize) (find : FirstByte)
    (covered : limit.val ≤ slot.acknowledged.val.length * 64) :
    ∀ (fuel : Nat) (start : Usize), limit.val - start.val = fuel → start.val ≤ limit.val →
      Slot.first_byte_loop slot limit find start ⦃ stop =>
        start.val ≤ stop.val ∧ stop.val ≤ limit.val ∧
        (∀ i, start.val ≤ i → i < stop.val → sought find (markedAt slot i) = false) ∧
        (stop.val < limit.val → sought find (markedAt slot stop.val) = true) ⦄ := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro start distance fits
    rw [Slot.first_byte_loop.eq_1]
    split
    · rename_i scan
      have pending : start.val < limit.val := (UScalar.lt_equiv _ _).mp scan
      step as ⟨word, wordIndex⟩
      step as ⟨bit, bitIndex⟩
      step as ⟨left, bytesLeft, _⟩
      step as ⟨room, wordRoom, _⟩
      simp only [lift, bind_ok]
      step as ⟨endBit, endIndex⟩
      have wordValue : word.val = start.val / 64 := wordIndex
      have bitValue : bit.val = start.val % 64 := bitIndex
      change left.val = limit.val - start.val at bytesLeft
      change room.val = 64 - bit.val at wordRoom
      have cap : endBit.val = bit.val + min (limit.val - start.val) (64 - bit.val) := by
        simpa only [core.cmp.impls.OrdUsize.min_val, bytesLeft, wordRoom] using endIndex
      have wordEnd : endBit.val ≤ 64 := by omega
      have wordNonempty : bit.val < endBit.val := by omega
      have indexedWord : word.val < slot.acknowledged.val.length := by omega
      step with Vec.index_usize_spec slot.acknowledged word indexedWord as ⟨bits, indexed⟩
      step with bits_spec find bits as ⟨masked, maskedBits⟩
      step with clear_end_spec masked bit endBit wordNonempty wordEnd as
        ⟨stopBit, firstBit, lastBit, clear, marked⟩
      step as ⟨count, countValue, _⟩
      step as ⟨next, nextValue⟩
      have through : next.val = start.val + (stopBit.val - bit.val) := by omega
      have decode : ∀ i, start.val ≤ i → i < start.val + (endBit.val - bit.val) →
          sought find (markedAt slot i) = masked.bv.getLsbD (bit.val + (i - start.val)) := by
        intro i lo hi
        have sameWord : i / 64 = start.val / 64 := by omega
        have bitOffset : i % 64 = start.val % 64 + (i - start.val) := by omega
        unfold markedAt
        rw [sameWord, bitOffset, ← wordValue, ← bitValue]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem indexedWord,
          Option.getD_some]
        rw [maskedBits _ (by omega), indexed]
      have clearPrefix : ∀ i, start.val ≤ i → i < next.val →
          sought find (markedAt slot i) = false := by
        intro i lo hi
        rw [decode i lo (by omega)]
        exact clear _ (by omega) (by omega)
      split
      · rename_i found
        have hit : stopBit.val < endBit.val := (UScalar.lt_equiv _ _).mp found
        rw [WP.spec_ok]
        refine ⟨by omega, by omega, clearPrefix, fun _ => ?_⟩
        rw [decode next.val (by omega) (by omega)]
        rw [show bit.val + (next.val - start.val) = stopBit.val by omega]
        exact marked hit
      · rename_i exhausted
        have tail : endBit.val ≤ stopBit.val := by scalar_tac
        have advances : start.val < next.val := by omega
        obtain ⟨stop, ran, lo, hi, rest, hit⟩ :=
          ok_of_spec (ih (limit.val - next.val) (by omega) next rfl (by omega))
        rw [ran, WP.spec_ok]
        refine ⟨by omega, hi, ?_, hit⟩
        intro i lower upper
        by_cases before : i < next.val
        · exact clearPrefix i lower before
        · exact rest i (by omega) upper
    · rename_i exhausted
      have exhaustedOrder : limit.val ≤ start.val := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨fits, le_rfl, fun _ _ _ => by omega, fun h => False.elim (Nat.lt_irrefl _ h)⟩

/-- The scan stops at the earliest byte of the requested acknowledgement
status, or at the interval end if no such byte occurs. -/
theorem first_byte_spec {B : Type} (inst : core.convert.AsRef B (Slice U8)) (slot : Slot B)
    (start limit : Usize) (find : FirstByte) (ordered : start.val ≤ limit.val)
    (covered : limit.val ≤ slot.acknowledged.val.length * 64) :
    Slot.first_byte inst slot start limit find ⦃ stop =>
      start.val ≤ stop.val ∧ stop.val ≤ limit.val ∧
      (∀ i, start.val ≤ i → i < stop.val → sought find (markedAt slot i) = false) ∧
      (stop.val < limit.val → sought find (markedAt slot stop.val) = true) ⦄ := by
  exact first_byte_loop_spec slot limit find covered _ start rfl ordered

/-- The bitmap must cover the valid range lent by this occupied slot. -/
def ValidEntry {B : Type} (view : B → Slice U8) (slot : Slot B) (entry : Entry B) : Prop :=
  QuicStreamSend.RangeValid view entry.span ∧
    entry.span.end.val - entry.span.start.val ≤ slot.acknowledged.val.length * 64

def Repaired {B : Type} (view : B → Slice U8) (slot : Slot B) (entry : Entry B)
    (offset sentEnd budget : Nat) (bytes : Slice U8) : Prop :=
  let start := offset - entry.offset.val
  let size := entry.span.end.val - entry.span.start.val
  if offset < entry.offset.val ∨ size ≤ start ∨ sentEnd ≤ offset then bytes.val = []
  else
    let limit := min size (min (start + budget) (sentEnd - entry.offset.val))
    ∃ stop, start ≤ stop ∧ stop ≤ limit ∧
      (∀ i, start ≤ i → i < stop → markedAt slot i = false) ∧
      (stop < limit → markedAt slot stop = true) ∧
      bytes.val = ((view entry.span.bytes).val.slice entry.span.start.val entry.span.end.val).slice
        start stop

private theorem u64_usize (n : U64) (fits : n.val ≤ Usize.max) :
    (UScalar.cast .Usize n).val = n.val := by
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
  scalar_tac

private theorem saturatingOffset (a b : U64) :
    (core.num.U64.saturating_sub a b).val = a.val - b.val := by
  unfold core.num.U64.saturating_sub
  simp only [UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat, Nat.zero_max]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le ..) a.bv.isLt)

def endOffset {B : Type} (entry : Entry B) : Nat :=
  entry.offset.val + (entry.span.end.val - entry.span.start.val)

/-- An owned byte in the lost transmission that has not been acknowledged. -/
def Pending {B : Type} (slot : Slot B) (entry : Entry B) (start stop pos : Nat) : Prop :=
  start ≤ pos ∧ pos < stop ∧ entry.offset.val ≤ pos ∧ pos < endOffset entry ∧
    markedAt slot (pos - entry.offset.val) = false

def First (pending : Nat → Prop) (pos : Nat) : Prop :=
  pending pos ∧ ∀ earlier, earlier < pos → ¬ pending earlier

theorem first_unacknowledged_spec {B : Type} (inst : core.convert.AsRef B (Slice U8))
    (view : B → Slice U8) (slot : Slot B) (entry : Entry B) (present : slot.entry = some entry)
    (valid : ValidEntry view slot entry) (start stop : U64) :
    Slot.first_unacknowledged inst slot start stop ⦃ out =>
      match out with
      | none => ∀ pos, ¬ Pending slot entry start.val stop.val pos
      | some pos => First (Pending slot entry start.val stop.val) pos.val ⦄ := by
  unfold Slot.first_unacknowledged
  simp only [present, OctetsProofs.piece_len_spec, bind_ok, lift]
  let size := core.num.Usize.saturating_sub entry.span.end entry.span.start
  let lower := core.num.U64.saturating_sub start entry.offset
  let upper := core.cmp.impls.OrdU64.min (core.num.U64.saturating_sub stop entry.offset)
    (UScalar.cast .U64 size)
  have sizeVal : size.val = entry.span.end.val - entry.span.start.val :=
    QuicStreamSend.saturatingSize entry.span.end entry.span.start
  have lowerVal : lower.val = start.val - entry.offset.val := saturatingOffset ..
  have upperVal : upper.val = min (stop.val - entry.offset.val) size.val := by
    simp [upper, saturatingOffset]
  have inside : ∀ pos, start.val ≤ pos → pos < stop.val → entry.offset.val ≤ pos →
      pos < endOffset entry → lower.val ≤ pos - entry.offset.val ∧
        pos - entry.offset.val < upper.val := by
    intro pos startLe stopLt baseLe endLt
    unfold endOffset at endLt
    omega
  change (if upper ≤ lower then _ else _) ⦃ _ ⦄
  split
  · rename_i empty
    rw [WP.spec_ok]
    rintro pos ⟨a, b, c, d, _⟩
    obtain ⟨lo, hi⟩ := inside pos a b c d
    scalar_tac
  · rename_i nonempty
    have order : lower.val < upper.val := by scalar_tac
    have upperFits : upper.val ≤ Usize.max := by
      have bound : size.val ≤ Usize.max := by scalar_tac
      omega
    have lowerFits : lower.val ≤ Usize.max := by omega
    let lo := UScalar.cast .Usize lower
    let hi := UScalar.cast .Usize upper
    have loVal : lo.val = lower.val := u64_usize lower lowerFits
    have hiVal : hi.val = upper.val := u64_usize upper upperFits
    have scanOrder : lo.val ≤ hi.val := by omega
    have covered : hi.val ≤ slot.acknowledged.val.length * 64 := by
      have := valid.2
      omega
    step with first_byte_spec inst slot lo hi .Unacknowledged scanOrder covered as
      ⟨pos, atLeast, atMost, skipped, found⟩
    change lo.val ≤ pos.val at atLeast
    change pos.val ≤ hi.val at atMost
    change ∀ i, lo.val ≤ i → i < pos.val →
      sought .Unacknowledged (markedAt slot i) = false at skipped
    rw [loVal] at atLeast skipped
    rw [hiVal] at atMost
    split
    · rename_i empty
      have all : pos.val = upper.val := by
        have := congrArg UScalar.val empty
        rwa [QuicStreamSend.usize_u64] at this
      rw [WP.spec_ok]
      rintro earlier ⟨a, b, c, d, bit⟩
      obtain ⟨lower, upper⟩ := inside earlier a b c d
      have bad := skipped (earlier - entry.offset.val) (by omega) (by omega)
      simp [bit, sought] at bad
    · rename_i presentByte
      have hit : pos.val < upper.val := by
        have diff : pos.val ≠ upper.val := by
          intro eq
          apply presentByte
          exact UScalar.eq_of_val_eq ((QuicStreamSend.usize_u64 pos).trans eq)
        omega
      have hBound : stop.val ≤ U64.max := by scalar_tac
      have sum : entry.offset.val + pos.val < stop.val := by omega
      step with U64.add_spec (x := entry.offset) (y := UScalar.cast .U64 pos)
        (by rw [QuicStreamSend.usize_u64]; omega) as ⟨absolute, absoluteVal⟩
      change absolute.val = entry.offset.val + (UScalar.cast .U64 pos).val at absoluteVal
      rw [QuicStreamSend.usize_u64] at absoluteVal
      have isClear := found (by omega : pos.val < hi.val)
      simp [sought] at isClear
      refine ⟨⟨by omega, by omega, by omega, ?_, ?_⟩, ?_⟩
      · unfold endOffset
        omega
      · rwa [show absolute.val - entry.offset.val = pos.val by omega]
      · rintro earlier earlierLt ⟨a, b, c, d, bit⟩
        obtain ⟨earlierLo, _⟩ := inside earlier a b c d
        have bad := skipped (earlier - entry.offset.val) (by omega) (by omega)
        simp [sought, bit] at bad

private theorem get_slice {A : Type} (bytes : Slice A) (start stop : Usize)
    (ordered : start.val ≤ stop.val) (fits : stop.val ≤ bytes.val.length) :
    core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice A) bytes ⟨start, stop⟩
      ⦃ out => ∃ part, out = some part ∧ part.val = bytes.val.slice start.val stop.val ⦄ := by
  have within : start ≤ stop ∧ stop ≤ Slice.length bytes := by
    constructor <;> scalar_tac
  simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get, within]

/-- The translated slot lends exactly the contiguous clear prefix at the
requested offset, with all three range bounds and the bytes from the owner. -/
theorem slot_repair_spec {B : Type} (inst : core.convert.AsRef B (Slice U8))
    (view : B → Slice U8) (law : OctetsProofs.BufferView inst view) (slot : Slot B)
    (offset sentEnd : U64) (budget : Usize)
    (valid : ∀ entry, slot.entry = some entry → ValidEntry view slot entry) :
    Slot.repair inst slot offset sentEnd budget ⦃ bytes =>
      match slot.entry with
      | none => bytes.val = []
      | some entry => Repaired view slot entry offset.val sentEnd.val budget.val bytes ⦄ := by
  unfold Slot.repair
  split
  · rename_i absent
    simp [absent, WP.spec_ok, Std.Array.empty]
  · rename_i entry present
    obtain ⟨⟨ordered, backing⟩, covered⟩ := valid entry present
    simp only [present, OctetsProofs.piece_len_spec, bind_ok]
    let size := core.num.Usize.saturating_sub entry.span.end entry.span.start
    have sizeValue : size.val = entry.span.end.val - entry.span.start.val :=
      QuicStreamSend.saturatingSize _ _
    change (if offset < entry.offset then _ else _) ⦃ bytes =>
      Repaired view slot entry offset.val sentEnd.val budget.val bytes ⦄
    split
    · rename_i before
      simp [Repaired, (UScalar.lt_equiv _ _).mp before, Std.Array.empty]
    · rename_i before
      have inside : entry.offset.val ≤ offset.val := by scalar_tac
      step with U64.sub_spec (x := offset) (y := entry.offset) inside as ⟨relative, startVal, _⟩
      simp only [lift, bind_ok]
      split
      · rename_i outside
        have excluded : size.val ≤ relative.val ∨ sentEnd.val ≤ offset.val := by
          simpa [Bool.or_eq_true, UScalar.le_equiv, QuicStreamSend.usize_u64] using outside
        simp [Repaired, ← sizeValue, ← startVal, excluded, Std.Array.empty]
      · rename_i admitted
        have constraints : relative.val < size.val ∧ offset.val < sentEnd.val := by
          simpa [Bool.or_eq_true, UScalar.le_equiv, QuicStreamSend.usize_u64, not_or, Nat.not_le] using admitted
        have startFits : relative.val ≤ Usize.max := by scalar_tac
        let start := UScalar.cast .Usize relative
        have startEq : start.val = offset.val - entry.offset.val :=
          (u64_usize relative startFits).trans startVal
        let upper := core.cmp.impls.OrdUsize.min size (core.num.Usize.saturating_add start budget)
        have upperEq : upper.val = min size.val (start.val + budget.val) := by
          have sizeFits : size.val ≤ UScalar.max .Usize := by scalar_tac
          dsimp only [upper]
          rw [core.cmp.impls.OrdUsize.min_val, core.num.Usize.saturating_add_val_eq]
          omega
        step as ⟨remaining, remainingVal, _⟩
        let stop64 := core.cmp.impls.OrdU64.min (UScalar.cast .U64 upper) remaining
        have stop64Val : stop64.val = min upper.val (sentEnd.val - entry.offset.val) := by
          simp only [stop64, core.cmp.impls.OrdU64.min_val, QuicStreamSend.usize_u64, remainingVal]
        have stopFits : stop64.val ≤ Usize.max := by rw [stop64Val]; scalar_tac
        let limit := UScalar.cast .Usize stop64
        have limitVal : limit.val =
            min size.val (min (start.val + budget.val) (sentEnd.val - entry.offset.val)) := by
          rw [u64_usize stop64 stopFits, stop64Val, upperEq, min_assoc]
        have fromStart : start.val ≤ limit.val := by
          rw [limitVal, startEq]
          omega
        have inBitmap : limit.val ≤ slot.acknowledged.val.length * 64 := by omega
        step with first_byte_spec inst slot start limit .Acknowledged fromStart inBitmap as
          ⟨stop, lo, hi, clear, marked⟩
        unfold fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref
        rw [law, bind_ok]
        step with get_slice (view entry.span.bytes) entry.span.start entry.span.end ordered backing as
          ⟨part, piece, presentPiece, contents⟩
        rw [presentPiece, bind_ok]
        have pieceSize : piece.val.length = size.val := by
          rw [contents, List.slice, List.length_take, List.length_drop, sizeValue]
          omega
        have stopLimit : stop.val ≤ limit.val := hi
        have sliceFits : stop.val ≤ piece.val.length := by
          rw [pieceSize]
          apply stopLimit.trans
          rw [limitVal]
          exact min_le_left _ _
        step with get_slice piece start stop lo sliceFits as ⟨out, bytes, presentBytes, selected⟩
        rw [presentBytes, WP.spec_ok]
        have allowed : ¬ (offset.val < entry.offset.val ∨
            entry.span.end.val - entry.span.start.val ≤ offset.val - entry.offset.val ∨
            sentEnd.val ≤ offset.val) := by omega
        simp only [Repaired, ite_eq_right allowed]
        have limitEq : limit.val = min (entry.span.end.val - entry.span.start.val)
            (min (offset.val - entry.offset.val + budget.val) (sentEnd.val - entry.offset.val)) := by
          rw [limitVal, sizeValue, startEq]
        refine ⟨stop.val, ?_, ?_, ?_, ?_, ?_⟩
        · rw [← startEq]
          exact lo
        · rw [← limitEq]
          exact hi
        · rw [← startEq]
          exact clear
        · rw [← limitEq]
          exact marked
        · rw [← contents, ← startEq]
          exact selected

def entryAtIndex {B : Type} (s : SendBuffer B) (i : Nat) : Option (Entry B) :=
  s.order.val[i]?.bind (QuicStreamSend.entryAt s.slots)

/-- The live positions all hold owners, ordered by their write offsets. -/
structure SearchLayout {B : Type} (s : SendBuffer B) : Prop where
  slots : QuicStreamSend.Layout s
  liveBound : s.live.val ≤ s.order.val.length
  present : ∀ i, i < s.live.val → ∃ entry, entryAtIndex s i = some entry
  sorted : ∀ i j a b, i < j → j < s.live.val →
    entryAtIndex s i = some a → entryAtIndex s j = some b → a.offset.val < b.offset.val

def Eligible {B : Type} (s : SendBuffer B) (offset : U64) (i : Nat) : Prop :=
  ∃ entry, entryAtIndex s i = some entry ∧ entry.offset.val ≤ offset.val

private theorem repair_partition_loop_spec {B : Type} (s : SendBuffer B)
    (layout : SearchLayout s) (offset : U64) :
    ∀ (fuel : Nat) (lower upper : Usize), upper.val - lower.val = fuel →
      lower.val ≤ upper.val → upper.val ≤ s.live.val →
      (∀ i, i < lower.val → Eligible s offset i) →
      (∀ i, upper.val ≤ i → i < s.live.val → ¬ Eligible s offset i) →
      SendBuffer.repair_partition_loop s.slots s.order offset lower upper ⦃ pos =>
        pos.val ≤ s.live.val ∧ (∀ i, i < pos.val → Eligible s offset i) ∧
          (∀ i, pos.val ≤ i → i < s.live.val → ¬ Eligible s offset i) ⦄ := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro lower upper distance ordered within preceding following
    rw [SendBuffer.repair_partition_loop.eq_1]
    split
    · rename_i search
      have nonempty : lower.val < upper.val := (UScalar.lt_equiv _ _).mp search
      step as ⟨width, widthVal, _⟩
      step as ⟨half, halfVal⟩
      step as ⟨mid, midVal⟩
      have middle : lower.val ≤ mid.val ∧ mid.val < upper.val := by scalar_tac
      have inLive : mid.val < s.live.val := by omega
      have inOrder : mid.val < s.order.val.length := by have := layout.liveBound; omega
      step with Vec.index_usize_spec s.order mid inOrder as ⟨slot, index⟩
      have tracked : slot.val < s.slots.val.length := by
        rw [index]
        exact layout.slots.indices _ (List.getElem_mem _)
      step with Vec.index_usize_spec s.slots slot tracked as ⟨stored, row⟩
      obtain ⟨entry, present⟩ := layout.present mid.val inLive
      have storedEntry : stored.entry = some entry := by
        simpa only [entryAtIndex, QuicStreamSend.entryAt, List.getElem?_eq_getElem inOrder,
          Option.bind_some, ← index, List.getElem?_eq_getElem tracked, ← row] using present
      simp only [storedEntry]
      split
      · rename_i atOrBefore
        have allowed : entry.offset.val ≤ offset.val := (UScalar.le_equiv _ _).mp atOrBefore
        step as ⟨next, nextVal⟩
        exact ih (upper.val - next.val) (by scalar_tac) next upper rfl (by scalar_tac)
          within (fun i h => by
            by_cases equal : i = mid.val
            · subst i
              exact ⟨entry, present, allowed⟩
            · have earlier := layout.present i (by scalar_tac)
              obtain ⟨prior, found⟩ := earlier
              have less := layout.sorted i mid.val prior entry (by scalar_tac) inLive found present
              exact ⟨prior, found, by omega⟩) following
      · rename_i after
        have exceeds : offset.val < entry.offset.val := by scalar_tac
        refine ih (mid.val - lower.val) (by omega) lower mid rfl middle.1
          (by omega) preceding ?_
        rintro j above inLive ⟨later, located, fits⟩
        by_cases equal : j = mid.val
        · subst j
          rw [present, Option.some.injEq] at located
          subst later
          omega
        · have larger := layout.sorted mid.val j entry later (by omega) inLive present located
          omega
    · rename_i done
      have meeting : upper.val = lower.val := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨by omega, preceding, fun i h => following i (by omega)⟩

theorem repair_partition_spec {B : Type} (inst : core.convert.AsRef B (Slice U8))
    (s : SendBuffer B) (layout : SearchLayout s) (offset : U64) :
    SendBuffer.repair_partition inst s offset ⦃ pos =>
      pos.val ≤ s.live.val ∧ (∀ i, i < pos.val → Eligible s offset i) ∧
        (∀ i, pos.val ≤ i → i < s.live.val → ¬ Eligible s offset i) ⦄ := by
  exact repair_partition_loop_spec s layout offset _ 0#usize s.live rfl (by scalar_tac) le_rfl
    (fun _ h => by scalar_tac) (fun _ a b => by omega)

/-- The actual translated lookup refuses an empty predecessor set. On success
it chooses the last live write starting at or before the requested offset. -/
theorem repair_slot_spec {B : Type} (inst : core.convert.AsRef B (Slice U8))
    (s : SendBuffer B) (layout : SearchLayout s) (offset : U64) :
    SendBuffer.repair_slot inst s offset ⦃ out =>
      match out with
      | none => ∀ i, i < s.live.val → ¬ Eligible s offset i
      | some slot => ∃ i, i < s.live.val ∧ s.order.val[i]? = some slot ∧
          Eligible s offset i ∧ ∀ j, i < j → j < s.live.val → ¬ Eligible s offset j ⦄ := by
  unfold SendBuffer.repair_slot
  step with repair_partition_spec inst s layout offset as ⟨pos, within, preceding, following⟩
  split
  · rename_i empty
    have zero : pos.val = 0 := by rw [empty]; rfl
    rw [WP.spec_ok]
    exact fun i h => following i (by omega) h
  · rename_i nonzero
    have positive : 0 < pos.val := by scalar_tac
    step as ⟨prev, prevVal, _⟩
    have live : prev.val < s.live.val := by scalar_tac
    have order : prev.val < s.order.val.length := by have := layout.liveBound; omega
    step with Vec.index_usize_spec s.order prev order as ⟨slot, index⟩
    refine ⟨prev.val, live, ?_, preceding _ (by scalar_tac), ?_⟩
    · simp only [index, List.getElem?_eq_getElem order]
    · exact fun j after fits => following j (by scalar_tac) fits

/-- The public selector returns empty if there is no predecessor, or uses
exactly the last live owner starting at or before the requested offset. -/
theorem repair_spec {B : Type} (inst : core.convert.AsRef B (Slice U8))
    (view : B → Slice U8) (law : OctetsProofs.BufferView inst view)
    (s : SendBuffer B) (layout : SearchLayout s) (offset sentEnd : U64) (budget : Usize)
    (valid : ∀ slot ∈ s.slots.val, ∀ entry, slot.entry = some entry → ValidEntry view slot entry) :
    SendBuffer.repair inst s offset sentEnd budget ⦃ bytes =>
      ((∀ i, i < s.live.val → ¬ Eligible s offset i) ∧ bytes.val = []) ∨
      ∃ i slot entry, i < s.live.val ∧ (∀ j, i < j → j < s.live.val → ¬ Eligible s offset j) ∧
        entryAtIndex s i = some entry ∧ entry.offset.val ≤ offset.val ∧
        slot ∈ s.slots.val ∧ slot.entry = some entry ∧
        Repaired view slot entry offset.val sentEnd.val budget.val bytes ⦄ := by
  unfold SendBuffer.repair
  step with repair_slot_spec inst s layout offset as ⟨chosen, search⟩
  cases chosen with
  | none =>
    rw [WP.spec_ok]
    exact Or.inl ⟨search, rfl⟩
  | some index =>
    obtain ⟨i, live, atIndex, ⟨entry, stored, eligible⟩, last⟩ := search
    have inOrder : i < s.order.val.length := by have := layout.liveBound; omega
    have tracks : s.order.val[i] = index := by simpa [List.getElem?_eq_getElem inOrder] using atIndex
    have inSlots : index.val < s.slots.val.length := by
      rw [← tracks]
      exact layout.slots.indices _ (List.getElem_mem _)
    step with Vec.index_usize_spec s.slots index inSlots as ⟨slot, row⟩
    have member : slot ∈ s.slots.val := by rw [row]; exact List.getElem_mem _
    have occupied : slot.entry = some entry := by
      simpa only [entryAtIndex, QuicStreamSend.entryAt, atIndex, Option.bind_some,
        List.getElem?_eq_getElem inSlots, ← row] using stored
    step with slot_repair_spec inst view law slot offset sentEnd budget (valid slot member) as
      ⟨bytes, exactRepair⟩
    exact Or.inr ⟨i, slot, entry, live, last, stored, eligible, member, occupied,
      by simpa only [occupied] using exactRepair⟩

def SlotAt {B : Type} (s : SendBuffer B) (i : Nat) (index : Usize) (slot : Slot B) : Prop :=
  s.order.val[i]? = some index ∧ s.slots.val[index.val]? = some slot

private theorem entry_of_slot {B : Type} {s : SendBuffer B} {i : Nat} {index : Usize}
    {slot : Slot B} (atSlot : SlotAt s i index slot) : entryAtIndex s i = slot.entry := by
  simp [entryAtIndex, QuicStreamSend.entryAt, atSlot.1, atSlot.2]

def PendingAt {B : Type} (s : SendBuffer B) (i start stop pos : Nat) : Prop :=
  ∃ index slot entry, SlotAt s i index slot ∧ slot.entry = some entry ∧
    Pending slot entry start stop pos

private theorem pending_of_slot {B : Type} {s : SendBuffer B} {i start stop pos : Nat}
    {index : Usize} {slot : Slot B} {entry : Entry B}
    (atSlot : SlotAt s i index slot) (stored : slot.entry = some entry) :
    PendingAt s i start stop pos ↔ Pending slot entry start stop pos := by
  constructor
  · rintro ⟨index', slot', entry', atSlot', stored', pending⟩
    obtain ⟨idx, row⟩ := atSlot'
    rw [atSlot.1, Option.some.injEq] at idx
    subst index'
    rw [atSlot.2, Option.some.injEq] at row
    subst slot'
    rw [stored, Option.some.injEq] at stored'
    subst entry'
    exact pending
  · exact fun pending => ⟨index, slot, entry, atSlot, stored, pending⟩

/-- Live writes occupy disjoint intervals in write order. Released writes
can leave gaps between them. -/
def Disjoint {B : Type} (s : SendBuffer B) : Prop :=
  ∀ i j a b, i < j → j < s.live.val →
    entryAtIndex s i = some a → entryAtIndex s j = some b → endOffset a ≤ b.offset.val

private def PositionResult {B : Type} (s : SendBuffer B) (beginIndex start stop : Nat)
    (out : Option (Usize × U64)) : Prop :=
  match out with
  | none => ∀ i, beginIndex ≤ i → i < s.live.val → ∀ pos, ¬ PendingAt s i start stop pos
  | some (index, pos) =>
      ∃ i slot entry, beginIndex ≤ i ∧ i < s.live.val ∧ SlotAt s i index slot ∧
        slot.entry = some entry ∧ First (Pending slot entry start stop) pos.val ∧
        (∀ j, beginIndex ≤ j → j < i → ∀ earlier, ¬ PendingAt s j start stop earlier)

private theorem repair_position_loop_spec {B : Type} (inst : core.convert.AsRef B (Slice U8))
    (view : B → Slice U8) (s : SendBuffer B) (layout : SearchLayout s)
    (valid : ∀ slot ∈ s.slots.val, ∀ entry, slot.entry = some entry → ValidEntry view slot entry)
    (start stop : U64) : ∀ (fuel : Nat) (cursor : Usize), s.live.val - cursor.val = fuel →
    SendBuffer.repair_position_loop inst s start stop cursor
      ⦃ out => PositionResult s cursor.val start.val stop.val out ⦄ := by
  intro fuel
  induction fuel with
  | zero =>
    intro cursor distance
    have done : ¬ cursor < s.live := by scalar_tac
    rw [SendBuffer.repair_position_loop.eq_1, ite_eq_right done, WP.spec_ok]
    exact fun _ lo hi => False.elim (by omega)
  | succ fuel ih =>
    intro cursor distance
    have scan : cursor < s.live := by scalar_tac
    rw [SendBuffer.repair_position_loop.eq_1, ite_eq_left scan]
    have live : cursor.val < s.live.val := by scalar_tac
    have inOrder : cursor.val < s.order.val.length := live.trans_le layout.liveBound
    step with Vec.index_usize_spec s.order cursor inOrder as ⟨index, ordered⟩
    have inSlots : index.val < s.slots.val.length := by
      rw [ordered]
      exact layout.slots.indices _ (List.getElem_mem _)
    step with Vec.index_usize_spec s.slots index inSlots as ⟨slot, physical⟩
    have atSlot : SlotAt s cursor.val index slot := by
      simp [SlotAt, List.getElem?_eq_getElem inOrder, ordered, physical]
    obtain ⟨entry, atEntry⟩ := layout.present cursor.val live
    have present : slot.entry = some entry := (entry_of_slot atSlot).symm.trans atEntry
    have within := valid slot (by rw [physical]; exact List.getElem_mem _) entry present
    step with first_unacknowledged_spec inst view slot entry present within start stop as
      ⟨first, firstSpec⟩
    cases first with
    | some result =>
      rw [WP.spec_ok]
      exact ⟨cursor.val, slot, entry, le_rfl, live, atSlot, present, firstSpec,
        fun _ a b => False.elim (by omega)⟩
    | none =>
      rw [present]
      change (if stop ≤ entry.offset then _ else _) ⦃ _ ⦄
      split
      · rename_i beyond
        have far : stop.val ≤ entry.offset.val := by scalar_tac
        rw [WP.spec_ok]
        intro i lo hi pos
        rintro ⟨index', slot', entry', atSlot', present', _, before, after, _, _⟩
        have there := (entry_of_slot atSlot').trans present'
        have sorted : entry.offset.val ≤ entry'.offset.val := by
          by_cases same : i = cursor.val
          · subst i
            rw [atEntry, Option.some.injEq] at there
            rw [there]
          · exact (layout.sorted _ _ _ _ (by omega) hi atEntry there).le
        omega
      · step as ⟨next, nextVal⟩
        obtain ⟨out, ran, post⟩ := ok_of_spec (ih next (by scalar_tac))
        rw [ran, WP.spec_ok]
        have skipped : ∀ pos, ¬ PendingAt s cursor.val start.val stop.val pos :=
          fun pos h => firstSpec pos ((pending_of_slot atSlot present).mp h)
        cases out with
        | none =>
          intro i lo hi pos
          by_cases same : i = cursor.val
          · simpa [same] using skipped pos
          · exact post i (by scalar_tac) hi pos
        | some pair =>
          obtain ⟨index', first'⟩ := pair
          obtain ⟨i, row, saved, ge, hi, located, value, candidate, earlier⟩ := post
          refine ⟨i, row, saved, by scalar_tac, hi, located, value, candidate, ?_⟩
          intro j lo lt pos
          by_cases same : j = cursor.val
          · simpa [same] using skipped pos
          · exact earlier j (by scalar_tac) lt pos

private theorem repair_position_spec {B : Type} (inst : core.convert.AsRef B (Slice U8))
    (view : B → Slice U8) (s : SendBuffer B) (layout : SearchLayout s) (disjoint : Disjoint s)
    (valid : ∀ slot ∈ s.slots.val, ∀ entry, slot.entry = some entry → ValidEntry view slot entry)
    (start stop : U64) : SendBuffer.repair_position inst s start stop ⦃ out =>
      PositionResult s 0 start.val stop.val out ⦄ := by
  unfold SendBuffer.repair_position
  step with repair_partition_spec inst s layout start as ⟨part, bound, preceding, _⟩
  let beginIndex := core.num.Usize.saturating_sub part 1#usize
  have fromVal : beginIndex.val = part.val - 1 := QuicStreamSend.saturatingSize ..
  have skipped : ∀ i, i < beginIndex.val → ∀ pos, ¬ PendingAt s i start.val stop.val pos := by
    rintro i lt pos ⟨index, slot, entry, atSlot, stored, afterStart, _, _, beforeEnd, _⟩
    have fromLive : beginIndex.val < s.live.val := by omega
    obtain ⟨later, present, below⟩ := preceding beginIndex.val (by omega)
    have ordered := disjoint i beginIndex.val entry later lt fromLive
      ((entry_of_slot atSlot).trans stored) present
    omega
  simp only [lift, bind_ok]
  step with repair_position_loop_spec inst view s layout valid start stop _ beginIndex rfl as
    ⟨out, result⟩
  cases out with
  | none =>
    intro i _ hi pos
    by_cases before : i < beginIndex.val
    · exact skipped i before pos
    · exact result i (Nat.le_of_not_gt before) hi pos
  | some pair =>
    obtain ⟨index, first⟩ := pair
    obtain ⟨i, slot, entry, _, hi, atSlot, present, candidate, earlier⟩ := result
    refine ⟨i, slot, entry, Nat.zero_le _, hi, atSlot, present, candidate, ?_⟩
    intro j _ lt pos
    by_cases before : j < beginIndex.val
    · exact skipped j before pos
    · exact earlier j (Nat.le_of_not_gt before) lt pos

/-- The next repair returns the earliest pending byte among the live
owners and the exact nonempty contiguous slice from that owner. If it
returns `none`, the budget is zero or the lost interval has no pending byte. -/
theorem repair_next_spec {B : Type} (inst : core.convert.AsRef B (Slice U8))
    (view : B → Slice U8) (law : OctetsProofs.BufferView inst view)
    (s : SendBuffer B) (layout : SearchLayout s) (disjoint : Disjoint s)
    (valid : ∀ slot ∈ s.slots.val, ∀ entry, slot.entry = some entry → ValidEntry view slot entry)
    (start stop : U64) (budget : Usize) : SendBuffer.repair_next inst s start stop budget ⦃ out =>
      match out with
      | none => budget.val = 0 ∨ ∀ i, i < s.live.val → ∀ pos, ¬ PendingAt s i start.val stop.val pos
      | some (pos, bytes) =>
          (∃ index slot entry i, i < s.live.val ∧ SlotAt s i index slot ∧ slot.entry = some entry ∧
            Pending slot entry start.val stop.val pos.val ∧
            Repaired view slot entry pos.val stop.val budget.val bytes) ∧
          (∀ i earlier, i < s.live.val → earlier < pos.val → ¬ PendingAt s i start.val stop.val earlier) ∧
          bytes.val ≠ [] ⦄ := by
  unfold SendBuffer.repair_next
  split
  · rename_i refuse
    rw [WP.spec_ok]
    simp only [Bool.or_eq_true, decide_eq_true_eq, UScalar.le_equiv, UScalar.eq_equiv] at refuse
    rcases refuse with empty | zero
    · right
      rintro i _ pos ⟨_, _, _, _, _, lo, hi, _⟩
      omega
    · exact Or.inl zero
  · rename_i scan
    simp only [Bool.or_eq_true, decide_eq_true_eq, UScalar.le_equiv, UScalar.eq_equiv, not_or] at scan
    have positive : 0 < budget.val := by have := scan.2; scalar_tac
    step with repair_position_spec inst view s layout disjoint valid start stop as ⟨out, result⟩
    cases out with
    | none =>
      rw [WP.spec_ok]
      exact Or.inr (fun i hi => result i (Nat.zero_le _) hi)
    | some pair =>
      obtain ⟨index, pos⟩ := pair
      obtain ⟨i, slot, entry, _, inLive, atSlot, present, ⟨pending, first⟩, preceding⟩ := result
      obtain ⟨inSlots, located⟩ := List.getElem?_eq_some_iff.mp atSlot.2
      have slotIn : slot ∈ s.slots.val := by rw [← located]; exact List.getElem_mem _
      step with Vec.index_usize_spec s.slots index inSlots as ⟨actual, actualEq⟩
      rw [actualEq, located]
      step with slot_repair_spec inst view law slot pos stop budget (valid slot slotIn) as
        ⟨bytes, repaired⟩
      rw [present] at repaired
      refine ⟨⟨index, slot, entry, i, inLive, atSlot, present, pending, repaired⟩, ?_, ?_⟩
      · intro j earlier jLive before other
        rcases Nat.lt_trichotomy j i with prior | equal | after
        · exact preceding j (Nat.zero_le _) prior earlier other
        · subst j
          exact first earlier before ((pending_of_slot atSlot present).mp other)
        · obtain ⟨_, _, entry', there, stored, _, _, atOrAbove, _, _⟩ := other
          have afterEnd := disjoint i j entry entry' after jLive
            ((entry_of_slot atSlot).trans present) ((entry_of_slot there).trans stored)
          have beforeEnd := pending.2.2.2.1
          omega
      · obtain ⟨_, beforeStop, atOrAbove, beforeOwnerEnd, clear⟩ := pending
        unfold endOffset at beforeOwnerEnd
        have allowed : ¬ (pos.val < entry.offset.val ∨
          entry.span.end.val - entry.span.start.val ≤ pos.val - entry.offset.val ∨
          stop.val ≤ pos.val) := by omega
        simp only [Repaired, ite_eq_right allowed] at repaired
        obtain ⟨endByte, lo, hi, _, hit, lent⟩ := repaired
        have nonempty : pos.val - entry.offset.val < endByte := by
          by_contra le
          have eq : pos.val - entry.offset.val = endByte := by omega
          have room : endByte < min (entry.span.end.val - entry.span.start.val)
              (min (pos.val - entry.offset.val + budget.val) (stop.val - entry.offset.val)) := by omega
          have marked := hit room
          rw [← eq, clear] at marked
          contradiction
        obtain ⟨⟨ordered, backing⟩, _⟩ := valid slot slotIn entry present
        have length : bytes.val.length = endByte - (pos.val - entry.offset.val) := by
          simp only [lent, List.slice, List.length_take, List.length_drop]
          omega
        intro empty
        rw [empty, List.length_nil] at length
        omega

#print axioms first_byte_spec
#print axioms slot_repair_spec
#print axioms repair_slot_spec
#print axioms repair_spec
#print axioms repair_next_spec

end QuicStreamRepair
