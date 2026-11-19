module
public import QuicStreamControl
public import OctetsProofs
import Table
import all Aeneas.Std.Scalar.SaturatingOps
@[expose] public section

open Aeneas Aeneas.Std Result
open alloc.vec (Vec)
open fictionet_engine_quic_shape.stream (ID_LIMIT)
open fictionet_engine_quic_shape.stream.send
open QuicStreamControl (sendLimits)
open QuicStreamAdmission (owned)

namespace QuicStreamSend

abbrev Piece := fictionet_core.piece.Piece

def backingBytes {B : Type} (view : B → Slice U8) (b : B) : List UInt8 :=
  (view b).val.map fun byte => UInt8.ofNat byte.val

def RangeValid {B : Type} (view : B → Slice U8) (p : Piece B) : Prop :=
  p.start.val ≤ p.end.val ∧ p.end.val ≤ (view p.bytes).val.length

theorem validRangeSize {B : Type} (view : B → Slice U8) (p : Piece B)
    (within : RangeValid view p) :
    (owned (backingBytes view) p).bytes.length = p.end.val - p.start.val := by
  obtain ⟨start, finish⟩ := within
  simp only [owned, List.length_take, List.length_drop, backingBytes, List.length_map]
  omega

theorem saturatingSize (a b : Usize) :
    (core.num.Usize.saturating_sub a b).val = a.val - b.val := by
  unfold core.num.Usize.saturating_sub
  simp only [UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat, Nat.zero_max]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le ..) a.bv.isLt)

def footprint {B : Type} (view : B → Slice U8) (entry : Entry B) :
    Nat × QuicStreamSpec.Footprint :=
  (entry.offset.val, (owned (backingBytes view) entry.span).footprint)

def entryAt {B : Type} (slots : Vec (Slot B)) (slot : Usize) : Option (Entry B) :=
  slots.val[slot.val]?.bind (·.entry)

def entries {B : Type} (s : SendBuffer B) : List (Entry B) :=
  (s.order.val.take s.live.val).filterMap (entryAt s.slots)

def owners {B : Type} (view : B → Slice U8) (s : SendBuffer B) :
    List (Nat × QuicStreamSpec.Footprint) :=
  (entries s).map (footprint view)

/-- Ordered slots are a permutation of usable positions. The charged
counter and the write cursor fit their machine-integer representations. -/
structure Layout {B : Type} (s : SendBuffer B) : Prop where
  orderSize : s.order.val.length = s.limits.slots.val
  indices : ∀ i ∈ s.order.val, i.val < s.slots.val.length
  distinct : s.order.val.Nodup
  charge : s.charged.val ≤ s.limits.bytes.val
  cursor : s.next.val < QuicStreamSpec.bound

def Admits {B : Type} (view : B → Slice U8) (s : SendBuffer B) (p : Piece B) : Prop :=
  let f := (owned (backingBytes view) p).footprint
  s.sealed = false ∧ s.abandoned = false ∧ s.live.val < s.limits.slots.val ∧
    f.Fits (sendLimits s.limits) ∧ s.charged.val + f.size ≤ s.limits.bytes.val ∧
    s.next.val + f.size < QuicStreamSpec.bound

theorem usize_u64 (size : Usize) : (UScalar.cast .U64 size).val = size.val := by
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
  have bits : size.val < 2 ^ UScalarTy.Usize.numBits := size.bv.isLt
  simp only [UScalarTy.Usize_numBits_eq] at bits
  rcases System.Platform.numBits_eq with h32 | h64
  · simp only [h32] at bits
    change size.val < 2 ^ 64
    have h : (2 : Nat) ^ 32 < 2 ^ 64 := by decide
    exact Nat.lt_trans bits h
  · simpa only [h64, UScalarTy.U64_numBits_eq] using bits

theorem room_spec {B : Type} (inst : core.convert.AsRef B (Slice U8)) (s : SendBuffer B)
    (capacity : s.charged.val ≤ s.limits.bytes.val) (cursor : s.next.val < QuicStreamSpec.bound) :
    SendBuffer.room inst s ⦃ b => b = true ↔
      s.sealed = false ∧ s.abandoned = false ∧ s.live.val < s.limits.slots.val ∧
        s.charged.val + s.limits.segment.val ≤ s.limits.bytes.val ∧
        s.next.val + s.limits.segment.val < QuicStreamSpec.bound ⦄ := by
  unfold SendBuffer.room
  rw [ID_LIMIT]
  step as ⟨left, hleft⟩
  simp only [lift, bind_ok]
  step with U64.sub_spec (x := 4611686018427387904#u64) (y := s.next)
    (by change s.next.val ≤ QuicStreamSpec.bound; omega) as ⟨remaining, hremaining⟩
  simp only [Bool.and_eq_true, Bool.not_eq_true, decide_eq_true_eq,
    UScalar.lt_equiv, UScalar.le_equiv]
  have budget : s.limits.segment.val ≤ left.val ↔
      s.charged.val + s.limits.segment.val ≤ s.limits.bytes.val := by omega
  have endSpace : remaining.val = QuicStreamSpec.bound - s.next.val := hremaining
  have offset : s.limits.segment.val < remaining.val ↔
      s.next.val + s.limits.segment.val < QuicStreamSpec.bound := by omega
  rw [budget, usize_u64, offset]
  tauto

private theorem entryAt_changed {B : Type} (slots : Vec (Slot B)) (i j : Usize)
    (row : Slot B) (neq : i ≠ j) :
    entryAt (slots.set i row) j = entryAt slots j := by
  have ne : i.val ≠ j.val := fun eq => neq (UScalar.eq_of_val_eq eq)
  simp [entryAt, Vec.set, ne]

private theorem entryAt_written {B : Type} (s : SendBuffer B) (i : Usize) (old : Slot B)
    (present : i.val < s.slots.val.length) (entry : Entry B) :
    entryAt (s.slots.set i { old with entry := some entry }) i = some entry := by
  simp [entryAt, Vec.set, present]

private theorem appended_entries {B : Type} (s : SendBuffer B) (layout : Layout s)
    (available : s.live.val < s.order.val.length) (old : Slot B)
    (entry : Entry B) (live : Usize) (incremented : live.val = s.live.val + 1) :
    let i := s.order.val[s.live.val]
    entries { s with slots := s.slots.set i { old with entry := some entry }, live } =
      entries s ++ [entry] := by
  dsimp only
  let i := s.order.val[s.live.val]
  have present : i.val < s.slots.val.length := layout.indices i (List.getElem_mem _)
  have fresh : i ∉ s.order.val.take s.live.val := by
    have nodup := layout.distinct
    have sub := (List.take_sublist (s.live.val + 1) s.order.val).nodup nodup
    rw [List.take_succ_eq_append_getElem available] at sub
    intro h
    exact (List.nodup_append.mp sub).2.2 i h i (List.mem_singleton_self i) rfl
  unfold entries
  simp only [incremented, List.take_succ_eq_append_getElem available, List.filterMap_append]
  rw [show s.order.val[s.live.val] = i from rfl, List.filterMap_cons,
    entryAt_written s i old present entry]
  simp only [List.filterMap_nil]
  congr 1
  apply List.filterMap_congr
  intro j member
  exact entryAt_changed s.slots i j _ (fun eq => fresh (eq ▸ member))

/-- A write is all-or-nothing. The success postcondition exposes the
actual stable-slot update through the ordered owner list. -/
theorem write_storage_spec {B : Type} (inst : core.convert.AsRef B (Slice U8))
    (view : B → Slice U8) (law : OctetsProofs.BufferView inst view)
    (s : SendBuffer B) (layout : Layout s) (p : Piece B) (range : RangeValid view p) :
    SendBuffer.write inst s p ⦃ (result, next) => match result with
      | .Err returned => returned = p ∧ next = s ∧ ¬ Admits view s p
      | .Ok _ => Admits view s p ∧
          next.next.val = s.next.val + (owned (backingBytes view) p).bytes.length ∧
          next.charged.val = s.charged.val + (owned (backingBytes view) p).bytes.length ∧
          next.live.val = s.live.val + 1 ∧
          entries next = entries s ++ [⟨s.next, p, core.num.Usize.saturating_sub p.end p.start⟩] ∧
          next.limits = s.limits ∧ next.sealed = s.sealed ∧ next.abandoned = s.abandoned ∧
          Layout next ⦄ := by
  let size := core.num.Usize.saturating_sub p.end p.start
  have hs : size.val = (owned (backingBytes view) p).bytes.length := by
    rw [validRangeSize view p range]
    exact saturatingSize _ _
  have c := layout.charge
  have n := layout.cursor
  have cast_size := usize_u64 size
  have idBound : (4611686018427387904#u64 : U64).val = QuicStreamSpec.bound := rfl
  have lengthS := layout.orderSize
  unfold SendBuffer.write
  simp only [OctetsProofs.piece_len_spec, bind_ok]
  step as ⟨free, hfree⟩
  simp only [Bool.or_eq_true, decide_eq_true_eq, UScalar.eq_equiv, UScalar.le_equiv,
    UScalar.lt_equiv]
  split
  · rename_i refused
    rw [WP.spec_ok]
    refine ⟨rfl, rfl, ?_⟩
    rintro ⟨sealed, abandoned, available, ⟨positive, small, _⟩, charge, _⟩
    change s.live.val < s.limits.slots.val at available
    change 0 < (owned (backingBytes view) p).bytes.length at positive
    change (owned (backingBytes view) p).bytes.length ≤ s.limits.segment.val at small
    change s.charged.val + (owned (backingBytes view) p).bytes.length ≤ s.limits.bytes.val at charge
    simp only [sealed, abandoned, Bool.false_eq_true, false_or] at refused
    change ((s.limits.slots.val ≤ s.live.val ∨ size.val = (0#usize : Usize).val) ∨
      s.limits.segment.val < size.val) ∨ free.val < size.val at refused
    have zero : (0#usize : Usize).val = 0 := by scalar_tac
    rw [zero] at refused
    omega
  · rename_i permitted
    try simp only [lift, bind_ok]
    rw [ID_LIMIT]
    step as ⟨endSpace, hend⟩
    have remaining : endSpace.val = QuicStreamSpec.bound - s.next.val := by
      exact hend
    split
    · rename_i out
      change endSpace ≤ UScalar.cast .U64 size at out
      rw [UScalar.le_equiv, cast_size] at out
      rw [WP.spec_ok]
      refine ⟨rfl, rfl, ?_⟩
      rintro ⟨_, _, _, _, _, offset⟩
      change s.next.val + (owned (backingBytes view) p).bytes.length < QuicStreamSpec.bound at offset
      omega
    · rename_i within
      change ¬ endSpace ≤ UScalar.cast .U64 size at within
      rw [UScalar.le_equiv, cast_size] at within
      simp only [not_or, Bool.not_eq_true] at permitted
      simp only [OctetsProofs.piece_buffer_spec, law p.bytes, bind_ok, Slice.len_val]
      split
      · rename_i tooLarge
        rw [WP.spec_ok]
        refine ⟨rfl, rfl, ?_⟩
        rintro ⟨_, _, _, ⟨_, _, backing⟩, _, _⟩
        apply Nat.not_le_of_gt tooLarge
        simpa [QuicStreamControl.sendLimits, ByteStream.Transfer.Range.footprint,
          owned, backingBytes] using backing
      · rename_i fits
        have ordered : s.live.val < s.order.val.length := by omega
        obtain ⟨slot, getSlot, hz⟩ := TableProofs.ok_of_spec (Vec.index_usize_spec s.order s.live ordered)
        have inside : slot.val < s.slots.val.length := by
          rw [hz]
          exact layout.indices _ (List.getElem_mem _)
        obtain ⟨⟨old, back⟩, getRow, _, rfl⟩ :=
          TableProofs.ok_of_spec (Vec.index_mut_usize_spec s.slots slot inside)
        change (do
          let pos ← Vec.index_usize s.order s.live
          let (old, back) ← Vec.index_mut_usize s.slots pos
          let live ← s.live + 1#usize
          let charged ← s.charged + size
          let next ← s.next + UScalar.cast .U64 size
          ok (core.result.Result.Ok (),
            { s with slots := back { old with entry := some ⟨s.next, p, size⟩ },
                     live, charged, next })) ⦃ _ ⦄
        simp only [getSlot, getRow, bind_ok]
        step as ⟨live, hLive⟩
        step as ⟨charged, hCharged⟩
        step as ⟨next, hNext⟩
        obtain ⟨⟨⟨⟨unsealed, present⟩, empty⟩, segment⟩, charge⟩ := permitted
        change size.val ≠ (0#usize : Usize).val at empty
        change ¬ s.limits.segment.val < size.val at segment
        change ¬ free.val < size.val at charge
        have zero : (0#usize : Usize).val = 0 := by scalar_tac
        have positive : 0 < size.val := Nat.pos_of_ne_zero (zero ▸ empty)
        have sized : size.val ≤ s.limits.segment.val := Nat.le_of_not_gt segment
        have visible : s.charged.val + size.val ≤ s.limits.bytes.val := by omega
        have offset : s.next.val + size.val < QuicStreamSpec.bound := by omega
        refine ⟨?_, by omega, by omega, hLive, ?_, ?_⟩
        · rw [hs] at positive sized visible offset
          refine ⟨unsealed.1, unsealed.2, ordered.trans_eq lengthS,
            ⟨positive, sized, ?_⟩, visible, offset⟩
          simpa [QuicStreamControl.sendLimits, ByteStream.Transfer.Range.footprint,
            owned, backingBytes] using Nat.le_of_not_gt fits
        · rw [hz]
          exact appended_entries s layout ordered old _ live hLive
        · refine ⟨layout.orderSize, ?_, layout.distinct, ?_, ?_⟩
          · intro i member
            simpa [Vec.set] using layout.indices i member
          · change charged.val ≤ s.limits.bytes.val
            omega
          · change next.val < QuicStreamSpec.bound
            omega

/-! ## Reclaiming a fully acknowledged owner -/

theorem words_for_spec (size : Usize) :
    words_for size ⦃ words => words.val = (size.val + 63) / 64 ⦄ := by
  unfold words_for
  obtain ⟨quotient, divide, quotientValue⟩ := TableProofs.ok_of_spec
    (Usize.div_spec (x := size) (y := 64#usize) (by scalar_tac))
  change quotient.val = size.val / 64 at quotientValue
  have remainder : (size &&& 63#usize).val = size.val % 64 := by
    rw [UScalar.val_and, show (63#usize : Usize).val = 2^6 - 1 by simp,
      Nat.and_two_pow_sub_one_eq_mod]
  simp only [divide, bind_ok, lift]
  let extra := UScalar.cast_fromBool .Usize (size &&& 63#usize != 0#usize)
  have extraValue : extra.val = if size.val % 64 = 0 then 0 else 1 := by
    unfold extra
    rw [UScalar.cast_fromBool_val_eq]
    by_cases equal : size.val % 64 = 0
    · have zero : size &&& 63#usize = 0#usize :=
        UScalar.eq_of_val_eq (by simpa [remainder] using equal)
      simp [zero, equal]
    · have nonzero : size &&& 63#usize ≠ 0#usize := by
        intro zero
        apply equal
        rw [← remainder, zero]
        simp
      simp [nonzero, equal]
  have rounded : quotient.val + extra.val = (size.val + 63) / 64 := by
    rw [extraValue, quotientValue]
    by_cases exactWord : size.val % 64 = 0 <;> simp [exactWord] <;> omega
  have within : quotient.val + extra.val ≤ Usize.max := by
    have bound : size.val ≤ Usize.max := by scalar_tac
    omega
  apply WP.spec_mono (Usize.add_spec (x := quotient) (y := extra) within)
  intro result computed
  exact computed.trans rounded

theorem release_loop_spec {B : Type} (s : Slot B) (words i : Usize)
    (room : words.val ≤ s.acknowledged.val.length) (position : i.val ≤ words.val) :
    Slot.release_loop s words i ⦃ t =>
      t.entry = s.entry ∧ t.acknowledged.val.length = s.acknowledged.val.length ∧
      ∀ j, t.acknowledged.val[j]? =
        if i.val ≤ j ∧ j < words.val then some 0#u64 else s.acknowledged.val[j]? ⦄ := by
  generalize h : words.val - i.val = fuel
  induction fuel using Nat.strong_induction_on generalizing s i with
  | _ fuel resume =>
    rw [Slot.release_loop.eq_1]
    split
    · rename_i hasWord
      have atWord : i.val < words.val := by scalar_tac
      have inside : i.val < s.acknowledged.val.length := by omega
      obtain ⟨⟨_, back⟩, read, _, rfl⟩ := TableProofs.ok_of_spec
        (Vec.index_mut_usize_spec s.acknowledged i inside)
      simp only [Vec.index_mut_slice_index, read, bind_ok]
      step as ⟨next, value⟩
      let mid := { s with acknowledged := s.acknowledged.set i 0#u64 }
      have sameLength : mid.acknowledged.val.length = s.acknowledged.val.length := by simp [mid]
      apply WP.spec_mono (resume (words.val - next.val) (by omega) mid next
        (by rw [sameLength]; exact room) (by omega) rfl)
      rintro t ⟨entry, length, bitmap⟩
      refine ⟨entry, length.trans sameLength, fun j => ?_⟩
      rw [bitmap j]
      by_cases current : j = i.val
      · subst j
        simp [mid, Vec.set, inside, atWord, show ¬ next.val ≤ i.val by omega]
      · have sameRange : (next.val ≤ j ∧ j < words.val) ↔ i.val ≤ j ∧ j < words.val := by omega
        simp [sameRange, mid, Vec.set, Ne.symm current]
    · have atEnd : i.val = words.val := by scalar_tac
      simp [WP.spec_ok, atEnd]

/-- Releasing an owner clears exactly the words it occupied. Spare words
and the bitmap allocation are preserved for reuse by another write. -/
theorem release_slot_spec {B : Type} (s : Slot B) (size : Usize)
    (room : (size.val + 63) / 64 ≤ s.acknowledged.val.length) :
    s.release size ⦃ t =>
      t.entry = none ∧ t.acknowledged.val.length = s.acknowledged.val.length ∧
      ∀ j, t.acknowledged.val[j]? =
        if j < (size.val + 63) / 64 then some 0#u64 else s.acknowledged.val[j]? ⦄ := by
  unfold Slot.release
  step with words_for_spec size as ⟨words, amount⟩
  step with release_loop_spec s words 0#usize (by rw [amount]; exact room) (by simp) as
    ⟨cleared, _, length, bits⟩
  exact ⟨length, fun j => by simpa [amount] using bits j⟩

/-- Byte length of the range retained by a send descriptor. -/
def pieceSize {B : Type} (p : Piece B) : Usize :=
  core.num.Usize.saturating_sub p.end p.start

/-- A verdict disjoint from an occupied owner leaves that owner, bitmap
and charge untouched. -/
theorem acknowledge_disjoint_spec {B : Type} (inst : core.convert.AsRef B (Slice U8))
    (s : Slot B) (entry : Entry B) (present : s.entry = some entry) (lower upper : U64)
    (fits : entry.offset.val + (pieceSize entry.span).val ≤ U64.max)
    (outside : upper.val ≤ entry.offset.val ∨ entry.offset.val + (pieceSize entry.span).val ≤ lower.val) :
    Slot.impl.acknowledged inst s lower upper = ok (0#usize, s) := by
  unfold Slot.impl.acknowledged
  rw [present]
  simp only [OctetsProofs.piece_len_spec, bind_ok, lift]
  let size := pieceSize entry.span
  have cast := usize_u64 size
  obtain ⟨stop, stopRun, stopValue⟩ := TableProofs.ok_of_spec
    (U64.add_spec (x := entry.offset) (y := UScalar.cast .U64 size) (by rw [cast]; exact fits))
  change stop.val = entry.offset.val + (UScalar.cast .U64 size).val at stopValue
  rw [cast] at stopValue
  simp only [show core.num.Usize.saturating_sub entry.span.end entry.span.start = size from rfl,
    stopRun, bind_ok]
  have disjoint : upper ≤ entry.offset ∨ stop ≤ lower := by
    simpa only [UScalar.le_equiv, stopValue] using outside
  have ignored : (decide (upper ≤ entry.offset) || decide (lower ≥ stop)) = true := by
    simpa only [Bool.or_eq_true, decide_eq_true_eq] using disjoint
  rw [ite_eq_left ignored]

/-- A verdict covering the entire owner releases the original full charge
and clears its bitmap, even if some of its bytes were already acknowledged. -/
theorem acknowledge_entire_owner_spec {B : Type} (inst : core.convert.AsRef B (Slice U8))
    (s : Slot B) (entry : Entry B) (present : s.entry = some entry) (lower upper : U64)
    (positive : 0 < (pieceSize entry.span).val) (starts : lower.val ≤ entry.offset.val)
    (covers : entry.offset.val + (pieceSize entry.span).val ≤ upper.val)
    (room : ((pieceSize entry.span).val + 63) / 64 ≤ s.acknowledged.val.length) :
    Slot.impl.acknowledged inst s lower upper ⦃ result =>
      result.1.val = (pieceSize entry.span).val ∧ result.2.entry = none ∧
      result.2.acknowledged.val.length = s.acknowledged.val.length ∧
      ∀ j, result.2.acknowledged.val[j]? =
        if j < ((pieceSize entry.span).val + 63) / 64 then some 0#u64 else s.acknowledged.val[j]? ⦄ := by
  unfold Slot.impl.acknowledged
  rw [present]
  simp only [OctetsProofs.piece_len_spec, bind_ok, lift]
  let size := pieceSize entry.span
  have cast := usize_u64 size
  obtain ⟨stop, stopRun, stopValue⟩ := TableProofs.ok_of_spec
    (U64.add_spec (x := entry.offset) (y := UScalar.cast .U64 size) (by rw [cast]; scalar_tac))
  change stop.val = entry.offset.val + (UScalar.cast .U64 size).val at stopValue
  rw [cast] at stopValue
  simp only [show core.num.Usize.saturating_sub entry.span.end entry.span.start = size from rfl,
    stopRun, bind_ok]
  change 0 < size.val at positive
  change entry.offset.val + size.val ≤ upper.val at covers
  have overlaps : ¬ (upper ≤ entry.offset ∨ stop ≤ lower) := by
    simp only [UScalar.le_equiv, stopValue]
    omega
  have whole : lower ≤ entry.offset ∧ stop ≤ upper := by
    simp only [UScalar.le_equiv, stopValue]
    exact ⟨starts, covers⟩
  have intersects : ¬ (decide (upper ≤ entry.offset) || decide (lower ≥ stop)) = true := by
    simpa only [Bool.or_eq_true, decide_eq_true_eq] using overlaps
  have complete : (decide (lower ≤ entry.offset) && decide (upper ≥ stop)) = true := by
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using whole
  rw [ite_eq_right intersects, ite_eq_left complete]
  step with release_slot_spec s size room as ⟨next, cleared, length, bits⟩
  exact ⟨rfl, cleared, length, bits⟩

#print axioms release_slot_spec
#print axioms acknowledge_disjoint_spec
#print axioms acknowledge_entire_owner_spec
#print axioms room_spec
#print axioms write_storage_spec


end QuicStreamSend
