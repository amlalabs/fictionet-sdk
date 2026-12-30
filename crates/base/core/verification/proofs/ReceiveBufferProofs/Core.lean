module

public import FictionetCore
public import Table
public import ByteStream
public import ReceiveBufferFacts
public import CreditProofs
import all FictionetCore.Groups.byte_stream_ReceiveBuffer_frontier
import all FictionetCore.Groups.byte_stream_ReceiveBuffer_get
import all FictionetCore.Groups.byte_stream_ReceiveBuffer_holds
import all FictionetCore.Groups.byte_stream_ReceiveBuffer_impl_right_edge
import all FictionetCore.Groups.byte_stream_ReceiveBuffer_new
import all FictionetCore.Groups.byte_stream_ReceiveBuffer_overflows
import all FictionetCore.Groups.byte_stream_ReceiveBuffer_overlap
import all FictionetCore.Groups.byte_stream_ReceiveBuffer_reset
import all FictionetCore.Groups.byte_stream_ReceiveBuffer_slot
import all FictionetCore.Groups.byte_stream_ReceiveBuffer_window
import all FictionetCore.Groups.byte_stream_WORD_BITS
import all FictionetCore.Groups.byte_stream_bits
import all FictionetCore.Groups.byte_stream_chunk
import all FictionetCore.Groups.byte_stream_low_ones
import all FictionetCore.Groups.byte_stream_skip_ones

@[expose] public section

/-! # The reassembly buffer

Theorems about the Aeneas translation of `ReceiveBuffer` in
`crates/base/core/src/byte_stream.rs`, one per translated function, each for every input
that meets its stated conditions, and at the end `obligations`: the translation
meets `ByteStream.ReceiveBuffer.Obligations`.

The code keeps whether slot `p` holds a byte in bit `p % 64` of word `p / 64`
of `held` (`heldAt`). A buffer `b` is seen through `view`: slot `j` of the
spec's buffer is the byte in ring slot `pos N b.head j` when that slot is held.
`Valid b` is what every buffer the code makes satisfies: `N = 64 * WORDS`, a
head inside the ring and `readable_len` equal to the length of the leading run.
The right edge stops at the largest offset. Slots beyond it stay empty. Spec-only facts are in `ReceiveBufferFacts`. -/

open Aeneas Aeneas.Std Result
open fictionet_core
open TableProofs (ok_of_spec)
open ReceiveBufferFacts (pos HeadOk overlapOf)

namespace ReceiveBufferProofs

variable {N W : Usize}

/-! ## The view -/

/-- The code's byte as the spec's. -/
def conv (x : U8) : UInt8 := UInt8.ofBitVec x.bv

theorem conv_inj {x y : U8} (h : conv x = conv y) : x = y := by
  cases x; cases y
  simp only [conv, UInt8.ofBitVec.injEq] at h
  subst h; rfl

/-- The spec's byte as the code's. -/
def unconv (u : UInt8) : U8 := ⟨u.toBitVec⟩

theorem conv_unconv (u : UInt8) : conv (unconv u) = u := by
  cases u; rfl

/-- Whether the words `h` mark slot `p` as holding a byte: bit `p % 64` of
word `p / 64`. -/
def heldAt (h : Array U64 W) (p : Nat) : Bool := (UScalar.bv (h.val.getD (p / 64) 0#u64)).getLsbD (p % 64)

/-- What ring slot `p` holds. -/
def slotAt (b : byte_stream.ReceiveBuffer N W) (p : Nat) : Option U8 :=
  if heldAt b.held p then some (b.bytes.val.getD p 0#u8) else none

/-- The byte the spec's slot `j` holds: ring slot `pos N head j`, if held. -/
def cell (b : byte_stream.ReceiveBuffer N W) (j : Nat) : Option UInt8 :=
  if heldAt b.held (pos N.val b.head.val j) then
    some (conv (b.bytes.val.getD (pos N.val b.head.val j) 0#u8))
  else none

theorem cell_eq (b : byte_stream.ReceiveBuffer N W) (j : Nat) :
    cell b j = (slotAt b (pos N.val b.head.val j)).map conv := by
  unfold cell slotAt; split <;> rfl

/-- The buffer the code holds, as the spec's. -/
def view (b : byte_stream.ReceiveBuffer N W) : ByteStream.ReceiveBuffer UInt8 :=
  ⟨b.base.val, (List.range N.val).map (cell b)⟩

/-- The slots whose exclusive end still fits in a stream offset. -/
def span (b : byte_stream.ReceiveBuffer N W) : Nat :=
  min N.val (U64.max - b.base.val)

theorem span_le (b : byte_stream.ReceiveBuffer N W) : span b ≤ N.val := Nat.min_le_left _ _

/-- The part of the ring to which a segment can contribute bytes. -/
def usable (b : byte_stream.ReceiveBuffer N W) : ByteStream.ReceiveBuffer UInt8 :=
  { view b with slots := (view b).slots.take (span b) }

/-- What every buffer the code makes satisfies. -/
structure Valid (b : byte_stream.ReceiveBuffer N W) : Prop where
  words : N.val = 64 * W.val
  head : HeadOk N.val b.head.val
  edge : b.right_edge.val = b.base.val + span b
  unused : ∀ j, j < N.val → span b ≤ j → cell b j = none
  ready : b.readable_len.val = (view b).readableLength

theorem view_base (b : byte_stream.ReceiveBuffer N W) : (view b).base = b.base.val := rfl

theorem view_capacity (b : byte_stream.ReceiveBuffer N W) : (view b).capacity = N.val := by
  simp [view, ByteStream.ReceiveBuffer.capacity]

theorem view_slot (b : byte_stream.ReceiveBuffer N W) (j : Nat) :
    (view b).slots[j]? = if j < N.val then some (cell b j) else none := by
  simp only [view, List.getElem?_map]
  by_cases hj : j < N.val
  · rw [List.getElem?_range hj, ite_eq_left hj]; rfl
  · rw [List.getElem?_eq_none (by simp; omega), ite_eq_right hj]; rfl

theorem usable_base (b : byte_stream.ReceiveBuffer N W) : (usable b).base = b.base.val := rfl

theorem usable_capacity (b : byte_stream.ReceiveBuffer N W) : (usable b).capacity = span b := by
  simp only [usable, ByteStream.ReceiveBuffer.capacity, List.length_take]
  rw [← ByteStream.ReceiveBuffer.capacity, view_capacity, Nat.min_eq_left (span_le b)]

theorem usable_slot (b : byte_stream.ReceiveBuffer N W) (j : Nat) :
    (usable b).slots[j]? = if j < span b then some (cell b j) else none := by
  simp only [usable, List.getElem?_take, view_slot]
  split
  · rename_i hj
    rw [ite_eq_left (lt_of_lt_of_le hj (span_le b))]
  · rfl

theorem usable_eq_view (b : byte_stream.ReceiveBuffer N W) (h : b.base.val + N.val ≤ U64.max) :
    usable b = view b := by
  have hn : span b = N.val := Nat.min_eq_left (by omega)
  have hl : (view b).slots.length = N.val := view_capacity b
  unfold usable
  rw [hn, List.take_of_length_le hl.le]

theorem ready_le (b : byte_stream.ReceiveBuffer N W) (hv : Valid b) : b.readable_len.val ≤ N.val := by
  rw [hv.ready, ← view_capacity b]
  exact (view b).readableLength_le_capacity

theorem head_le (b : byte_stream.ReceiveBuffer N W) (hv : Valid b) : b.head.val ≤ N.val := by
  have := hv.head; unfold HeadOk at this; omega

/-- A slot before the end of the leading run holds a byte. -/
theorem cell_of_lt_ready (b : byte_stream.ReceiveBuffer N W) (hv : Valid b) (j : Nat)
    (hj : j < b.readable_len.val) : ∃ x, cell b j = some x := by
  have hl : j < (ByteStream.ReceiveBuffer.leadingRun (view b).slots).length := by
    rw [← ReceiveBufferFacts.readableLength_eq, ← hv.ready]; exact hj
  have h := ReceiveBufferFacts.getElem?_of_lt_leadingRun _ j hl
  rw [view_slot, ite_eq_left (by have := ready_le b hv; omega)] at h
  exact ⟨_, Option.some.inj h⟩

theorem ready_le_span (b : byte_stream.ReceiveBuffer N W) (hv : Valid b) :
    b.readable_len.val ≤ span b := by
  by_contra h
  obtain ⟨x, hx⟩ := cell_of_lt_ready b hv (span b) (by omega)
  rw [hv.unused _ (by have := ready_le b hv; omega) le_rfl] at hx
  cases hx

theorem frontier_le_edge (b : byte_stream.ReceiveBuffer N W) (hv : Valid b) :
    (view b).frontier ≤ b.right_edge.val := by
  rw [ByteStream.ReceiveBuffer.frontier, view_base, ← hv.ready, hv.edge]
  exact Nat.add_le_add_left (ready_le_span b hv) _

/-! ## Scalars, arrays and results -/

theorem wide (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  apply UScalar.cast_val_mod_pow_greater_numBits_eq
  simp only [UScalarTy.numBits]
  cases System.Platform.numBits_eq <;> simp_all

theorem narrow (x : U64) (h : x.val ≤ Usize.max) : (UScalar.cast .Usize x).val = x.val := by
  have hs := UScalar.cast_inBounds_spec .Usize x (by rw [UScalar.max_USize_eq]; exact h)
  simpa [lift] using hs

theorem getD_eq {α : Type} (l : List α) (i : Nat) (d : α) (h : i < l.length) : l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem index_ok {M : Usize} {α : Type} [Inhabited α] (a : Array α M) (i : Usize) (h : i.val < M.val) (d : α) :
    Array.index_usize a i = ok (a.val.getD i.val d) := by
  have hl : i.val < a.val.length := by rw [a.property]; exact h
  rw [getD_eq _ _ _ hl]
  simp [Array.index_usize, List.getElem?_eq_getElem hl]

theorem update_ok {M : Usize} {α : Type} (a : Array α M) (i : Usize) (h : i.val < M.val) (x : α) :
    Array.update a i x = ok (a.set i x) := by
  have hl : i.val < a.val.length := by rw [a.property]; exact h
  simp [Array.update, List.getElem?_eq_getElem hl]
  rfl

theorem getD_set {α : Type} (l : List α) (i j : Nat) (x d : α) (h : i < l.length) :
    (l.set i x).getD j d = if i = j then x else l.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases hij : i = j
  · subst hij; simp [h]
  · simp [hij]

theorem slice_ok (s : Slice U8) (i : Usize) (h : i.val < s.length) (d : U8) :
    Slice.index_usize s i = ok (s.val.getD i.val d) := by
  rw [getD_eq _ _ _ h]
  simp [Slice.index_usize, List.getElem?_eq_getElem h]

theorem getD_slice (l : List U8) (start stop j : Nat) (h : stop ≤ l.length) (hj : j < stop - start) :
    (l.slice start stop).getD j 0#u8 = l.getD (start + j) 0#u8 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_slice _ _ _ _ ⟨h, by omega⟩, ← List.getD_eq_getElem?_getD]

/-- A bind that returns ran its first step to a value. -/
theorem bind_ok_inv {α β : Type} {x : Result α} {f : α → Result β} {r : β} (h : Aeneas.Std.bind x f = ok r) :
    ∃ a, x = ok a ∧ f a = ok r := by
  cases x with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis i k => simp at h
  | div => simp at h

theorem edge_add (x : U64) (n : Usize) :
    (core.num.U64.saturating_add x (UScalar.cast .U64 n)).val = min U64.max (x.val + n.val) := by
  rw [core.num.U64.saturating_add_val_eq, wide]
  rw [show UScalar.max .U64 = U64.max by simp only [UScalar.max, UScalarTy.numBits, U64.max_eq]; decide]

theorem one_val : (1#usize).val = 1 := rfl

theorem zero_val : (0#usize).val = 0 := rfl

theorem word_bits_val : byte_stream.WORD_BITS.val = 64 := by simp [byte_stream.WORD_BITS]

/-- A product that did not overflow is also what `wrapping_mul` returns. -/
theorem wrapping_mul_of_mul {x y z : Usize} (h : x * y = ok z) : Usize.wrapping_mul x y = z := by
  have hm := UScalar.mul_equiv x y
  rw [show UScalar.mul x y = x * y from rfl, h] at hm
  simp only [Result.match.ok] at hm
  apply UScalar.eq_of_val_eq
  simp only [UScalar.val, Usize.wrapping_mul_bv_eq, hm.2.2]

theorem lt_of_val_lt {M : Usize} {k : Usize} (h : k.val < M.val) : k < M := (UScalar.lt_equiv _ _).mpr h

theorem not_lt_of_val_le {M : Usize} {k : Usize} (h : M.val ≤ k.val) : ¬ k < M := by
  intro h'; have := (UScalar.lt_equiv _ _).mp h'; omega

/-! ## Bits of a word -/

theorem getLsbD_val (x : U64) (i : Nat) : (UScalar.bv x).getLsbD i = x.val.testBit i := by
  rw [← BitVec.testBit_toNat, UScalar.bv_toNat]

/-- The low bit of a word, as the code tests it. -/
theorem and_one_eq_zero (y : U64) : (y &&& 1#u64 = 0#u64) ↔ (UScalar.bv y).getLsbD 0 = false := by
  have hv : (y &&& 1#u64).val = y.val % 2 := by simp [Nat.and_one_is_mod]
  rw [getLsbD_val, Nat.testBit_zero]
  constructor
  · intro h; rw [h] at hv; simp at hv; simp; omega
  · intro h; simp at h; apply UScalar.eq_of_val_eq; rw [hv]; simp; omega

theorem and_one_eq_one (y : U64) : (y &&& 1#u64 = 1#u64) ↔ (UScalar.bv y).getLsbD 0 = true := by
  have hv : (y &&& 1#u64).val = y.val % 2 := by simp [Nat.and_one_is_mod]
  rw [getLsbD_val, Nat.testBit_zero]
  constructor
  · intro h; rw [h] at hv; simp at hv; simp; omega
  · intro h; simp at h; apply UScalar.eq_of_val_eq; rw [hv]; simp; omega

/-- A word is zero when it has no bit set. -/
theorem eq_zero_iff_bits (x : U64) : x = 0#u64 ↔ ∀ i, i < 64 → (UScalar.bv x).getLsbD i = false := by
  rw [UScalar.eq_equiv_bv_eq]
  constructor
  · intro h i _; rw [h]; simp
  · intro h; apply BitVec.eq_of_getLsbD_eq; intro i hi; rw [h i hi]; simp

theorem eq_iff_bits (x y : U64) : x = y ↔ ∀ i, i < 64 → (UScalar.bv x).getLsbD i = (UScalar.bv y).getLsbD i := by
  rw [UScalar.eq_equiv_bv_eq]
  constructor
  · intro h i _; rw [h]
  · intro h; apply BitVec.eq_of_getLsbD_eq; intro i hi; exact h i hi

theorem bv_and (x y : U64) : UScalar.bv (x &&& y) = UScalar.bv x &&& UScalar.bv y := rfl

theorem bv_or (x y : U64) : UScalar.bv (x ||| y) = UScalar.bv x ||| UScalar.bv y := rfl

theorem bv_not (x : U64) : UScalar.bv (~~~x) = ~~~(UScalar.bv x) := rfl

/-! ## Words and slots -/

/-- Slot `p` lies in word `p / 64` at bit `p % 64`. -/
theorem heldAt_set (h : Array U64 W) (w : Usize) (hw : w.val < W.val) (v : U64) (p : Nat) :
    heldAt (h.set w v) p = if p / 64 = w.val then (UScalar.bv v).getLsbD (p % 64) else heldAt h p := by
  have hl : w.val < h.val.length := by rw [h.property]; exact hw
  unfold heldAt
  rw [Array.set_val_eq, getD_set _ _ _ _ _ hl]
  by_cases hp : p / 64 = w.val
  · rw [ite_eq_left hp.symm, ite_eq_left hp]
  · rw [ite_eq_right (Ne.symm hp), ite_eq_right hp]

/-- The slots of a chunk: from `a` on, within `a`'s word. -/
theorem chunk_div {a n p : Nat} (hn : a % 64 + n ≤ 64) (h1 : a ≤ p) (h2 : p < a + n) : p / 64 = a / 64 := by
  omega

theorem chunk_mod {a n p : Nat} (hn : a % 64 + n ≤ 64) (h1 : a ≤ p) (h2 : p < a + n) :
    p % 64 = a % 64 + (p - a) := by
  omega

/-- A word of a buffer with `64 * W` slots. -/
theorem word_lt {p : Nat} (hp : p < N.val) (hw : N.val = 64 * W.val) : p / 64 < W.val := by omega

/-! ## One theorem per translated function -/

theorem bits_spec (a n : Usize) (ha : a.val < 64) (hn : a.val + n.val ≤ 64) :
    ∃ m, byte_stream.bits a n = ok m ∧ ∀ i, (UScalar.bv m).getLsbD i = decide (a.val ≤ i ∧ i < a.val + n.val) := by
  unfold byte_stream.bits
  have hones : ∃ ones : U64, (if n < byte_stream.WORD_BITS then do
        let i ← 1#u64 <<< n
        i - 1#u64
      else ok core.num.U64.MAX) = ok ones ∧ ones.val = 2 ^ n.val - 1 := by
    split
    · rename_i h
      have hlt : n.val < 64 := by have := (UScalar.lt_equiv _ _).mp h; rw [word_bits_val] at this; exact this
      obtain ⟨s, hs, hsv, _⟩ := ok_of_spec (U64.ShiftLeft_spec 1#u64 n hlt)
      have hsv' : s.val = 2 ^ n.val := by
        have h1 : (1#u64).val = 1 := rfl
        have hp : 2 ^ n.val < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hlt
        have hsz : U64.size = 2 ^ 64 := by scalar_tac
        rw [hsv, h1, Nat.shiftLeft_eq, one_mul, hsz]
        exact Nat.mod_eq_of_lt hp
      obtain ⟨o, ho, hov, _⟩ := ok_of_spec (U64.sub_spec (x := s) (y := 1#u64)
        (by rw [hsv']; exact Nat.one_le_two_pow))
      refine ⟨o, by simp only [hs, bind_ok, ho], ?_⟩
      rw [hov, hsv']; rfl
    · rename_i h
      have hge : n.val = 64 := by
        have : ¬ n.val < 64 := fun h2 => h ((UScalar.lt_equiv _ _).mpr (by rw [word_bits_val]; exact h2))
        omega
      refine ⟨_, rfl, ?_⟩
      rw [hge]; simp [core.num.U64.MAX, U64.rMax]
  obtain ⟨ones, hon, honv⟩ := hones
  obtain ⟨m, hm, _, hmb⟩ := ok_of_spec (U64.ShiftLeft_spec ones a ha)
  refine ⟨m, by rw [hon, bind_ok, hm], ?_⟩
  intro i
  rw [hmb, BitVec.getLsbD_shiftLeft, getLsbD_val, honv, Nat.testBit_two_pow_sub_one, Bool.eq_iff_iff]
  have h64 : UScalarTy.U64.numBits = 64 := rfl
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, h64]
  constructor
  · intro h; omega
  · intro h; omega

theorem chunk_spec (a left : Usize) :
    ∃ c, byte_stream.chunk a left = ok c ∧ c.val = min left.val (64 - a.val % 64) := by
  unfold byte_stream.chunk
  obtain ⟨r, hr, hrv⟩ := ok_of_spec (Usize.rem_spec a (y := byte_stream.WORD_BITS) (by rw [word_bits_val]; omega))
  rw [word_bits_val] at hrv
  obtain ⟨room, hroom, hroomv, _⟩ := ok_of_spec (Usize.sub_spec (x := byte_stream.WORD_BITS) (y := r)
    (by rw [word_bits_val, hrv]; omega))
  rw [word_bits_val, hrv] at hroomv
  simp only [hr, hroom, bind_ok]
  split
  · rename_i h
    have := (UScalar.lt_equiv _ _).mp h
    exact ⟨_, rfl, by omega⟩
  · rename_i h
    have : ¬ left.val < room.val := fun h2 => h ((UScalar.lt_equiv _ _).mpr h2)
    exact ⟨_, rfl, by omega⟩

/-- A word that differs from another has a bit where they differ. -/
theorem exists_bit_ne {x y : U64} (h : ¬ x = y) :
    ∃ j, j < 64 ∧ (UScalar.bv x).getLsbD j ≠ (UScalar.bv y).getLsbD j := by
  by_contra hc
  apply h
  apply (eq_iff_bits _ _).mpr
  intro j hj
  by_contra hne
  exact hc ⟨j, hj, hne⟩

/-- One halving step of `low_ones`. Before it, every bit of `x` below `c` is
set, `r` is `x` from bit `c` on, and `r` has a clear bit below `2 * w`; after
it, the same holds of the new count and rest, with a clear bit below `w`. -/
theorem skip_ones_spec (x : U64) (c : Usize) (r : U64) (w : Usize) (hw0 : 0 < w.val) (hw : w.val ≤ 32)
    (hx : ∃ j, j < 64 ∧ (UScalar.bv x).getLsbD j = false)
    (hlow : ∀ j, j < c.val → (UScalar.bv x).getLsbD j = true)
    (hrest : ∀ j, (UScalar.bv r).getLsbD j = (UScalar.bv x).getLsbD (c.val + j))
    (hgap : ∃ j, j < 2 * w.val ∧ (UScalar.bv r).getLsbD j = false) :
    ∃ c' r', byte_stream.skip_ones c r w = ok (c', r') ∧
      (∀ j, j < c'.val → (UScalar.bv x).getLsbD j = true) ∧
      (∀ j, (UScalar.bv r').getLsbD j = (UScalar.bv x).getLsbD (c'.val + j)) ∧
      (∃ j, j < w.val ∧ (UScalar.bv r').getLsbD j = false) := by
  unfold byte_stream.skip_ones
  obtain ⟨ones, hones, honesb⟩ := bits_spec 0#usize w (by simp) (by simp only [zero_val]; omega)
  have hc64 : c.val < 64 := by
    obtain ⟨j1, hj1, hj1f⟩ := hx
    by_contra h
    have := hlow j1 (by omega)
    rw [hj1f] at this; cases this
  by_cases hall : r &&& ones = ones
  · obtain ⟨c1, hc1, hc1v⟩ := ok_of_spec (Usize.add_spec (x := c) (y := w) (by scalar_tac))
    obtain ⟨r1, hr1, _, hr1b⟩ := ok_of_spec (U64.ShiftRight_spec r w (by omega))
    have hset : ∀ j, j < w.val → (UScalar.bv r).getLsbD j = true := by
      intro j hj
      have := (eq_iff_bits _ _).mp hall j (by omega)
      rw [bv_and, BitVec.getLsbD_and, honesb] at this
      simpa [zero_val, hj] using this
    refine ⟨c1, r1, by simp only [hones, lift, bind_ok, hall, ↓reduceIte, hc1, hr1], ?_, ?_, ?_⟩
    · intro j hj
      by_cases hjc : j < c.val
      · exact hlow j hjc
      · have := hset (j - c.val) (by omega)
        rw [hrest, show c.val + (j - c.val) = j by omega] at this
        exact this
    · intro j
      rw [hr1b, BitVec.getLsbD_ushiftRight, hrest, hc1v, Nat.add_assoc]
    · obtain ⟨j0, hj0, hj0f⟩ := hgap
      have hj0w : w.val ≤ j0 := by
        by_contra h
        rw [hset j0 (by omega)] at hj0f; cases hj0f
      refine ⟨j0 - w.val, by omega, ?_⟩
      rw [hr1b, BitVec.getLsbD_ushiftRight, show w.val + (j0 - w.val) = j0 by omega]
      exact hj0f
  · refine ⟨c, r, by simp only [hones, lift, bind_ok, hall, ↓reduceIte], hlow, hrest, ?_⟩
    obtain ⟨j, _, hne⟩ := exists_bit_ne hall
    rw [bv_and, BitVec.getLsbD_and, honesb] at hne
    have hjw : j < w.val := by
      by_contra h
      simp [h] at hne
    exact ⟨j, hjw, by simpa [zero_val, hjw] using hne⟩

theorem low_ones_spec (x : U64) (n : Usize) (hn : n.val ≤ 64) :
    ∃ c : Usize, byte_stream.low_ones x n = ok c ∧ c.val ≤ n.val ∧
      (∀ j, j < c.val → (UScalar.bv x).getLsbD j = true) ∧ (c.val < n.val → (UScalar.bv x).getLsbD c.val = false) := by
  unfold byte_stream.low_ones
  obtain ⟨low, hl, hlb⟩ := bits_spec 0#usize n (by simp) (by simp; omega)
  simp only [hl, lift, bind_ok]
  split
  · rename_i h
    refine ⟨n, rfl, le_refl _, fun j hj => ?_, fun h => absurd h (lt_irrefl _)⟩
    have := (eq_iff_bits _ _).mp h j (by omega)
    rw [bv_and, BitVec.getLsbD_and, hlb] at this
    simp only [zero_val] at this
    simpa [hj] using this
  · rename_i hne
    /- A bit below `n` is clear. -/
    obtain ⟨j1, hj1, hj1f⟩ : ∃ j1, j1 < n.val ∧ (UScalar.bv x).getLsbD j1 = false := by
      obtain ⟨j, _, hne'⟩ := exists_bit_ne hne
      rw [bv_and, BitVec.getLsbD_and, hlb] at hne'
      have hjn : j < n.val := by
        by_contra h
        simp [h] at hne'
      exact ⟨j, hjn, by simpa [zero_val, hjn] using hne'⟩
    split
    · rename_i h0
      refine ⟨0#usize, rfl, by simp, fun j hj => by simp at hj, fun _ => ?_⟩
      rw [zero_val]
      exact (and_one_eq_zero x).mp h0
    · have hx : ∃ j, j < 64 ∧ (UScalar.bv x).getLsbD j = false := ⟨j1, by omega, hj1f⟩
      obtain ⟨c1, r1, h1, hl1, hr1, hg1⟩ := skip_ones_spec x 0#usize x 32#usize (by simp) (by simp) hx
        (fun j hj => by simp at hj) (fun j => by simp) ⟨j1, by simp; omega, hj1f⟩
      obtain ⟨c2, r2, h2, hl2, hr2, hg2⟩ := skip_ones_spec x c1 r1 16#usize (by simp) (by simp) hx hl1 hr1
        (by simpa using hg1)
      obtain ⟨c3, r3, h3, hl3, hr3, hg3⟩ := skip_ones_spec x c2 r2 8#usize (by simp) (by simp) hx hl2 hr2
        (by simpa using hg2)
      obtain ⟨c4, r4, h4, hl4, hr4, hg4⟩ := skip_ones_spec x c3 r3 4#usize (by simp) (by simp) hx hl3 hr3
        (by simpa using hg3)
      obtain ⟨c5, r5, h5, hl5, hr5, hg5⟩ := skip_ones_spec x c4 r4 2#usize (by simp) (by simp) hx hl4 hr4
        (by simpa using hg4)
      obtain ⟨c6, r6, h6, hl6, hr6, hg6⟩ := skip_ones_spec x c5 r5 1#usize (by simp) (by simp) hx hl5 hr5
        (by simpa using hg5)
      /- The count stops at the first clear bit, which is below `n`. -/
      have hc6 : c6.val ≤ j1 := by
        by_contra h
        have := hl6 j1 (by omega)
        rw [hj1f] at this; cases this
      refine ⟨c6, by simp [h1, h2, h3, h4, h5, h6], by omega, hl6, fun _ => ?_⟩
      obtain ⟨j, hj, hjf⟩ := hg6
      have hj0 : j = 0 := by simp at hj; omega
      rw [hj0, hr6, Nat.add_zero] at hjf
      exact hjf
theorem slot_spec (b : byte_stream.ReceiveBuffer N W) (hh : b.head.val ≤ N.val) (j : Usize) :
    ∃ p, byte_stream.ReceiveBuffer.slot b j = ok p ∧ p.val = pos N.val b.head.val j.val := by
  unfold byte_stream.ReceiveBuffer.slot
  obtain ⟨room, hr, hrv, _⟩ := ok_of_spec (Usize.sub_spec (x := N) (y := b.head) hh)
  simp only [hr, bind_ok]
  split
  · rename_i h
    have hlt : j.val < room.val := by scalar_tac
    obtain ⟨p, hp, hpv⟩ := ok_of_spec (Usize.add_spec (x := b.head) (y := j) (by scalar_tac))
    exact ⟨p, hp, by rw [hpv]; unfold pos; rw [ite_eq_left (by omega)]⟩
  · rename_i h
    have hge : room.val ≤ j.val := by scalar_tac
    obtain ⟨p, hp, hpv, _⟩ := ok_of_spec (Usize.sub_spec (x := j) (y := room) hge)
    exact ⟨p, hp, by rw [hpv]; unfold pos; rw [ite_eq_right (by omega)]; omega⟩

theorem holds_spec (b : byte_stream.ReceiveBuffer N W) (hw : N.val = 64 * W.val) (p : Usize) (hp : p.val < N.val) :
    byte_stream.ReceiveBuffer.holds b p = ok (heldAt b.held p.val) := by
  unfold byte_stream.ReceiveBuffer.holds
  obtain ⟨w, hwd, hwv⟩ := ok_of_spec (Usize.div_spec p (y := byte_stream.WORD_BITS) (by rw [word_bits_val]; omega))
  rw [word_bits_val] at hwv
  obtain ⟨r, hr, hrv⟩ := ok_of_spec (Usize.rem_spec p (y := byte_stream.WORD_BITS) (by rw [word_bits_val]; omega))
  rw [word_bits_val] at hrv
  have hwl : w.val < W.val := by rw [hwv]; exact word_lt hp hw
  obtain ⟨s, hs, _, hsb⟩ := ok_of_spec (U64.ShiftRight_spec (b.held.val.getD w.val 0#u64) r (by omega))
  simp only [hwd, index_ok b.held w hwl 0#u64, hr, hs, lift, bind_ok, Result.ok.injEq]
  have : (s &&& 1#u64 = 1#u64) ↔ heldAt b.held p.val = true := by
    rw [and_one_eq_one, hsb, BitVec.getLsbD_ushiftRight, Nat.add_zero, heldAt, hwv, hrv]
  by_cases hb : heldAt b.held p.val = true
  · rw [hb]; simp [this.mpr hb]
  · have hb' : heldAt b.held p.val = false := by simpa using hb
    rw [hb']; simp only [decide_eq_false_iff_not]; exact fun h => hb (this.mp h)

/-- A buffer with no slot held is the empty buffer at its base. -/
theorem view_of_unheld (b : byte_stream.ReceiveBuffer N W) (h : ∀ p, heldAt b.held p = false) :
    view b = ByteStream.ReceiveBuffer.empty N.val b.base.val := by
  have hcell : ∀ j, cell b j = none := by
    intro j; simp only [cell, h]; rfl
  simp only [view, ByteStream.ReceiveBuffer.empty, ByteStream.ReceiveBuffer.mk.injEq, true_and]
  apply List.ext_getElem (by simp)
  intro j _ _
  simp [hcell]

theorem heldAt_zeros (h : Array U64 W) (hz : h.val = List.replicate W.val 0#u64) (p : Nat) : heldAt h p = false := by
  unfold heldAt
  rw [hz, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> simp

/-- The empty buffer at `base`, whatever its bytes. -/
theorem empty_valid (b : byte_stream.ReceiveBuffer N W) (hw : N.val = 64 * W.val)
    (hz : b.held.val = List.replicate W.val 0#u64) (hh : b.head.val = 0)
    (he : b.right_edge.val = min U64.max (b.base.val + N.val)) (hr : b.readable_len.val = 0) :
    Valid b ∧ view b = ByteStream.ReceiveBuffer.empty N.val b.base.val := by
  have hview := view_of_unheld b (heldAt_zeros b.held hz)
  refine ⟨{ words := hw, head := Or.inr hh, edge := ?_, unused := ?_, ready := ?_ }, hview⟩
  · have hb : b.base.val ≤ U64.max := by scalar_tac
    rw [he, span]
    omega
  · intro j _ _
    simp [cell, heldAt_zeros b.held hz]
  rw [hview, hr]
  simp [ByteStream.ReceiveBuffer.readableLength, ByteStream.ReceiveBuffer.readable,
    ByteStream.ReceiveBuffer.empty, ByteStream.ReceiveBuffer.leadingRun_replicate_none]

/-- `new` returns an empty buffer at every offset, exactly when the bitmap fits. -/
theorem new_spec (N W : Usize) (base : U64) :
    ((∃ b, byte_stream.ReceiveBuffer.new N W base = ok b) ↔ N.val = 64 * W.val) ∧
    ∀ b, byte_stream.ReceiveBuffer.new N W base = ok b →
      Valid b ∧ view b = ByteStream.ReceiveBuffer.empty N.val base.val := by
  have made : N.val = 64 * W.val →
      ∃ b, byte_stream.ReceiveBuffer.new N W base = ok b ∧ Valid b ∧
        view b = ByteStream.ReceiveBuffer.empty N.val base.val := by
    intro hw
    unfold byte_stream.ReceiveBuffer.new
    obtain ⟨m, hm, hmv⟩ := ok_of_spec (Usize.mul_spec (x := W) (y := byte_stream.WORD_BITS)
      (by rw [word_bits_val]; have : N.val ≤ Usize.max := by scalar_tac
          omega))
    rw [word_bits_val] at hmv
    have hNm : N = m := UScalar.eq_of_val_eq (by rw [hmv]; omega)
    have hma : massert (N = m) = ok () := by simp [massert, hNm]
    simp only [hm, bind_ok, lift, wrapping_mul_of_mul hm, hma]
    refine ⟨_, rfl, ?_⟩
    exact empty_valid _ hw (by simp) rfl (edge_add base N) rfl
  have bounds : ∀ b, byte_stream.ReceiveBuffer.new N W base = ok b →
      N.val = 64 * W.val := by
    intro b h
    unfold byte_stream.ReceiveBuffer.new at h
    obtain ⟨i, hi, h1⟩ := bind_ok_inv h
    simp only [lift, bind_ok, wrapping_mul_of_mul hi] at h1
    obtain ⟨u, hu, _⟩ := bind_ok_inv h1
    have hNi : N = i := by
      unfold massert at hu
      split at hu
      · assumption
      · simp at hu
    have hm := UScalar.mul_equiv W byte_stream.WORD_BITS
    rw [show UScalar.mul W byte_stream.WORD_BITS = W * byte_stream.WORD_BITS from rfl, hi] at hm
    simp only [Result.match.ok] at hm
    rw [hNi, hm.2.1, word_bits_val]
    omega
  refine ⟨⟨fun ⟨b, hb⟩ => bounds b hb, fun hw => ?_⟩, fun b hb => ?_⟩
  · obtain ⟨b, hb, _⟩ := made hw
    exact ⟨b, hb⟩
  · have hw := bounds b hb
    obtain ⟨b', hb', hv, hview⟩ := made hw
    rw [hb] at hb'
    simp only [Result.ok.injEq] at hb'
    subst hb'
    exact ⟨hv, hview⟩

theorem reset_spec (b : byte_stream.ReceiveBuffer N W) (hw : N.val = 64 * W.val) (base : U64) :
    ∃ b', byte_stream.ReceiveBuffer.reset b base = ok b' ∧ b'.base = base ∧ Valid b' ∧
      view b' = ByteStream.ReceiveBuffer.empty N.val base.val := by
  unfold byte_stream.ReceiveBuffer.reset
  obtain ⟨s1, hs1, hs1l, hs1v⟩ := ok_of_spec (core.slice.Slice.fill.spec core.clone.CloneU64
    (Array.to_slice b.held) 0#u64 (by simp))
  simp only [lift, Array.to_slice_mut, bind_ok]
  simp only [uncurry_apply_pair]
  rw [hs1]
  simp only [bind_ok]
  refine ⟨_, rfl, rfl, ?_⟩
  have hl : s1.val.length = W.val := by rw [hs1v]; simp [Array.to_slice]
  apply empty_valid _ hw ?_ rfl (edge_add base N) rfl
  rw [Array.from_slice_val _ _ hl, hs1v]
  simp [Array.to_slice]

theorem frontier_spec (b : byte_stream.ReceiveBuffer N W) (hv : Valid b) :
    ∃ f, byte_stream.ReceiveBuffer.frontier b = ok f ∧ f.val = (view b).frontier := by
  unfold byte_stream.ReceiveBuffer.frontier
  have h := frontier_le_edge b hv
  rw [ByteStream.ReceiveBuffer.frontier, view_base, ← hv.ready] at h
  have he : b.right_edge.val ≤ U64.max := by scalar_tac
  obtain ⟨f, hf, hfv⟩ := ok_of_spec (U64.add_spec (x := b.base) (y := UScalar.cast .U64 b.readable_len)
    (by rw [wide]; omega))
  refine ⟨f, by simp only [lift, bind_ok, hf], ?_⟩
  rw [hfv, wide, hv.ready]
  rfl

theorem right_edge_spec (b : byte_stream.ReceiveBuffer N W) (hv : Valid b) :
    byte_stream.ReceiveBuffer.impl.right_edge b = ok b.right_edge ∧ b.right_edge.val = (usable b).rightEdge := by
  refine ⟨rfl, ?_⟩
  rw [hv.edge, ByteStream.ReceiveBuffer.rightEdge, usable_capacity, usable_base]

theorem window_spec (b : byte_stream.ReceiveBuffer N W) (hv : Valid b) :
    ∃ w, byte_stream.ReceiveBuffer.window b = ok w ∧ w.val = (usable b).rightEdge - (view b).frontier := by
  obtain ⟨f, hf, hfv⟩ := frontier_spec b hv
  obtain ⟨w, hw, hwv, _⟩ := ok_of_spec (U64.sub_spec (x := b.right_edge) (y := f)
    (by rw [hfv]; exact frontier_le_edge b hv))
  refine ⟨w, by simp only [byte_stream.ReceiveBuffer.window, hf, bind_ok, hw], ?_⟩
  rw [hwv, hfv, (right_edge_spec b hv).2]

theorem get_spec (b : byte_stream.ReceiveBuffer N W) (hv : Valid b) (p : U64) :
    ∃ o, byte_stream.ReceiveBuffer.get b p = ok o ∧ o.map conv = (usable b).get p.val := by
  unfold byte_stream.ReceiveBuffer.get
  rw [ReceiveBufferFacts.get_eq, usable_base]
  split
  · rename_i h
    have : ¬ b.base.val ≤ p.val := by scalar_tac
    exact ⟨none, rfl, by simp [this]⟩
  · rename_i h
    have hlo : b.base.val ≤ p.val := by scalar_tac
    rw [ite_eq_left hlo]
    split
    · rename_i h2
      have he : b.right_edge.val ≤ p.val := by scalar_tac
      rw [hv.edge] at he
      refine ⟨none, rfl, ?_⟩
      rw [usable_slot, ite_eq_right (by omega)]
      rfl
    · rename_i h2
      have hj : p.val - b.base.val < span b := by have := hv.edge; scalar_tac
      have hn := lt_of_lt_of_le hj (span_le b)
      obtain ⟨i, hi, hiv, _⟩ := ok_of_spec (U64.sub_spec (x := p) (y := b.base) hlo)
      have hiu : (UScalar.cast .Usize i).val = p.val - b.base.val := by
        rw [narrow i (by rw [hiv]; have := N.hBounds; scalar_tac), hiv]
      obtain ⟨place, hp, hpv⟩ := slot_spec b (head_le b hv) (UScalar.cast .Usize i)
      have hplace : place.val = pos N.val b.head.val (p.val - b.base.val) := by rw [hpv, hiu]
      have hpl : place.val < N.val := by rw [hplace]; exact ReceiveBufferFacts.pos_lt hn
      simp only [hi, lift, bind_ok, hp, holds_spec b hv.words place hpl, hplace]
      rw [usable_slot, ite_eq_left hj, Option.getD_some]
      unfold cell
      by_cases hh : heldAt b.held (pos N.val b.head.val (p.val - b.base.val)) = true
      · rw [← hplace] at hh ⊢
        simp only [hh, ↓reduceIte, index_ok b.bytes place hpl 0#u8, bind_ok]
        exact ⟨_, rfl, rfl⟩
      · rw [← hplace] at hh ⊢
        simp only [hh, Bool.false_eq_true, ↓reduceIte]
        exact ⟨none, rfl, rfl⟩

theorem overflows_spec (b : byte_stream.ReceiveBuffer N W) (hv : Valid b) (offset length : U64) :
    byte_stream.ReceiveBuffer.overflows b offset length =
      ok (decide (length.val ≠ 0 ∧ b.base.val + span b < offset.val + length.val)) := by
  unfold byte_stream.ReceiveBuffer.overflows
  have he := hv.edge
  split
  · rename_i h
    have : length.val = 0 := by rw [h]; rfl
    simp [this]
  · rename_i h
    have hn : length.val ≠ 0 := fun h0 => h (UScalar.eq_of_val_eq (by rw [h0]; rfl))
    split
    · rename_i h2
      have : b.base.val + span b ≤ offset.val := by scalar_tac
      simp only [Result.ok.injEq]
      symm; rw [decide_eq_true_iff]; omega
    · rename_i h2
      have hlt : offset.val < b.right_edge.val := by scalar_tac
      obtain ⟨d, hd, hdv, _⟩ := ok_of_spec (U64.sub_spec (x := b.right_edge) (y := offset) (by omega))
      simp only [hd, bind_ok, Result.ok.injEq]
      have : (length > d) ↔ d.val < length.val := by simp [UScalar.lt_equiv]
      apply decide_eq_decide.mpr
      rw [this, hdv]
      omega

theorem overlap_spec (b : byte_stream.ReceiveBuffer N W) (hv : Valid b) (offset length : U64)
    (hlen : length.val ≤ Usize.max) :
    ∃ s f c : Usize, byte_stream.ReceiveBuffer.overlap b offset length = ok (s, f, c) ∧
      (s.val, f.val, c.val) = overlapOf b.base.val (span b) offset.val length.val := by
  unfold byte_stream.ReceiveBuffer.overlap overlapOf
  have he := hv.edge
  have hN := span_le b
  have h0 : (0#usize).val = 0 := rfl
  split
  · rename_i h
    have : b.base.val + span b ≤ offset.val := by scalar_tac
    exact ⟨_, _, _, rfl, by rw [ite_eq_left this]; rfl⟩
  · rename_i h
    have h1 : ¬ b.base.val + span b ≤ offset.val := by scalar_tac
    rw [ite_eq_right h1]
    obtain ⟨cap, hcap, hcv, _⟩ := ok_of_spec (U64.sub_spec (x := b.right_edge) (y := b.base) (by omega))
    let width := UScalar.cast .Usize cap
    have hw : width.val = span b := by
      unfold width
      rw [narrow cap (by have := N.hBounds; scalar_tac)]
      omega
    simp only [hcap, lift, bind_ok]
    split
    · rename_i h2
      have hb : b.base.val ≤ offset.val := by scalar_tac
      rw [ite_eq_left hb]
      obtain ⟨i, hi, hiv, _⟩ := ok_of_spec (U64.sub_spec (x := offset) (y := b.base) hb)
      have hf : (UScalar.cast .Usize i).val = offset.val - b.base.val := by
        rw [narrow i (by rw [hiv]; have := N.hBounds; scalar_tac), hiv]
      obtain ⟨room, hr, hrv, _⟩ := ok_of_spec (Usize.sub_spec (x := width) (y := UScalar.cast .Usize i) (by omega))
      simp only [hi, bind_ok]
      rw [hr]
      simp only [bind_ok]
      split
      · rename_i h3
        have hl : length.val < room.val := by have := (UScalar.lt_equiv _ _).mp h3; rw [wide] at this; exact this
        refine ⟨_, _, _, rfl, ?_⟩
        rw [narrow length hlen, hf]
        simp only [Prod.mk.injEq, h0, true_and]
        rw [hrv, hf] at hl
        omega
      · rename_i h3
        have hl : room.val ≤ length.val := by
          have : ¬ length.val < (UScalar.cast .U64 room).val := fun h4 => h3 ((UScalar.lt_equiv _ _).mpr h4)
          rw [wide] at this; omega
        refine ⟨_, _, _, rfl, ?_⟩
        rw [hf]
        simp only [Prod.mk.injEq, h0, true_and]
        rw [hrv, hf] at hl ⊢
        omega
    · rename_i h2
      have hb : ¬ b.base.val ≤ offset.val := by scalar_tac
      rw [ite_eq_right hb]
      obtain ⟨gap, hg, hgv, _⟩ := ok_of_spec (U64.sub_spec (x := b.base) (y := offset) (by omega))
      simp only [hg, bind_ok]
      split
      · rename_i h3
        have : length.val ≤ b.base.val - offset.val := by scalar_tac
        exact ⟨_, _, _, rfl, by rw [ite_eq_left this]; rfl⟩
      · rename_i h3
        have hgl : b.base.val - offset.val < length.val := by scalar_tac
        rw [ite_eq_right (by omega)]
        obtain ⟨rest, hrs, hrsv, _⟩ := ok_of_spec (U64.sub_spec (x := length) (y := gap) (by omega))
        have hgap : (UScalar.cast .Usize gap).val = b.base.val - offset.val := by
          rw [narrow gap (by omega), hgv]
        simp only [hrs, bind_ok]
        split
        · rename_i h4
          have hr : rest.val < width.val := by have := (UScalar.lt_equiv _ _).mp h4; rw [wide] at this; exact this
          refine ⟨_, _, _, rfl, ?_⟩
          rw [hgap, narrow rest (by omega)]
          simp only [Prod.mk.injEq, h0, true_and]
          rw [hrsv, hgv] at hr ⊢
          omega
        · rename_i h4
          have hr : width.val ≤ rest.val := by
            have : ¬ rest.val < (UScalar.cast .U64 width).val := fun h5 => h4 ((UScalar.lt_equiv _ _).mpr h5)
            rw [wide] at this; omega
          refine ⟨_, _, _, rfl, ?_⟩
          rw [hgap, hw]
          simp only [Prod.mk.injEq, h0, true_and]
          rw [hrsv, hgv] at hr
          omega


/-! ## Chunks of a word -/

/-- Within a chunk, the held flags are the bits of `a`'s word from `a % 64` on. -/
theorem heldAt_chunk (h : Array U64 W) {a n : Nat} (hn : a % 64 + n ≤ 64) (j : Nat) (hj : j < n) :
    heldAt h (a + j) = (UScalar.bv (h.val.getD (a / 64) 0#u64)).getLsbD (a % 64 + j) := by
  unfold heldAt
  rw [chunk_div hn (by omega) (by omega), chunk_mod hn (by omega) (by omega)]
  congr 2; omega

/-- A word with the chunk's bits set. -/
theorem heldAt_or (h : Array U64 W) (w : Usize) (hw : w.val < W.val) {a n : Nat} (hwa : w.val = a / 64)
    (hn : a % 64 + n ≤ 64) (mask : U64) (hm : ∀ i, (UScalar.bv mask).getLsbD i = decide (a % 64 ≤ i ∧ i < a % 64 + n))
    (p : Nat) :
    heldAt (h.set w (h.val.getD w.val 0#u64 ||| mask)) p = (heldAt h p || decide (a ≤ p ∧ p < a + n)) := by
  rw [heldAt_set h w hw]
  by_cases hp : p / 64 = w.val
  · rw [ite_eq_left hp, bv_or, BitVec.getLsbD_or, hm]
    unfold heldAt
    rw [hp]
    congr 1
    apply decide_eq_decide.mpr
    omega
  · rw [ite_eq_right hp]
    have : ¬ (a ≤ p ∧ p < a + n) := fun h2 => hp (by rw [hwa]; exact chunk_div hn h2.1 h2.2)
    simp [this]

/-- A word with the chunk's bits cleared. -/
theorem heldAt_andnot (h : Array U64 W) (w : Usize) (hw : w.val < W.val) {a n : Nat} (hwa : w.val = a / 64)
    (hn : a % 64 + n ≤ 64) (mask : U64) (hm : ∀ i, (UScalar.bv mask).getLsbD i = decide (a % 64 ≤ i ∧ i < a % 64 + n))
    (p : Nat) :
    heldAt (h.set w (h.val.getD w.val 0#u64 &&& ~~~mask)) p = (heldAt h p && !decide (a ≤ p ∧ p < a + n)) := by
  rw [heldAt_set h w hw]
  by_cases hp : p / 64 = w.val
  · rw [ite_eq_left hp, bv_and, BitVec.getLsbD_and, bv_not, BitVec.getLsbD_not, hm]
    unfold heldAt
    rw [hp]
    have h64 : p % 64 < UScalarTy.U64.numBits := Nat.mod_lt _ (by decide)
    simp only [h64, decide_true, Bool.true_and]
    congr 2
    apply decide_eq_decide.mpr
    omega
  · rw [ite_eq_right hp]
    have : ¬ (a ≤ p ∧ p < a + n) := fun h2 => hp (by rw [hwa]; exact chunk_div hn h2.1 h2.2)
    simp [this]

/-- The bits of a word under a chunk's mask, shifted down to the chunk's start. -/
theorem masked_shift (w mask : U64) {a n : Nat} (hm : ∀ i, (UScalar.bv mask).getLsbD i = decide (a ≤ i ∧ i < a + n))
    (j : Nat) (hj : j < n) : ((UScalar.bv w &&& UScalar.bv mask) >>> a).getLsbD j = (UScalar.bv w).getLsbD (a + j) := by
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, hm]
  have : a ≤ a + j ∧ a + j < a + n := by omega
  simp [this]

/-- The pieces of one turn of a chunk loop: the slot `a = start + k`, the
chunk's length `n`, its first bit and its word. -/
structure Chunk (start len k a n bit wi : Usize) : Prop where
  at_eq : a.val = start.val + k.val
  n_eq : n.val = min (len.val - k.val) (64 - a.val % 64)
  bit_eq : bit.val = a.val % 64
  word_eq : wi.val = a.val / 64

theorem chunk_bounds {start len k a n bit wi : Usize} (c : Chunk start len k a n bit wi) (hk : k.val < len.val) :
    0 < n.val ∧ n.val ≤ len.val - k.val ∧ a.val % 64 + n.val ≤ 64 := by
  have := c.n_eq; have : a.val % 64 < 64 := Nat.mod_lt _ (by omega); omega

/-- The first steps of a turn of a chunk loop. -/
theorem chunk_steps (start len k : Usize) (hk : k.val < len.val) (hs : start.val + len.val ≤ N.val) :
    ∃ a, start + k = ok a ∧ ∃ i, len - k = ok i ∧ ∃ n, byte_stream.chunk a i = ok n ∧
      ∃ bit, a % byte_stream.WORD_BITS = ok bit ∧ ∃ wi, a / byte_stream.WORD_BITS = ok wi ∧
        Chunk start len k a n bit wi := by
  obtain ⟨a, ha, hav⟩ := ok_of_spec (Usize.add_spec (x := start) (y := k) (by scalar_tac))
  obtain ⟨i, hi, hiv, _⟩ := ok_of_spec (Usize.sub_spec (x := len) (y := k) (by omega))
  obtain ⟨n, hn, hnv⟩ := chunk_spec a i
  obtain ⟨bit, hb, hbv⟩ := ok_of_spec (Usize.rem_spec a (y := byte_stream.WORD_BITS) (by rw [word_bits_val]; omega))
  obtain ⟨wi, hw, hwv⟩ := ok_of_spec (Usize.div_spec a (y := byte_stream.WORD_BITS) (by rw [word_bits_val]; omega))
  rw [word_bits_val] at hbv hwv
  exact ⟨a, ha, i, hi, n, hn, bit, hb, wi, hw, ⟨hav, by rw [hnv, hiv], hbv, hwv⟩⟩


end ReceiveBufferProofs
