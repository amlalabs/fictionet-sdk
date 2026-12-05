module

public import FictionetCore
public import Table
public import ByteStream
public import ReceiveBufferFacts
public import CreditProofs

@[expose] public section

/-! # The reassembly buffer

Theorems about the Aeneas translation of `ReceiveBuffer` in
`base/core/src/byte_stream.rs`, one per translated function, each for every input
that meets its stated conditions, and at the end `obligations`: the translation
meets `ByteStream.ReceiveBuffer.Obligations`.

The code keeps whether slot `p` holds a byte in bit `p % 64` of word `p / 64`
of `held` (`heldAt`). A buffer `b` is seen through `view`: slot `j` of the
spec's buffer is the byte in ring slot `pos N b.head j` when that slot is held.
`Valid b` is what every buffer the code makes satisfies: `N = 64 * WORDS`, a
head inside the ring, the right edge `N` past the base, and `readable_len` the
length of the leading run. Spec-only facts are in `ReceiveBufferFacts`. -/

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

/-- What every buffer the code makes satisfies. -/
structure Valid (b : byte_stream.ReceiveBuffer N W) : Prop where
  words : N.val = 64 * W.val
  head : HeadOk N.val b.head.val
  edge : b.right_edge.val = b.base.val + N.val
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

/-! ## Scalars, arrays and results -/

theorem wide (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  apply UScalar.cast_val_mod_pow_greater_numBits_eq
  simp only [UScalarTy.numBits]
  cases System.Platform.numBits_eq <;> simp_all

theorem narrow (x : U64) (h : x.val ≤ Usize.max) : (UScalar.cast .Usize x).val = x.val := by
  have hs := UScalar.cast_inBounds_spec .Usize x (by rw [UScalar.max_USize_eq]; exact h)
  simpa [lift] using hs

theorem usize_le (x : Usize) : x.val ≤ U64.max := by
  have := x.hBounds
  rcases Usize.bounds_eq with h | h <;> scalar_tac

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

theorem add_ok_bound {x y z : U64} (h : x + y = ok z) : x.val + y.val ≤ U64.max := by
  have := UScalar.add_equiv x y
  rw [h] at this
  simp only [Result.match.ok] at this
  scalar_tac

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
    (hz : b.held.val = List.replicate W.val 0#u64) (hh : b.head.val = 0) (he : b.right_edge.val = b.base.val + N.val)
    (hr : b.readable_len.val = 0) :
    Valid b ∧ view b = ByteStream.ReceiveBuffer.empty N.val b.base.val := by
  have hview := view_of_unheld b (heldAt_zeros b.held hz)
  refine ⟨⟨hw, Or.inr hh, he, ?_⟩, hview⟩
  rw [hview, hr]
  simp [ByteStream.ReceiveBuffer.readableLength, ByteStream.ReceiveBuffer.readable,
    ByteStream.ReceiveBuffer.empty, ByteStream.ReceiveBuffer.leadingRun_replicate_none]

/-- `new` returns exactly when `N = 64 * W` and the right edge fits in a
`u64`, and what it returns is an empty `Valid` buffer. -/
theorem new_spec (N W : Usize) (base : U64) :
    ((∃ b, byte_stream.ReceiveBuffer.new N W base = ok b) ↔
      (N.val = 64 * W.val ∧ base.val + N.val ≤ U64.max)) ∧
    ∀ b, byte_stream.ReceiveBuffer.new N W base = ok b →
      Valid b ∧ view b = ByteStream.ReceiveBuffer.empty N.val base.val := by
  have made : N.val = 64 * W.val → base.val + N.val ≤ U64.max →
      ∃ b, byte_stream.ReceiveBuffer.new N W base = ok b ∧ Valid b ∧
        view b = ByteStream.ReceiveBuffer.empty N.val base.val := by
    intro hw h
    unfold byte_stream.ReceiveBuffer.new
    obtain ⟨m, hm, hmv⟩ := ok_of_spec (Usize.mul_spec (x := W) (y := byte_stream.WORD_BITS)
      (by rw [word_bits_val]; have : N.val ≤ Usize.max := by scalar_tac
          omega))
    rw [word_bits_val] at hmv
    have hNm : N = m := UScalar.eq_of_val_eq (by rw [hmv]; omega)
    have hma : massert (N = m) = ok () := by simp [massert, hNm]
    obtain ⟨e, he, hev⟩ := ok_of_spec (U64.add_spec (x := base) (y := UScalar.cast .U64 N) (by rw [wide]; exact h))
    simp only [hm, bind_ok, lift, wrapping_mul_of_mul hm, hma, he]
    refine ⟨_, rfl, ?_⟩
    exact empty_valid _ hw (by simp) rfl (by rw [hev, wide]) rfl
  have bounds : ∀ b, byte_stream.ReceiveBuffer.new N W base = ok b →
      N.val = 64 * W.val ∧ base.val + N.val ≤ U64.max := by
    intro b h
    unfold byte_stream.ReceiveBuffer.new at h
    obtain ⟨i, hi, h1⟩ := bind_ok_inv h
    simp only [lift, bind_ok, wrapping_mul_of_mul hi] at h1
    obtain ⟨u, hu, h2⟩ := bind_ok_inv h1
    have hNi : N = i := by
      unfold massert at hu
      split at hu
      · assumption
      · simp at hu
    have hm := UScalar.mul_equiv W byte_stream.WORD_BITS
    rw [show UScalar.mul W byte_stream.WORD_BITS = W * byte_stream.WORD_BITS from rfl, hi] at hm
    simp only [Result.match.ok] at hm
    obtain ⟨e, he, _⟩ := bind_ok_inv h2
    have hb := add_ok_bound he
    rw [wide] at hb
    refine ⟨?_, hb⟩
    rw [hNi, hm.2.1, word_bits_val]
    omega
  refine ⟨⟨fun ⟨b, hb⟩ => bounds b hb, fun ⟨hw, h⟩ => ?_⟩, fun b hb => ?_⟩
  · obtain ⟨b, hb, _⟩ := made hw h
    exact ⟨b, hb⟩
  · obtain ⟨hw, h⟩ := bounds b hb
    obtain ⟨b', hb', hv, hview⟩ := made hw h
    rw [hb] at hb'
    simp only [Result.ok.injEq] at hb'
    subst hb'
    exact ⟨hv, hview⟩

theorem reset_spec (b : byte_stream.ReceiveBuffer N W) (hw : N.val = 64 * W.val) (base : U64)
    (h : base.val + N.val ≤ U64.max) :
    ∃ b', byte_stream.ReceiveBuffer.reset b base = ok b' ∧ b'.base = base ∧ Valid b' ∧
      view b' = ByteStream.ReceiveBuffer.empty N.val base.val := by
  unfold byte_stream.ReceiveBuffer.reset
  obtain ⟨s1, hs1, hs1l, hs1v⟩ := ok_of_spec (core.slice.Slice.fill.spec core.clone.CloneU64
    (Array.to_slice b.held) 0#u64 (by simp))
  obtain ⟨e, he, hev⟩ := ok_of_spec (U64.add_spec (x := base) (y := UScalar.cast .U64 N) (by rw [wide]; exact h))
  simp only [lift, Array.to_slice_mut, bind_ok]
  simp only [uncurry_apply_pair]
  rw [hs1]
  simp only [bind_ok, he]
  refine ⟨_, rfl, rfl, ?_⟩
  have hl : s1.val.length = W.val := by rw [hs1v]; simp [Array.to_slice]
  apply empty_valid _ hw ?_ rfl (by rw [hev, wide]) rfl
  rw [Array.from_slice_val _ _ hl, hs1v]
  simp [Array.to_slice]

theorem frontier_spec (b : byte_stream.ReceiveBuffer N W) (hv : Valid b) (h : b.base.val + N.val ≤ U64.max) :
    ∃ f, byte_stream.ReceiveBuffer.frontier b = ok f ∧ f.val = (view b).frontier := by
  unfold byte_stream.ReceiveBuffer.frontier
  have := ready_le b hv
  obtain ⟨f, hf, hfv⟩ := ok_of_spec (U64.add_spec (x := b.base) (y := UScalar.cast .U64 b.readable_len)
    (by rw [wide]; omega))
  refine ⟨f, by simp only [lift, bind_ok, hf], ?_⟩
  rw [hfv, wide, hv.ready]
  rfl

theorem right_edge_spec (b : byte_stream.ReceiveBuffer N W) (hv : Valid b) :
    byte_stream.ReceiveBuffer.impl.right_edge b = ok b.right_edge ∧ b.right_edge.val = (view b).rightEdge := by
  refine ⟨rfl, ?_⟩
  rw [hv.edge]
  simp only [ByteStream.ReceiveBuffer.rightEdge, view_capacity, view_base]

theorem window_spec (b : byte_stream.ReceiveBuffer N W) (hv : Valid b) :
    ∃ w, byte_stream.ReceiveBuffer.window b = ok w ∧ w.val = (view b).window := by
  unfold byte_stream.ReceiveBuffer.window
  have := ready_le b hv
  obtain ⟨d, hd, hdv, _⟩ := ok_of_spec (Usize.sub_spec (x := N) (y := b.readable_len) this)
  refine ⟨UScalar.cast .U64 d, by simp only [hd, bind_ok], ?_⟩
  rw [wide, hdv]
  simp only [ByteStream.ReceiveBuffer.window, ByteStream.ReceiveBuffer.rightEdge, ByteStream.ReceiveBuffer.frontier,
    view_capacity, view_base, ← hv.ready]
  omega

theorem get_spec (b : byte_stream.ReceiveBuffer N W) (hv : Valid b) (p : U64) :
    ∃ o, byte_stream.ReceiveBuffer.get b p = ok o ∧ o.map conv = (view b).get p.val := by
  unfold byte_stream.ReceiveBuffer.get
  rw [ReceiveBufferFacts.get_eq, view_base]
  split
  · rename_i h
    have : ¬ b.base.val ≤ p.val := by scalar_tac
    exact ⟨none, rfl, by simp [this]⟩
  · rename_i h
    have hlo : b.base.val ≤ p.val := by scalar_tac
    rw [ite_eq_left hlo]
    split
    · rename_i h2
      have : N.val ≤ p.val - b.base.val := by have := hv.edge; scalar_tac
      refine ⟨none, rfl, ?_⟩
      rw [view_slot, ite_eq_right (by omega)]
      rfl
    · rename_i h2
      have hj : p.val - b.base.val < N.val := by have := hv.edge; scalar_tac
      obtain ⟨i, hi, hiv, _⟩ := ok_of_spec (U64.sub_spec (x := p) (y := b.base) hlo)
      have hiu : (UScalar.cast .Usize i).val = p.val - b.base.val := by
        rw [narrow i (by rw [hiv]; have := N.hBounds; scalar_tac), hiv]
      obtain ⟨place, hp, hpv⟩ := slot_spec b (head_le b hv) (UScalar.cast .Usize i)
      have hplace : place.val = pos N.val b.head.val (p.val - b.base.val) := by rw [hpv, hiu]
      have hpl : place.val < N.val := by rw [hplace]; exact ReceiveBufferFacts.pos_lt hj
      simp only [hi, lift, bind_ok, hp, holds_spec b hv.words place hpl, hplace]
      rw [view_slot, ite_eq_left hj, Option.getD_some]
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
      ok (decide (length.val ≠ 0 ∧ b.base.val + N.val < offset.val + length.val)) := by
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
      have : b.base.val + N.val ≤ offset.val := by scalar_tac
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
      (s.val, f.val, c.val) = overlapOf b.base.val N.val offset.val length.val := by
  unfold byte_stream.ReceiveBuffer.overlap overlapOf
  have he := hv.edge
  have hN := usize_le N
  have h0 : (0#usize).val = 0 := rfl
  split
  · rename_i h
    have : b.base.val + N.val ≤ offset.val := by scalar_tac
    exact ⟨_, _, _, rfl, by rw [ite_eq_left this]; rfl⟩
  · rename_i h
    have h1 : ¬ b.base.val + N.val ≤ offset.val := by scalar_tac
    rw [ite_eq_right h1]
    split
    · rename_i h2
      have hb : b.base.val ≤ offset.val := by scalar_tac
      rw [ite_eq_left hb]
      obtain ⟨i, hi, hiv, _⟩ := ok_of_spec (U64.sub_spec (x := offset) (y := b.base) hb)
      have hf : (UScalar.cast .Usize i).val = offset.val - b.base.val := by
        rw [narrow i (by rw [hiv]; have := N.hBounds; scalar_tac), hiv]
      obtain ⟨room, hr, hrv, _⟩ := ok_of_spec (Usize.sub_spec (x := N) (y := UScalar.cast .Usize i) (by omega))
      simp only [hi, lift, bind_ok, hr]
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
        simp only [hrs, lift, bind_ok]
        split
        · rename_i h4
          have hr : rest.val < N.val := by have := (UScalar.lt_equiv _ _).mp h4; rw [wide] at this; exact this
          refine ⟨_, _, _, rfl, ?_⟩
          rw [hgap, narrow rest (by omega)]
          simp only [Prod.mk.injEq, h0, true_and]
          rw [hrsv, hgv] at hr ⊢
          omega
        · rename_i h4
          have hr : N.val ≤ rest.val := by
            have : ¬ rest.val < (UScalar.cast .U64 N).val := fun h5 => h4 ((UScalar.lt_equiv _ _).mpr h5)
            rw [wide] at this; omega
          refine ⟨_, _, _, rfl, ?_⟩
          rw [hgap]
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

/-! ## Runs of whole words

A run of slots `[start, start + len)` covers the words from `start / 64` to
`(start + len - 1) / 64`: the code treats the partial words at its ends
through masks and the words between whole. -/

theorem max_bits (i : Nat) : (UScalar.bv core.num.U64.MAX).getLsbD i = decide (i < 64) := by
  have hv : core.num.U64.MAX.val = 2 ^ 64 - 1 := by simp [core.num.U64.MAX, U64.rMax]
  rw [getLsbD_val, hv, Nat.testBit_two_pow_sub_one]

theorem zero_bits (i : Nat) : (UScalar.bv (0#u64)).getLsbD i = false := by
  rw [getLsbD_val]; simp

theorem or_eq_zero (x y : U64) : x ||| y = 0#u64 ↔ x = 0#u64 ∧ y = 0#u64 := by
  rw [eq_zero_iff_bits, eq_zero_iff_bits, eq_zero_iff_bits]
  simp only [bv_or, BitVec.getLsbD_or, Bool.or_eq_false_iff]
  constructor
  · intro h; exact ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩
  · intro h i hi; exact ⟨h.1 i hi, h.2 i hi⟩

theorem slice_index_ok {α : Type} [Inhabited α] (s : Slice α) (i : Usize) (h : i.val < s.length) (d : α) :
    Slice.index_usize s i = ok (s.val.getD i.val d) := by
  rw [getD_eq _ _ _ h]
  simp [Slice.index_usize, List.getElem?_eq_getElem h]

/-- A word under a mask is zero exactly when none of the masked slots is held. -/
theorem masked_zero (h : Array U64 W) (w : Nat) (mask : U64) {lo n : Nat} (hn : lo + n ≤ 64)
    (hm : ∀ i, (UScalar.bv mask).getLsbD i = decide (lo ≤ i ∧ i < lo + n)) :
    (h.val.getD w 0#u64 &&& mask = 0#u64) ↔
      ∀ p, 64 * w + lo ≤ p → p < 64 * w + lo + n → heldAt h p = false := by
  rw [eq_zero_iff_bits]
  constructor
  · intro H p h1 h2
    have := H (p - 64 * w) (by omega)
    rw [bv_and, BitVec.getLsbD_and, hm] at this
    unfold heldAt
    rw [show p / 64 = w by omega, show p % 64 = p - 64 * w by omega]
    simpa [show lo ≤ p - 64 * w ∧ p - 64 * w < lo + n by omega] using this
  · intro H i hi
    rw [bv_and, BitVec.getLsbD_and, hm]
    by_cases hin : lo ≤ i ∧ i < lo + n
    · have := H (64 * w + i) (by omega) (by omega)
      unfold heldAt at this
      rw [show (64 * w + i) / 64 = w by omega, show (64 * w + i) % 64 = i by omega] at this
      rw [this, Bool.false_and]
    · simp [hin]

/-- A word is zero exactly when none of its slots is held. -/
theorem word_zero (h : Array U64 W) (w : Nat) :
    h.val.getD w 0#u64 = 0#u64 ↔ ∀ p, 64 * w ≤ p → p < 64 * w + 64 → heldAt h p = false := by
  rw [eq_zero_iff_bits]
  constructor
  · intro H p h1 h2
    unfold heldAt
    rw [show p / 64 = w by omega]
    exact H _ (Nat.mod_lt _ (by omega))
  · intro H i hi
    have := H (64 * w + i) (by omega) (by omega)
    unfold heldAt at this
    rwa [show (64 * w + i) / 64 = w by omega, show (64 * w + i) % 64 = i by omega] at this

/-- Every slot of a word with every bit set is held. -/
theorem word_full (h : Array U64 W) (w : Nat) (hw : h.val.getD w 0#u64 = core.num.U64.MAX) (p : Nat)
    (h1 : 64 * w ≤ p) (h2 : p < 64 * w + 64) : heldAt h p = true := by
  unfold heldAt
  rw [show p / 64 = w by omega, hw, max_bits]
  exact decide_eq_true (Nat.mod_lt _ (by omega))

/-- Words `[i, i + k)` all set to `v`. -/
theorem heldAt_fill (h a : Array U64 W) (i k : Nat) (v : U64) (hik : i + k ≤ W.val)
    (ha : a.val = h.val.setSlice! i (List.replicate k v)) (p : Nat) :
    heldAt a p = if i ≤ p / 64 ∧ p / 64 < i + k then (UScalar.bv v).getLsbD (p % 64) else heldAt h p := by
  have hl : h.val.length = W.val := h.property
  unfold heldAt
  rw [ha, List.getD_eq_getElem?_getD]
  split
  · rename_i hin
    rw [List.setSlice!_getElem?_middle _ _ _ _ ⟨hin.1, by simp; omega, by omega⟩]
    simp [show p / 64 - i < k by omega]
  · rename_i hout
    rw [List.setSlice!_getElem?_same _ _ _ _ (by simp; omega), ← List.getD_eq_getElem?_getD]

/-- The first steps of a function over a run: its end, its first and last
words, and its first bit. -/
structure Span (start len e first last lo : Usize) : Prop where
  e_eq : e.val = start.val + len.val
  first_eq : first.val = start.val / 64
  last_eq : last.val = (start.val + len.val - 1) / 64
  lo_eq : lo.val = start.val % 64

theorem span_steps (start len : Usize) (hl : 0 < len.val) (hb : start.val + len.val ≤ N.val) :
    ∃ e, start + len = ok e ∧ ∃ first, start / byte_stream.WORD_BITS = ok first ∧
      ∃ i, e - 1#usize = ok i ∧ ∃ last, i / byte_stream.WORD_BITS = ok last ∧
        ∃ lo, start % byte_stream.WORD_BITS = ok lo ∧ Span start len e first last lo := by
  obtain ⟨e, he, hev⟩ := ok_of_spec (Usize.add_spec (x := start) (y := len) (by scalar_tac))
  obtain ⟨first, hf, hfv⟩ := ok_of_spec (Usize.div_spec start (y := byte_stream.WORD_BITS)
    (by rw [word_bits_val]; omega))
  obtain ⟨i, hi, hiv, _⟩ := ok_of_spec (Usize.sub_spec (x := e) (y := 1#usize) (by rw [one_val]; omega))
  obtain ⟨last, hla, hlav⟩ := ok_of_spec (Usize.div_spec i (y := byte_stream.WORD_BITS)
    (by rw [word_bits_val]; omega))
  obtain ⟨lo, hlo, hlov⟩ := ok_of_spec (Usize.rem_spec start (y := byte_stream.WORD_BITS)
    (by rw [word_bits_val]; omega))
  rw [word_bits_val] at hfv hlav hlov
  rw [one_val] at hiv
  exact ⟨e, he, first, hf, i, hi, last, hla, lo, hlo, ⟨hev, hfv, by rw [hlav, hiv, hev], hlov⟩⟩

theorem or_words_loop_spec (s : Slice U64) :
    ∀ (m : Nat) (seen : U64) (i : Usize), s.length - i.val = m → i.val ≤ s.length →
      ∃ r, byte_stream.or_words_loop s seen i = ok r ∧
        (r = 0#u64 ↔ seen = 0#u64 ∧ ∀ j, i.val ≤ j → j < s.length → s.val.getD j 0#u64 = 0#u64) := by
  intro m
  induction m with
  | zero =>
    intro seen i hm hle
    unfold byte_stream.or_words_loop
    rw [loop]
    simp only [byte_stream.or_words_loop.body, not_lt_of_val_le (show (Slice.len s).val ≤ i.val by
      rw [Slice.len_val]; omega), ↓reduceIte, bind_ok]
    exact ⟨seen, rfl, fun h => ⟨h, fun j h1 h2 => absurd h2 (by omega)⟩, fun h => h.1⟩
  | succ m ih =>
    intro seen i hm hle
    have hlt : i.val < s.length := by omega
    obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    rw [one_val] at hi1v
    unfold byte_stream.or_words_loop at ih ⊢
    rw [loop]
    have hbody : byte_stream.or_words_loop.body s seen i =
        ok (ControlFlow.cont (seen ||| s.val.getD i.val 0#u64, i1)) := by
      simp only [byte_stream.or_words_loop.body, lt_of_val_lt (show i.val < (Slice.len s).val by
        rw [Slice.len_val]; exact hlt), ↓reduceIte, slice_index_ok s i hlt 0#u64, lift, bind_ok, hi1]
    simp only [hbody, bind_ok]
    obtain ⟨r, hr, hrz⟩ := ih (seen ||| s.val.getD i.val 0#u64) i1 (by omega) (by omega)
    refine ⟨r, hr, ?_⟩
    rw [hrz, or_eq_zero]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun j hj1 hj2 => ?_⟩
      by_cases hji : j = i.val
      · rw [hji]; exact h2
      · exact h3 j (by omega) hj2
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, h2 i.val (le_refl _) hlt⟩, fun j hj1 hj2 => h2 j (by omega) hj2⟩

theorem or_words_spec (s : Slice U64) :
    ∃ r, byte_stream.or_words s = ok r ∧
      (r = 0#u64 ↔ ∀ j, j < s.length → s.val.getD j 0#u64 = 0#u64) := by
  obtain ⟨r, hr, hrz⟩ := or_words_loop_spec s _ 0#u64 0#usize rfl (by simp)
  refine ⟨r, hr, ?_⟩
  rw [hrz]
  simp only [zero_val, Nat.zero_le, true_implies, true_and]

theorem full_words_loop_spec (s : Slice U64) :
    ∀ (m : Nat) (i : Usize), s.length - i.val = m → i.val ≤ s.length →
      (∀ j, j < i.val → s.val.getD j 0#u64 = core.num.U64.MAX) →
      ∃ c : Usize, byte_stream.full_words_loop s i = ok c ∧ c.val ≤ s.length ∧
        ∀ j, j < c.val → s.val.getD j 0#u64 = core.num.U64.MAX := by
  intro m
  induction m with
  | zero =>
    intro i hm hle hfull
    unfold byte_stream.full_words_loop
    rw [loop]
    simp only [byte_stream.full_words_loop.body, not_lt_of_val_le (show (Slice.len s).val ≤ i.val by
      rw [Slice.len_val]; omega), ↓reduceIte, bind_ok]
    exact ⟨i, rfl, hle, hfull⟩
  | succ m ih =>
    intro i hm hle hfull
    have hlt : i.val < s.length := by omega
    have hlt' : i < Slice.len s := lt_of_val_lt (by rw [Slice.len_val]; exact hlt)
    unfold byte_stream.full_words_loop at ih ⊢
    rw [loop]
    by_cases hx : s.val.getD i.val 0#u64 = core.num.U64.MAX
    · obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      rw [one_val] at hi1v
      have hbody : byte_stream.full_words_loop.body s i = ok (ControlFlow.cont i1) := by
        simp only [byte_stream.full_words_loop.body, hlt', ↓reduceIte, slice_index_ok s i hlt 0#u64, hx,
          bne_self_eq_false, Bool.false_eq_true, bind_ok, hi1]
      simp only [hbody, bind_ok]
      exact ih i1 (by omega) (by omega) (fun j hj => by
        by_cases hji : j = i.val
        · rw [hji]; exact hx
        · exact hfull j (by omega))
    · have hbody : byte_stream.full_words_loop.body s i = ok (ControlFlow.done i) := by
        simp only [byte_stream.full_words_loop.body, hlt', ↓reduceIte, slice_index_ok s i hlt 0#u64,
          bne_iff_ne.mpr hx, bind_ok]
      simp only [hbody, bind_ok]
      exact ⟨i, rfl, hle, hfull⟩

theorem full_words_spec (s : Slice U64) :
    ∃ c : Usize, byte_stream.full_words s = ok c ∧ c.val ≤ s.length ∧
      ∀ j, j < c.val → s.val.getD j 0#u64 = core.num.U64.MAX :=
  full_words_loop_spec s _ 0#usize rfl (by simp) (fun j hj => by simp at hj)

/-- `held_bits` is zero exactly when no slot of the run is held. -/
theorem held_bits_spec (b : byte_stream.ReceiveBuffer N W) (hw : N.val = 64 * W.val) (start len : Usize)
    (hl : 0 < len.val) (hb : start.val + len.val ≤ N.val) :
    ∃ x, byte_stream.ReceiveBuffer.held_bits b start len = ok x ∧
      (x = 0#u64 ↔ ∀ p, start.val ≤ p → p < start.val + len.val → heldAt b.held p = false) := by
  obtain ⟨e, he, first, hf, i, hi, last, hla, lo, hlo, ⟨hsE, hsF, hsL, hsO⟩⟩ := span_steps start len hl hb
  have hfl : first.val ≤ last.val := by omega
  have hlW : last.val < W.val := by omega
  have hfW : first.val < W.val := by omega
  have hlo64 : lo.val < 64 := by omega
  unfold byte_stream.ReceiveBuffer.held_bits
  simp only [he, hf, hi, hla, hlo, bind_ok]
  split
  · rename_i heq
    have hsame : first.val = last.val := by rw [heq]
    obtain ⟨m, hm, hmb⟩ := bits_spec lo len hlo64 (by omega)
    refine ⟨b.held.val.getD first.val 0#u64 &&& m, by simp only [index_ok b.held first hfW 0#u64, hm, bind_ok], ?_⟩
    rw [masked_zero b.held first.val m (lo := lo.val) (n := len.val)
      (by omega) hmb]
    have h64 : 64 * first.val + lo.val = start.val := by omega
    rw [h64]
  · rename_i hne
    have hlt : first.val < last.val := by
      have : first.val ≠ last.val := fun h => hne (UScalar.eq_of_val_eq h)
      omega
    obtain ⟨r1, hr1, hr1v, _⟩ := ok_of_spec (Usize.sub_spec (x := byte_stream.WORD_BITS) (y := lo)
      (by rw [word_bits_val]; omega))
    rw [word_bits_val] at hr1v
    obtain ⟨m1, hm1, hm1b⟩ := bits_spec lo r1 hlo64 (by omega)
    obtain ⟨t, ht, htv⟩ := ok_of_spec (Usize.mul_spec (x := last) (y := byte_stream.WORD_BITS)
      (by rw [word_bits_val]; have : N.val ≤ Usize.max := by scalar_tac
          omega))
    rw [word_bits_val] at htv
    obtain ⟨u, hu, huv, _⟩ := ok_of_spec (Usize.sub_spec (x := e) (y := t)
      (by omega))
    obtain ⟨m3, hm3, hm3b⟩ := bits_spec 0#usize u (by simp)
      (by simp only [zero_val]; omega)
    obtain ⟨f1, hf1, hf1v⟩ := ok_of_spec (Usize.add_spec (x := first) (y := 1#usize) (by scalar_tac))
    rw [one_val] at hf1v
    obtain ⟨sl, hsl, hslv, hsll⟩ := ok_of_spec (Array.index_SliceIndexRangeUsizeSlice.step
      b.held { start := f1, «end» := last } ((UScalar.le_equiv _ _).mpr (by simp only; omega))
      ((UScalar.le_equiv _ _).mpr (by simp only; omega)))
    simp only at hslv hsll
    obtain ⟨o, ho, hoz⟩ := or_words_spec sl
    refine ⟨((b.held.val.getD first.val 0#u64 &&& m1) ||| (b.held.val.getD last.val 0#u64 &&& m3)) ||| o,
      by simp only [index_ok b.held first hfW 0#u64, hr1, hm1, lift, bind_ok,
      index_ok b.held last hlW 0#u64, ht, hu, hm3, hf1, hsl, ho], ?_⟩
    rw [or_eq_zero, or_eq_zero, hoz,
      masked_zero b.held first.val m1 (lo := lo.val) (n := r1.val) (by omega) hm1b,
      masked_zero b.held last.val m3 (lo := 0) (n := u.val) (by omega) (by intro i; rw [hm3b, zero_val])]
    have hl : b.held.val.length = W.val := b.held.property
    have hmid : ∀ j, j < sl.length → sl.val.getD j 0#u64 = b.held.val.getD (f1.val + j) 0#u64 := by
      intro j hj
      rw [List.getD_eq_getElem?_getD, hslv, List.getElem?_slice _ _ _ _ ⟨by omega, by omega⟩,
        ← List.getD_eq_getElem?_getD]
    constructor
    · rintro ⟨⟨hA, hB⟩, hC⟩ p h1 h2
      by_cases hp1 : p < 64 * first.val + 64
      · exact hA p (by omega) (by omega)
      · by_cases hp3 : 64 * last.val ≤ p
        · exact hB p (by omega) (by omega)
        · have hj : p / 64 - f1.val < sl.length := by rw [hsll]; omega
          have := hC _ hj
          rw [hmid _ hj, word_zero] at this
          exact this p (by omega) (by omega)
    · intro H
      refine ⟨⟨fun p h1 h2 => H p (by omega) (by omega),
        fun p h1 h2 => H p (by omega) (by omega)⟩,
        fun j hj => ?_⟩
      rw [hmid _ hj, word_zero]
      intro p h1 h2
      exact H p (by omega) (by rw [hsll] at hj; omega)

/-- `mark` sets the run's bits and keeps the others. -/
theorem mark_spec (s : byte_stream.ReceiveBuffer N W) (hw : N.val = 64 * W.val) (start len : Usize)
    (hl : 0 < len.val) (hb : start.val + len.val ≤ N.val) :
    ∃ h', byte_stream.ReceiveBuffer.mark s start len = ok { s with held := h' } ∧
      ∀ p, heldAt h' p = (heldAt s.held p || decide (start.val ≤ p ∧ p < start.val + len.val)) := by
  obtain ⟨e, he, first, hf, i, hi, last, hla, lo, hlo, ⟨hsE, hsF, hsL, hsO⟩⟩ := span_steps start len hl hb
  have hfl : first.val ≤ last.val := by omega
  have hlW : last.val < W.val := by omega
  have hfW : first.val < W.val := by omega
  have hlo64 : lo.val < 64 := by omega
  unfold byte_stream.ReceiveBuffer.mark
  simp only [he, hf, hi, hla, hlo, bind_ok]
  split
  · rename_i heq
    have hsame : first.val = last.val := by rw [heq]
    obtain ⟨m, hm, hmb⟩ := bits_spec lo len hlo64 (by omega)
    refine ⟨s.held.set first (s.held.val.getD first.val 0#u64 ||| m),
      by simp only [hm, index_ok s.held first hfW 0#u64, lift, bind_ok, update_ok s.held first hfW],
      fun p => ?_⟩
    exact heldAt_or s.held first hfW (a := start.val) (n := len.val) hsF
      (by omega) m (by intro i; rw [hmb, hsO]) p
  · rename_i hne
    have hlt : first.val < last.val := by
      have : first.val ≠ last.val := fun h => hne (UScalar.eq_of_val_eq h)
      omega
    obtain ⟨r1, hr1, hr1v, _⟩ := ok_of_spec (Usize.sub_spec (x := byte_stream.WORD_BITS) (y := lo)
      (by rw [word_bits_val]; omega))
    rw [word_bits_val] at hr1v
    obtain ⟨m1, hm1, hm1b⟩ := bits_spec lo r1 hlo64 (by omega)
    obtain ⟨f1, hf1, hf1v⟩ := ok_of_spec (Usize.add_spec (x := first) (y := 1#usize) (by scalar_tac))
    rw [one_val] at hf1v
    obtain ⟨h1, hh1⟩ : ∃ h1, h1 = s.held.set first (s.held.val.getD first.val 0#u64 ||| m1) := ⟨_, rfl⟩
    obtain ⟨⟨sl, back⟩, hsl, hslv, hsll, hback⟩ := ok_of_spec (Array.index_mut_SliceIndexRangeUsizeSlice.step
      h1 { start := f1, «end» := last } ((UScalar.le_equiv _ _).mpr (by simp only; omega))
      ((UScalar.le_equiv _ _).mpr (by simp only; omega)))
    simp only at hslv hsll hback
    obtain ⟨sl2, hsl2, hsl2l, hsl2v⟩ := ok_of_spec (core.slice.Slice.fill.spec core.clone.CloneU64 sl
      core.num.U64.MAX (by simp))
    obtain ⟨t, ht, htv⟩ := ok_of_spec (Usize.mul_spec (x := last) (y := byte_stream.WORD_BITS)
      (by rw [word_bits_val]; have : N.val ≤ Usize.max := by scalar_tac
          omega))
    rw [word_bits_val] at htv
    obtain ⟨u, hu, huv, _⟩ := ok_of_spec (Usize.sub_spec (x := e) (y := t)
      (by omega))
    obtain ⟨m3, hm3, hm3b⟩ := bits_spec 0#usize u (by simp)
      (by simp only [zero_val]; omega)
    refine ⟨(back sl2).set last ((back sl2).val.getD last.val 0#u64 ||| m3), ?_, fun p => ?_⟩
    · simp only [hr1, hm1, index_ok s.held first hfW 0#u64, lift, bind_ok, update_ok s.held first hfW, ← hh1, hf1,
        hsl, uncurry_apply_pair, hsl2, ht, hu, hm3, index_ok (back sl2) last hlW 0#u64,
        update_ok (back sl2) last hlW]
    · have hl1 : sl.length = last.val - f1.val := hsll
      rw [heldAt_or (back sl2) last hlW (a := t.val) (n := u.val) (by rw [htv]; omega)
        (by omega) m3
        (by intro i; rw [hm3b, zero_val, show t.val % 64 = 0 by rw [htv]; omega]) p]
      rw [heldAt_fill h1 (back sl2) f1.val sl.length core.num.U64.MAX (by omega)
        (by rw [hback, hsl2v]) p]
      rw [hh1, heldAt_or s.held first hfW (a := start.val) (n := r1.val) hsF
        (by omega) m1 (by intro i; rw [hm1b, hsO]) p]
      rw [max_bits]
      by_cases hmid : f1.val ≤ p / 64 ∧ p / 64 < f1.val + sl.length
      · rw [ite_eq_left hmid]
        have hin : start.val ≤ p ∧ p < start.val + len.val := by
          omega
        simp [hin, Nat.mod_lt p (show 0 < 64 by omega)]
      · rw [ite_eq_right hmid, Bool.or_assoc]
        congr 1
        rw [Bool.eq_iff_iff]
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        rw [hl1] at hmid
        constructor
        · intro h; omega
        · intro h; omega

/-- `full_run` from a slot at the start of a word: a number of slots no more
than `left` and the room left in the ring, all held. -/
theorem full_run_spec (b : byte_stream.ReceiveBuffer N W) (hw : N.val = 64 * W.val) (at' left : Usize)
    (hat : at'.val < N.val) (hal : at'.val % 64 = 0) :
    ∃ c : Usize, byte_stream.ReceiveBuffer.full_run b at' left = ok c ∧ c.val ≤ left.val ∧
      c.val ≤ N.val - at'.val ∧ ∀ p, at'.val ≤ p → p < at'.val + c.val → heldAt b.held p = true := by
  unfold byte_stream.ReceiveBuffer.full_run
  obtain ⟨room, hr, hrv, _⟩ := ok_of_spec (Usize.sub_spec (x := N) (y := at') (by omega))
  obtain ⟨span, hspan, hsv⟩ : ∃ span : Usize, (if left < room then ok left else ok room) = ok span ∧
      span.val = min left.val room.val := by
    split
    · rename_i h; have := (UScalar.lt_equiv _ _).mp h; exact ⟨left, rfl, by omega⟩
    · rename_i h
      have : ¬ left.val < room.val := fun h2 => h ((UScalar.lt_equiv _ _).mpr h2)
      exact ⟨room, rfl, by omega⟩
  obtain ⟨first, hf, hfv⟩ := ok_of_spec (Usize.div_spec at' (y := byte_stream.WORD_BITS)
    (by rw [word_bits_val]; omega))
  obtain ⟨k, hk, hkv⟩ := ok_of_spec (Usize.div_spec span (y := byte_stream.WORD_BITS)
    (by rw [word_bits_val]; omega))
  rw [word_bits_val] at hfv hkv
  obtain ⟨f2, hf2, hf2v⟩ := ok_of_spec (Usize.add_spec (x := first) (y := k) (by scalar_tac))
  have hfk : f2.val ≤ W.val := by rw [hf2v, hfv, hkv]; omega
  obtain ⟨sl, hsl, hslv, hsll⟩ := ok_of_spec (Array.index_SliceIndexRangeUsizeSlice.step
    b.held { start := first, «end» := f2 } ((UScalar.le_equiv _ _).mpr (by simp only; omega))
    ((UScalar.le_equiv _ _).mpr (by simp only; omega)))
  simp only at hslv hsll
  obtain ⟨c, hc, hcl, hcf⟩ := full_words_spec sl
  have hckl : c.val ≤ k.val := by rw [hsll] at hcl; omega
  obtain ⟨c64, hc64, hc64v⟩ := ok_of_spec (Usize.mul_spec (x := c) (y := byte_stream.WORD_BITS)
    (by rw [word_bits_val]; have : N.val ≤ Usize.max := by scalar_tac
        omega))
  rw [word_bits_val] at hc64v
  refine ⟨c64, by simp only [hr, hspan, hf, hk, hf2, hsl, hc, hc64, bind_ok], by omega, by omega,
    fun p h1 h2 => ?_⟩
  have hl : b.held.val.length = W.val := b.held.property
  have hj : p / 64 - first.val < c.val := by omega
  have := hcf _ hj
  rw [List.getD_eq_getElem?_getD, hslv, List.getElem?_slice _ _ _ _ ⟨by omega, by omega⟩,
    ← List.getD_eq_getElem?_getD, show first.val + (p / 64 - first.val) = p / 64 by omega] at this
  exact word_full b.held (p / 64) this p (by omega) (by omega)

/-! ## Conflicts -/

open Classical in
theorem differs_loop_spec (b : byte_stream.ReceiveBuffer N W) (data : Slice U8) (fr a n : Usize) (held : U64)
    (hb : a.val + n.val ≤ N.val) (hd : fr.val + n.val ≤ data.length) (hn : n.val ≤ 64) :
    ∀ (m : Nat) (i : Usize), n.val - i.val = m → i.val ≤ n.val →
      byte_stream.ReceiveBuffer.differs_loop b data fr a n held i =
        ok (decide (∃ j, i.val ≤ j ∧ j < n.val ∧ (UScalar.bv held).getLsbD j = true ∧
          b.bytes.val.getD (a.val + j) 0#u8 ≠ data.val.getD (fr.val + j) 0#u8)) := by
  intro m
  induction m with
  | zero =>
    intro i hm hle
    unfold byte_stream.ReceiveBuffer.differs_loop
    rw [loop]
    simp only [byte_stream.ReceiveBuffer.differs_loop.body, not_lt_of_val_le (show n.val ≤ i.val by omega), ↓reduceIte,
      bind_ok]
    congr 1; symm
    rw [decide_eq_false_iff_not]
    rintro ⟨j, h1, h2, _⟩
    omega
  | succ m ih =>
    intro i hm hle
    have hlt : i.val < n.val := by omega
    obtain ⟨s, hs, _, hsb⟩ := ok_of_spec (U64.ShiftRight_spec held i (by omega))
    obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    rw [one_val] at hi1v
    have hrest := ih i1 (by omega) (by omega)
    unfold byte_stream.ReceiveBuffer.differs_loop at hrest ⊢
    rw [loop]
    have hlater : ∀ (hit : Prop), ¬ hit → (hit ∨ ∃ j, i1.val ≤ j ∧ j < n.val ∧ (UScalar.bv held).getLsbD j = true ∧
          b.bytes.val.getD (a.val + j) 0#u8 ≠ data.val.getD (fr.val + j) 0#u8) →
        (∃ j, i1.val ≤ j ∧ j < n.val ∧ (UScalar.bv held).getLsbD j = true ∧
          b.bytes.val.getD (a.val + j) 0#u8 ≠ data.val.getD (fr.val + j) 0#u8) := by
      intro hit hn' h
      rcases h with h | h
      · exact absurd h hn'
      · exact h
    have hstep : ∀ (now : Prop), (now ↔ ((UScalar.bv held).getLsbD i.val = true ∧
          b.bytes.val.getD (a.val + i.val) 0#u8 ≠ data.val.getD (fr.val + i.val) 0#u8)) →
        ((∃ j, i.val ≤ j ∧ j < n.val ∧ (UScalar.bv held).getLsbD j = true ∧
          b.bytes.val.getD (a.val + j) 0#u8 ≠ data.val.getD (fr.val + j) 0#u8) ↔
        (now ∨ ∃ j, i1.val ≤ j ∧ j < n.val ∧ (UScalar.bv held).getLsbD j = true ∧
          b.bytes.val.getD (a.val + j) 0#u8 ≠ data.val.getD (fr.val + j) 0#u8)) := by
      intro now hnow
      constructor
      · rintro ⟨j, h1, h2, h3, h4⟩
        by_cases hji : j = i.val
        · subst hji; exact Or.inl (hnow.mpr ⟨h3, h4⟩)
        · exact Or.inr ⟨j, by omega, h2, h3, h4⟩
      · rintro (h | ⟨j, h1, h2, h3, h4⟩)
        · exact ⟨i.val, le_refl _, hlt, (hnow.mp h).1, (hnow.mp h).2⟩
        · exact ⟨j, by omega, h2, h3, h4⟩
    have hbit : (s &&& 1#u64 = 1#u64) ↔ (UScalar.bv held).getLsbD i.val = true := by
      rw [and_one_eq_one, hsb, BitVec.getLsbD_ushiftRight, Nat.add_zero]
    by_cases hh : (UScalar.bv held).getLsbD i.val = true
    · obtain ⟨p, hp, hpv⟩ := ok_of_spec (Usize.add_spec (x := a) (y := i) (by scalar_tac))
      obtain ⟨q, hq, hqv⟩ := ok_of_spec (Usize.add_spec (x := fr) (y := i) (by scalar_tac))
      have hpl : p.val < N.val := by omega
      have hql : q.val < data.length := by omega
      by_cases hne : b.bytes.val.getD p.val 0#u8 = data.val.getD q.val 0#u8
      · have hbody : byte_stream.ReceiveBuffer.differs_loop.body b data fr a n held i = ok (ControlFlow.cont i1) := by
          simp only [byte_stream.ReceiveBuffer.differs_loop.body, lt_of_val_lt hlt, ↓reduceIte, hs, lift, bind_ok,
            hbit.mpr hh, hp, index_ok b.bytes p hpl 0#u8, hq, slice_ok data q hql 0#u8, hne, bne_self_eq_false,
            Bool.false_eq_true, hi1]
        simp only [hbody, bind_ok]
        rw [hrest]
        congr 1
        apply decide_eq_decide.mpr
        rw [hstep False ⟨fun h => h.elim, fun h => h.2 (by rw [← hpv, ← hqv]; exact hne)⟩]
        simp
      · have hb' : (b.bytes.val.getD p.val 0#u8 != data.val.getD q.val 0#u8) = true := bne_iff_ne.mpr hne
        have hbody : byte_stream.ReceiveBuffer.differs_loop.body b data fr a n held i = ok (ControlFlow.done true) := by
          simp only [byte_stream.ReceiveBuffer.differs_loop.body, lt_of_val_lt hlt, ↓reduceIte, hs, lift, bind_ok,
            hbit.mpr hh, hp, index_ok b.bytes p hpl 0#u8, hq, slice_ok data q hql 0#u8, hb']
        simp only [hbody, bind_ok]
        congr 1; symm
        rw [decide_eq_true_iff]
        exact ⟨i.val, le_refl _, hlt, hh, by rw [← hpv, ← hqv]; exact hne⟩
    · have hne : ¬ (s &&& 1#u64 = 1#u64) := fun h => hh (hbit.mp h)
      have hbody : byte_stream.ReceiveBuffer.differs_loop.body b data fr a n held i = ok (ControlFlow.cont i1) := by
        simp only [byte_stream.ReceiveBuffer.differs_loop.body, lt_of_val_lt hlt, ↓reduceIte, hs, lift, bind_ok, hne,
          hi1]
      simp only [hbody, bind_ok]
      rw [hrest]
      congr 1
      apply decide_eq_decide.mpr
      rw [hstep False (by simp [hh])]
      simp

open Classical in
theorem differs_spec (b : byte_stream.ReceiveBuffer N W) (data : Slice U8) (fr a n : Usize) (held : U64)
    (hb : a.val + n.val ≤ N.val) (hd : fr.val + n.val ≤ data.length) (hn : n.val ≤ 64) :
    byte_stream.ReceiveBuffer.differs b data fr a n held =
      ok (decide (∃ j, j < n.val ∧ (UScalar.bv held).getLsbD j = true ∧
        b.bytes.val.getD (a.val + j) 0#u8 ≠ data.val.getD (fr.val + j) 0#u8)) := by
  unfold byte_stream.ReceiveBuffer.differs
  rw [differs_loop_spec b data fr a n held hb hd hn _ 0#usize rfl (by simp)]
  congr 1
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨j, _, h2, h3⟩; exact ⟨j, h2, h3⟩
  · rintro ⟨j, h2, h3⟩; exact ⟨j, by simp, h2, h3⟩

theorem matches_loop_spec (n : Usize) (kept sent : Slice U8) (hh : n.val ≤ kept.length)
    (hg : n.val ≤ sent.length) :
    ∀ (m : Nat) (same : Bool) (i : Usize), n.val - i.val = m → i.val ≤ n.val →
      byte_stream.ReceiveBuffer.matches_loop n kept sent same i =
        ok (same && decide (∀ j, i.val ≤ j → j < n.val → kept.val.getD j 0#u8 = sent.val.getD j 0#u8)) := by
  intro m
  induction m with
  | zero =>
    intro same i hm hle
    unfold byte_stream.ReceiveBuffer.matches_loop
    rw [loop]
    simp only [byte_stream.ReceiveBuffer.matches_loop.body, not_lt_of_val_le (show n.val ≤ i.val by omega),
      ↓reduceIte, bind_ok]
    have hall : ∀ j, i.val ≤ j → j < n.val → kept.val.getD j 0#u8 = sent.val.getD j 0#u8 := by
      intro j h1 h2; omega
    rw [decide_eq_true hall, Bool.and_true]
  | succ m ih =>
    intro same i hm hle
    have hlt : i.val < n.val := by omega
    obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    rw [one_val] at hi1v
    have hrest := ih (same && decide (kept.val.getD i.val 0#u8 = sent.val.getD i.val 0#u8)) i1 (by omega) (by omega)
    unfold byte_stream.ReceiveBuffer.matches_loop at hrest ⊢
    rw [loop]
    have hbody : byte_stream.ReceiveBuffer.matches_loop.body n kept sent same i =
        ok (ControlFlow.cont (same && decide (kept.val.getD i.val 0#u8 = sent.val.getD i.val 0#u8), i1)) := by
      simp only [byte_stream.ReceiveBuffer.matches_loop.body, lt_of_val_lt hlt, ↓reduceIte,
        slice_ok kept i (by omega) 0#u8, slice_ok sent i (by omega) 0#u8, hi1, bind_ok]
    simp only [hbody, bind_ok]
    rw [hrest, Bool.and_assoc, ← Bool.decide_and]
    congr 2
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨h0, h⟩ j h1 h2
      by_cases hji : j = i.val
      · subst hji; exact h0
      · exact h j (by omega) h2
    · intro h
      exact ⟨h i.val (le_refl _) hlt, fun j h1 h2 => h j (by omega) h2⟩

theorem matches_spec (b : byte_stream.ReceiveBuffer N W) (data : Slice U8) (fr a n : Usize)
    (hb : a.val + n.val ≤ N.val) (hd : fr.val + n.val ≤ data.length) :
    byte_stream.ReceiveBuffer.matches b data fr a n =
      ok (decide (∀ j, j < n.val → b.bytes.val.getD (a.val + j) 0#u8 = data.val.getD (fr.val + j) 0#u8)) := by
  unfold byte_stream.ReceiveBuffer.matches
  obtain ⟨e, he, hev⟩ := ok_of_spec (Usize.add_spec (x := a) (y := n) (by scalar_tac))
  obtain ⟨x, hx, hxv, hxl⟩ := ok_of_spec (Array.index_SliceIndexRangeUsizeSlice.step b.bytes
    { start := a, «end» := e } ((UScalar.le_equiv _ _).mpr (by simp only; omega))
    ((UScalar.le_equiv _ _).mpr (by simp only; omega)))
  obtain ⟨f, hf, hfv⟩ := ok_of_spec (Usize.add_spec (x := fr) (y := n) (by scalar_tac))
  obtain ⟨y, hy, hyv, hyl⟩ := ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    { start := fr, «end» := f } data ((UScalar.le_equiv _ _).mpr (show fr.val ≤ f.val by omega))
    (show f.val ≤ data.length by omega))
  simp only at hxv hxl hyv hyl
  have hbl : b.bytes.val.length = N.val := b.bytes.property
  simp only [he, hx, hf, bind_ok]
  rw [show core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) data
    { start := fr, «end» := f } = core.slice.index.SliceIndexRangeUsizeSlice.index { start := fr, «end» := f } data
    from rfl, hy, bind_ok, matches_loop_spec n x y (by rw [hxl]; omega) (by rw [hyl]; omega) _ true 0#usize rfl
    (by simp), Bool.true_and]
  have hdl : data.val.length = data.length := rfl
  congr 1
  apply decide_eq_decide.mpr
  constructor
  · intro h j hj
    have := h j (by simp) hj
    rwa [hxv, hyv, getD_slice _ _ _ _ (by omega) (by omega), getD_slice _ _ _ _ (by omega) (by omega)] at this
  · intro h j _ hj
    rw [hxv, hyv, getD_slice _ _ _ _ (by omega) (by omega), getD_slice _ _ _ _ (by omega) (by omega)]
    exact h j hj

/-- Physical slot `p` holds a byte other than `x`. -/
def DiffersAt (b : byte_stream.ReceiveBuffer N W) (p : Nat) (x : U8) : Prop :=
  heldAt b.held p = true ∧ b.bytes.val.getD p 0#u8 ≠ x

open Classical in
theorem conflicts_run_loop_spec (b : byte_stream.ReceiveBuffer N W) (hw : N.val = 64 * W.val) (data : Slice U8)
    (fr start len : Usize) (hb : start.val + len.val ≤ N.val) (hd : fr.val + len.val ≤ data.length) :
    ∀ (m : Nat) (k : Usize), len.val - k.val = m → k.val ≤ len.val →
      byte_stream.ReceiveBuffer.conflicts_run_loop b data fr start len k =
        ok (decide (∃ j, k.val ≤ j ∧ j < len.val ∧
          DiffersAt b (start.val + j) (data.val.getD (fr.val + j) 0#u8))) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro k hm hle
  unfold byte_stream.ReceiveBuffer.conflicts_run_loop
  rw [loop]
  by_cases hk : k.val < len.val
  · obtain ⟨a, ha, i, hi, n, hn, bit, hbit, wi, hwi, c⟩ := chunk_steps start len k hk hb
    obtain ⟨hn0, hnk, hnw⟩ := chunk_bounds c hk
    have hwl : wi.val < W.val := by rw [c.word_eq]; exact word_lt (by rw [c.at_eq]; omega) hw
    obtain ⟨mask, hmask, hmb⟩ := bits_spec bit n (by rw [c.bit_eq]; omega) (by rw [c.bit_eq]; omega)
    obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec (Usize.add_spec (x := k) (y := n) (by scalar_tac))
    have hrest := ih (len.val - k1.val) (by omega) k1 rfl (by omega)
    unfold byte_stream.ReceiveBuffer.conflicts_run_loop at hrest
    set word := b.held.val.getD wi.val 0#u64 with hword
    /- The chunk's slots and the word's bits. -/
    have hheld : ∀ j, j < n.val → heldAt b.held (a.val + j) = (UScalar.bv word).getLsbD (bit.val + j) := by
      intro j hj; rw [heldAt_chunk b.held hnw j hj, c.bit_eq, hword, c.word_eq]
    have hsplit : ∀ (now : Prop), (now ↔ ∃ j, j < n.val ∧ DiffersAt b (a.val + j) (data.val.getD (fr.val + k.val + j) 0#u8)) →
        ((∃ j, k.val ≤ j ∧ j < len.val ∧ DiffersAt b (start.val + j) (data.val.getD (fr.val + j) 0#u8)) ↔
          (now ∨ ∃ j, k1.val ≤ j ∧ j < len.val ∧ DiffersAt b (start.val + j) (data.val.getD (fr.val + j) 0#u8))) := by
      intro now hnow
      rw [hnow]
      constructor
      · rintro ⟨j, h1, h2, h3⟩
        by_cases hjn : j < k1.val
        · refine Or.inl ⟨j - k.val, by omega, ?_⟩
          rw [show a.val + (j - k.val) = start.val + j by rw [c.at_eq]; omega,
            show fr.val + k.val + (j - k.val) = fr.val + j by omega]
          exact h3
        · exact Or.inr ⟨j, by omega, h2, h3⟩
      · rintro (⟨j, h1, h3⟩ | ⟨j, h1, h2, h3⟩)
        · refine ⟨k.val + j, by omega, by omega, ?_⟩
          rw [show start.val + (k.val + j) = a.val + j by rw [c.at_eq]; omega,
            show fr.val + (k.val + j) = fr.val + k.val + j by omega]
          exact h3
        · exact ⟨j, by omega, h2, h3⟩
    by_cases hA : (word &&& mask) = mask
    · /- Every slot of the chunk is held: the chunk is compared whole. -/
      have hall : ∀ j, j < n.val → heldAt b.held (a.val + j) = true := by
        intro j hj
        have := (eq_iff_bits _ _).mp hA (bit.val + j) (by rw [c.bit_eq]; omega)
        rw [bv_and, BitVec.getLsbD_and, hmb] at this
        rw [hheld j hj]
        simpa [show bit.val ≤ bit.val + j ∧ bit.val + j < bit.val + n.val by omega] using this
      obtain ⟨q, hq, hqv⟩ := ok_of_spec (Usize.add_spec (x := fr) (y := k) (by scalar_tac))
      have hmatch := matches_spec b data q a n (by rw [c.at_eq]; omega) (by rw [hqv]; omega)
      have hnow : (¬ ∀ j, j < n.val → b.bytes.val.getD (a.val + j) 0#u8 = data.val.getD (q.val + j) 0#u8) ↔
          ∃ j, j < n.val ∧ DiffersAt b (a.val + j) (data.val.getD (fr.val + k.val + j) 0#u8) := by
        rw [hqv]
        constructor
        · intro h
          obtain ⟨j, hj⟩ := Classical.not_forall.mp h
          obtain ⟨hjn, hne⟩ := Classical.not_imp.mp hj
          exact ⟨j, hjn, hall j hjn, hne⟩
        · rintro ⟨j, hj, _, hne⟩ h
          exact hne (h j hj)
      by_cases hm : ∀ j, j < n.val → b.bytes.val.getD (a.val + j) 0#u8 = data.val.getD (q.val + j) 0#u8
      · have hbody : byte_stream.ReceiveBuffer.conflicts_run_loop.body b data fr start len k =
            ok (ControlFlow.cont k1) := by
          simp only [byte_stream.ReceiveBuffer.conflicts_run_loop.body, lt_of_val_lt hk, ↓reduceIte, ha, hi, hn, hbit,
            hmask, hwi, index_ok b.held wi hwl 0#u64, ← hword, lift, bind_ok, hA, hq, hmatch, decide_eq_true hm, ↓reduceIte, hk1]
        simp only [hbody, bind_ok]
        rw [hrest]
        congr 1
        apply decide_eq_decide.mpr
        rw [hsplit False (by simp only [false_iff]; exact fun h => (hnow.mpr h) hm)]
        simp
      · have hbody : byte_stream.ReceiveBuffer.conflicts_run_loop.body b data fr start len k =
            ok (ControlFlow.done true) := by
          simp only [byte_stream.ReceiveBuffer.conflicts_run_loop.body, lt_of_val_lt hk, ↓reduceIte, ha, hi, hn, hbit,
            hmask, hwi, index_ok b.held wi hwl 0#u64, ← hword, lift, bind_ok, hA, hq, hmatch, decide_eq_false hm, Bool.false_eq_true, ↓reduceIte]
        simp only [hbody, bind_ok]
        congr 1; symm
        rw [decide_eq_true_iff, hsplit _ hnow]
        exact Or.inl hm
    · by_cases hz : (word &&& mask) = 0#u64
      · have hnone : ¬ ∃ j, j < n.val ∧ DiffersAt b (a.val + j) (data.val.getD (fr.val + k.val + j) 0#u8) := by
          rintro ⟨j, hj, hj1, _⟩
          have := (eq_zero_iff_bits _).mp hz (bit.val + j) (by rw [c.bit_eq]; omega)
          rw [bv_and, BitVec.getLsbD_and, hmb, ← hheld j hj, hj1] at this
          simp at this; omega
        have hA0 : ¬ (0#u64 = mask) := fun h => hA (by rw [hz]; exact h)
        have hbody : byte_stream.ReceiveBuffer.conflicts_run_loop.body b data fr start len k =
            ok (ControlFlow.cont k1) := by
          simp only [byte_stream.ReceiveBuffer.conflicts_run_loop.body, lt_of_val_lt hk, ↓reduceIte, ha, hi, hn, hbit,
            hmask, hwi, index_ok b.held wi hwl 0#u64, ← hword, lift, bind_ok, hz, hA0, bne_self_eq_false,
            Bool.false_eq_true, hk1]
        simp only [hbody, bind_ok]
        rw [hrest]
        congr 1
        apply decide_eq_decide.mpr
        rw [hsplit False (by simp only [false_iff]; exact hnone)]
        simp
      · obtain ⟨q, hq, hqv⟩ := ok_of_spec (Usize.add_spec (x := fr) (y := k) (by scalar_tac))
        obtain ⟨t, ht, _, htb⟩ := ok_of_spec (U64.ShiftRight_spec (word &&& mask) bit (by rw [c.bit_eq]; omega))
        have hdiff := differs_spec b data q a n t (by rw [c.at_eq]; omega) (by rw [hqv]; omega) (by omega)
        have hnow : (∃ j, j < n.val ∧ (UScalar.bv t).getLsbD j = true ∧
              b.bytes.val.getD (a.val + j) 0#u8 ≠ data.val.getD (q.val + j) 0#u8) ↔
            ∃ j, j < n.val ∧ DiffersAt b (a.val + j) (data.val.getD (fr.val + k.val + j) 0#u8) := by
          constructor
          · rintro ⟨j, hj, h1, h2⟩
            refine ⟨j, hj, ?_, by rw [← hqv]; exact h2⟩
            rw [htb, show U64.bv (word &&& mask) = UScalar.bv word &&& UScalar.bv mask from rfl, masked_shift word mask (a := bit.val) (n := n.val) hmb j hj] at h1
            rw [hheld j hj]; exact h1
          · rintro ⟨j, hj, h1, h2⟩
            refine ⟨j, hj, ?_, by rw [hqv]; exact h2⟩
            rw [htb, show U64.bv (word &&& mask) = UScalar.bv word &&& UScalar.bv mask from rfl, masked_shift word mask (a := bit.val) (n := n.val) hmb j hj, ← hheld j hj]; exact h1
        by_cases hd' : ∃ j, j < n.val ∧ (UScalar.bv t).getLsbD j = true ∧
            b.bytes.val.getD (a.val + j) 0#u8 ≠ data.val.getD (q.val + j) 0#u8
        · have hbody : byte_stream.ReceiveBuffer.conflicts_run_loop.body b data fr start len k =
              ok (ControlFlow.done true) := by
            simp only [byte_stream.ReceiveBuffer.conflicts_run_loop.body, lt_of_val_lt hk, ↓reduceIte, ha, hi, hn, hbit,
              hmask, hwi, index_ok b.held wi hwl 0#u64, ← hword, lift, bind_ok, hA, hq, ht, hdiff, hd', decide_true]
            simp [hz]
          simp only [hbody, bind_ok]
          congr 1; symm
          rw [decide_eq_true_iff, hsplit _ hnow]
          exact Or.inl hd'
        · have hbody : byte_stream.ReceiveBuffer.conflicts_run_loop.body b data fr start len k =
              ok (ControlFlow.cont k1) := by
            simp only [byte_stream.ReceiveBuffer.conflicts_run_loop.body, lt_of_val_lt hk, ↓reduceIte, ha, hi, hn, hbit,
              hmask, hwi, index_ok b.held wi hwl 0#u64, ← hword, lift, bind_ok, hA, hq, ht, hdiff, hd', decide_false,
              Bool.false_eq_true, hk1]
            simp [hz]
          simp only [hbody, bind_ok]
          rw [hrest]
          congr 1
          apply decide_eq_decide.mpr
          rw [hsplit _ hnow]
          exact ⟨Or.inr, fun h => h.resolve_left hd'⟩
  · simp only [byte_stream.ReceiveBuffer.conflicts_run_loop.body, not_lt_of_val_le (show len.val ≤ k.val by omega),
      ↓reduceIte, bind_ok]
    congr 1; symm
    rw [decide_eq_false_iff_not]
    rintro ⟨j, h1, h2, _⟩
    omega

open Classical in
theorem conflicts_run_spec (b : byte_stream.ReceiveBuffer N W) (hw : N.val = 64 * W.val) (data : Slice U8)
    (fr start len : Usize) (hb : start.val + len.val ≤ N.val) (hd : fr.val + len.val ≤ data.length) :
    byte_stream.ReceiveBuffer.conflicts_run b data fr start len =
      ok (decide (∃ j, j < len.val ∧ DiffersAt b (start.val + j) (data.val.getD (fr.val + j) 0#u8))) := by
  unfold byte_stream.ReceiveBuffer.conflicts_run
  rw [conflicts_run_loop_spec b hw data fr start len hb hd _ 0#usize rfl (by simp)]
  congr 1
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨j, _, h2, h3⟩; exact ⟨j, h2, h3⟩
  · rintro ⟨j, h2, h3⟩; exact ⟨j, by simp, h2, h3⟩

/-- The segment's byte for slot `first + i`, at `skip + i` in `data`, differs
from the byte held in that slot. -/
def Differs (b : byte_stream.ReceiveBuffer N W) (data : List U8) (skip first i : Nat) : Prop :=
  ∃ x, cell b (first + i) = some x ∧ x ≠ conv (data.getD (skip + i) 0#u8)

theorem differs_iff_differsAt (b : byte_stream.ReceiveBuffer N W) (data : List U8) (skip first i : Nat) :
    Differs b data skip first i ↔ DiffersAt b (pos N.val b.head.val (first + i)) (data.getD (skip + i) 0#u8) := by
  unfold Differs DiffersAt cell
  constructor
  · rintro ⟨x, hx, hne⟩
    split at hx
    · rename_i hh
      simp only [Option.some.injEq] at hx
      exact ⟨hh, fun h => hne (by rw [← hx, h])⟩
    · cases hx
  · rintro ⟨hh, hne⟩
    rw [ite_eq_left hh]
    exact ⟨_, rfl, fun h => hne (conv_inj h)⟩

open Classical in
theorem conflicts_spec (b : byte_stream.ReceiveBuffer N W) (hv : Valid b) (data : Slice U8)
    (skip first count : Usize) (hb : first.val + count.val ≤ N.val) (hd : skip.val + count.val ≤ data.length) :
    byte_stream.ReceiveBuffer.conflicts b data skip first count =
      ok (decide (∃ i, i < count.val ∧ Differs b data.val skip.val first.val i)) := by
  unfold byte_stream.ReceiveBuffer.conflicts
  obtain ⟨start, hs, hsv⟩ := slot_spec b (head_le b hv) first
  have hsl : start.val ≤ N.val := by
    have := head_le b hv; rw [hsv]; unfold pos; split <;> omega
  obtain ⟨room, hr, hrv, _⟩ := ok_of_spec (Usize.sub_spec (x := N) (y := start) (by omega))
  have hpos : ∀ i, i < count.val → pos N.val b.head.val (first.val + i) =
      if i < room.val then start.val + i else i - room.val := by
    intro i hi
    rw [ReceiveBufferFacts.pos_wrap hv.head (by omega), ← hsv, ← hrv]
  simp only [hs, hr, bind_ok]
  split
  · rename_i hle
    have hcr : count.val ≤ room.val := (UScalar.le_equiv _ _).mp hle
    rw [conflicts_run_spec b hv.words data skip start count (by omega) hd]
    congr 1
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨j, hj, h⟩; exact ⟨j, hj, by rw [differs_iff_differsAt, hpos j hj, ite_eq_left (by omega)]; exact h⟩
    · rintro ⟨j, hj, h⟩; rw [differs_iff_differsAt, hpos j hj, ite_eq_left (by omega)] at h; exact ⟨j, hj, h⟩
  · rename_i hle
    have hcr : room.val < count.val := by
      have : ¬ count.val ≤ room.val := fun h2 => hle ((UScalar.le_equiv _ _).mpr h2)
      omega
    rw [conflicts_run_spec b hv.words data skip start room (by omega) (by omega)]
    obtain ⟨q, hq, hqv⟩ := ok_of_spec (Usize.add_spec (x := skip) (y := room) (by scalar_tac))
    obtain ⟨d, hdd, hdv, _⟩ := ok_of_spec (Usize.sub_spec (x := count) (y := room) (by omega))
    have h2 := conflicts_run_spec b hv.words data q 0#usize d (by simp; omega) (by omega)
    have hiff : (∃ i, i < count.val ∧ Differs b data.val skip.val first.val i) ↔
        ((∃ j, j < room.val ∧ DiffersAt b (start.val + j) (data.val.getD (skip.val + j) 0#u8)) ∨
          ∃ j, j < d.val ∧ DiffersAt b ((0#usize).val + j) (data.val.getD (q.val + j) 0#u8)) := by
      constructor
      · rintro ⟨i, hi, h⟩
        rw [differs_iff_differsAt, hpos i hi] at h
        by_cases hir : i < room.val
        · rw [ite_eq_left hir] at h; exact Or.inl ⟨i, hir, h⟩
        · rw [ite_eq_right hir] at h
          refine Or.inr ⟨i - room.val, by omega, ?_⟩
          rw [zero_val, Nat.zero_add, show q.val + (i - room.val) = skip.val + i by omega]
          exact h
      · rintro (⟨j, hj, h⟩ | ⟨j, hj, h⟩)
        · exact ⟨j, by omega, by rw [differs_iff_differsAt, hpos j (by omega), ite_eq_left hj]; exact h⟩
        · refine ⟨room.val + j, by omega, ?_⟩
          rw [differs_iff_differsAt, hpos _ (by omega), ite_eq_right (by omega), show room.val + j - room.val = j by omega,
            show skip.val + (room.val + j) = q.val + j by omega]
          rw [zero_val, Nat.zero_add] at h
          exact h
    by_cases h1 : ∃ j, j < room.val ∧ DiffersAt b (start.val + j) (data.val.getD (skip.val + j) 0#u8)
    · simp only [h1, decide_true, bind_ok, ↓reduceIte]
      congr 1
      symm
      rw [decide_eq_true_iff, hiff]; exact Or.inl h1
    · simp only [h1, decide_false, bind_ok, Bool.false_eq_true, ↓reduceIte, hq, hdd, h2]
      congr 1
      apply decide_eq_decide.mpr
      rw [hiff]
      exact ⟨Or.inr, fun h => h.resolve_left h1⟩

/-! ## Storing a segment -/

theorem store_gaps_loop_spec (data : Slice U8) (fr a n : Usize) (held : U64)
    (hb : a.val + n.val ≤ N.val) (hd : fr.val + n.val ≤ data.length) (hn : n.val ≤ 64) :
    ∀ (m : Nat) (s : byte_stream.ReceiveBuffer N W) (i : Usize), n.val - i.val = m → i.val ≤ n.val →
      ∃ bytes, byte_stream.ReceiveBuffer.store_gaps_loop s data fr a n held i = ok { s with bytes := bytes } ∧
        ∀ p, bytes.val.getD p 0#u8 =
          if a.val + i.val ≤ p ∧ p < a.val + n.val ∧ (UScalar.bv held).getLsbD (p - a.val) = false then
            data.val.getD (fr.val + (p - a.val)) 0#u8
          else s.bytes.val.getD p 0#u8 := by
  intro m
  induction m with
  | zero =>
    intro s i hm hle
    unfold byte_stream.ReceiveBuffer.store_gaps_loop
    rw [loop]
    simp only [byte_stream.ReceiveBuffer.store_gaps_loop.body, not_lt_of_val_le (show n.val ≤ i.val by omega), ↓reduceIte,
      bind_ok]
    refine ⟨s.bytes, rfl, fun p => ?_⟩
    rw [ite_eq_right (by omega)]
  | succ m ih =>
    intro s i hm hle
    have hlt : i.val < n.val := by omega
    obtain ⟨t, ht, _, htb⟩ := ok_of_spec (U64.ShiftRight_spec held i (by omega))
    obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    rw [one_val] at hi1v
    have hbit : (t &&& 1#u64 = 0#u64) ↔ (UScalar.bv held).getLsbD i.val = false := by
      rw [and_one_eq_zero, htb, BitVec.getLsbD_ushiftRight, Nat.add_zero]
    unfold byte_stream.ReceiveBuffer.store_gaps_loop at ih ⊢
    rw [loop]
    by_cases hz : (UScalar.bv held).getLsbD i.val = false
    · obtain ⟨q, hq, hqv⟩ := ok_of_spec (Usize.add_spec (x := fr) (y := i) (by scalar_tac))
      obtain ⟨p0, hp0, hp0v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := i) (by scalar_tac))
      have hql : q.val < data.length := by omega
      have hpl : p0.val < N.val := by omega
      have hbody : byte_stream.ReceiveBuffer.store_gaps_loop.body data fr a n held s i =
          ok (ControlFlow.cont ({ s with bytes := s.bytes.set p0 (data.val.getD q.val 0#u8) }, i1)) := by
        simp only [byte_stream.ReceiveBuffer.store_gaps_loop.body, lt_of_val_lt hlt, ↓reduceIte, ht, lift, bind_ok,
          hbit.mpr hz, hq, slice_ok data q hql 0#u8, hp0, update_ok s.bytes p0 hpl, hi1]
      simp only [hbody, bind_ok]
      obtain ⟨bytes, hr, hbv⟩ := ih { s with bytes := s.bytes.set p0 (data.val.getD q.val 0#u8) } i1 (by omega)
        (by omega)
      refine ⟨bytes, hr, fun p => ?_⟩
      rw [hbv p]
      have hbl : p0.val < s.bytes.val.length := by rw [s.bytes.property]; exact hpl
      simp only [Array.set_val_eq, getD_set _ _ _ _ _ hbl]
      by_cases hp : p = a.val + i.val
      · subst hp
        rw [ite_eq_right (by omega), ite_eq_left (by rw [hp0v]), ite_eq_left ⟨by omega, by omega, by simpa using hz⟩,
          hqv, show a.val + i.val - a.val = i.val by omega]
      · have hne : p0.val ≠ p := by rw [hp0v]; exact fun h => hp h.symm
        rw [ite_eq_right hne]
        by_cases hin : a.val + i1.val ≤ p ∧ p < a.val + n.val ∧ (UScalar.bv held).getLsbD (p - a.val) = false
        · rw [ite_eq_left hin, ite_eq_left ⟨by omega, hin.2.1, hin.2.2⟩]
        · rw [ite_eq_right hin, ite_eq_right (fun h => hin ⟨by omega, h.2.1, h.2.2⟩)]
    · have hne : ¬ (t &&& 1#u64 = 0#u64) := fun h => hz (hbit.mp h)
      have hbody : byte_stream.ReceiveBuffer.store_gaps_loop.body data fr a n held s i =
          ok (ControlFlow.cont (s, i1)) := by
        simp only [byte_stream.ReceiveBuffer.store_gaps_loop.body, lt_of_val_lt hlt, ↓reduceIte, ht, lift, bind_ok, hne,
          hi1]
      simp only [hbody, bind_ok]
      obtain ⟨bytes, hr, hbv⟩ := ih s i1 (by omega) (by omega)
      refine ⟨bytes, hr, fun p => ?_⟩
      rw [hbv p]
      by_cases hp : p = a.val + i.val
      · subst hp
        rw [ite_eq_right (by omega), ite_eq_right (by simp only [Nat.add_sub_cancel_left]; simp [hz])]
      · by_cases hin : a.val + i1.val ≤ p ∧ p < a.val + n.val ∧ (UScalar.bv held).getLsbD (p - a.val) = false
        · rw [ite_eq_left hin, ite_eq_left ⟨by omega, hin.2.1, hin.2.2⟩]
        · rw [ite_eq_right hin, ite_eq_right (fun h => hin ⟨by omega, h.2.1, h.2.2⟩)]

theorem store_gaps_spec (s : byte_stream.ReceiveBuffer N W) (data : Slice U8) (fr a n : Usize) (held : U64)
    (hb : a.val + n.val ≤ N.val) (hd : fr.val + n.val ≤ data.length) (hn : n.val ≤ 64) :
    ∃ bytes, byte_stream.ReceiveBuffer.store_gaps s data fr a n held = ok { s with bytes := bytes } ∧
      ∀ p, bytes.val.getD p 0#u8 =
        if a.val ≤ p ∧ p < a.val + n.val ∧ (UScalar.bv held).getLsbD (p - a.val) = false then
          data.val.getD (fr.val + (p - a.val)) 0#u8
        else s.bytes.val.getD p 0#u8 := by
  unfold byte_stream.ReceiveBuffer.store_gaps
  obtain ⟨bytes, h, hv⟩ := store_gaps_loop_spec data fr a n held hb hd hn _ s 0#usize rfl (by simp)
  refine ⟨bytes, h, fun p => ?_⟩
  rw [hv p, zero_val, Nat.add_zero]

/-- Physical slot `p` once the bytes of `data` from `fr` on went into the
empty slots among `[start, start + k)`: held bytes stay. -/
def storedAt (b : byte_stream.ReceiveBuffer N W) (data : List U8) (fr start k p : Nat) : Option U8 :=
  if start ≤ p ∧ p < start + k then
    match slotAt b p with
    | some x => some x
    | none => some (data.getD (fr + (p - start)) 0#u8)
  else slotAt b p

/-- The bytes a store leaves for the run `[start, start + len)`: an empty
slot of the run took the segment's byte, and every other byte stayed. -/
def Stored (b : byte_stream.ReceiveBuffer N W) (data : List U8) (fr start len : Nat) (bytes : Array U8 N) : Prop :=
  (∀ p, start ≤ p → p < start + len → heldAt b.held p = false →
    bytes.val.getD p 0#u8 = data.getD (fr + (p - start)) 0#u8) ∧
  (∀ p, (¬ (start ≤ p ∧ p < start + len) ∨ heldAt b.held p = true) →
    bytes.val.getD p 0#u8 = b.bytes.val.getD p 0#u8)

theorem store_words_loop_spec (b : byte_stream.ReceiveBuffer N W) (hw : N.val = 64 * W.val) (data : Slice U8)
    (fr start len : Usize) (hb : start.val + len.val ≤ N.val) (hd : fr.val + len.val ≤ data.length) :
    ∀ (m : Nat) (s : byte_stream.ReceiveBuffer N W) (k : Usize), len.val - k.val = m → k.val ≤ len.val →
      s.held = b.held → Stored b data.val fr.val start.val k.val s.bytes →
      ∃ bytes, byte_stream.ReceiveBuffer.store_words_loop s data fr start len k =
        ok { s with bytes := bytes } ∧ Stored b data.val fr.val start.val len.val bytes := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro s k hm hle hsh hst
  have hsh' : ∀ p, heldAt s.held p = heldAt b.held p := by intro p; rw [hsh]
  unfold byte_stream.ReceiveBuffer.store_words_loop
  rw [loop]
  by_cases hk : k.val < len.val
  · obtain ⟨a, ha, i, hi, n, hn, bit, hbit, wi, hwi, c⟩ := chunk_steps start len k hk hb
    obtain ⟨hn0, hnk, hnw⟩ := chunk_bounds c hk
    have hat := c.at_eq
    have hdl : data.val.length = data.length := rfl
    have hwl : wi.val < W.val := by rw [c.word_eq]; exact word_lt (by rw [c.at_eq]; omega) hw
    obtain ⟨mask, hmask, hmb⟩ := bits_spec bit n (by rw [c.bit_eq]; omega) (by rw [c.bit_eq]; omega)
    obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec (Usize.add_spec (x := k) (y := n) (by scalar_tac))
    have hheld : ∀ j, j < n.val → heldAt s.held (a.val + j) =
        (UScalar.bv (s.held.val.getD wi.val 0#u64)).getLsbD (bit.val + j) := by
      intro j hj; rw [heldAt_chunk s.held hnw j hj, c.bit_eq, c.word_eq]
    have hheld' : ∀ p, a.val ≤ p → p < a.val + n.val → heldAt s.held p =
        (UScalar.bv (s.held.val.getD wi.val 0#u64)).getLsbD (bit.val + (p - a.val)) := by
      intro p h1 h2
      have := hheld (p - a.val) (by omega)
      rw [show a.val + (p - a.val) = p by omega] at this
      exact this
    /- The bytes after the chunk's write, whichever way it went. -/
    obtain ⟨s1, hs1, bytes, hs1eq, hin, hkeep⟩ : ∃ s1,
        (if s.held.val.getD wi.val 0#u64 &&& mask = 0#u64 then do
          let i3 ← a + n
          let (s0, index_mut_back) ←
            core.array.Array.index_mut (core.ops.index.IndexMutSlice
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) s.bytes
              { start := a, «end» := i3 }
          let i4 ← fr + k
          let i5 ← i4 + n
          let s1 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) data
              { start := i4, «end» := i5 }
          let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s0 s1
          let a1 := index_mut_back s2
          ok { s with bytes := a1 }
        else do
          let i3 ← lift (s.held.val.getD wi.val 0#u64 &&& mask)
          if i3 != mask then do
            let i4 ← fr + k
            let i5 ← s.held.val.getD wi.val 0#u64 >>> bit
            byte_stream.ReceiveBuffer.store_gaps s data i4 a n i5
          else ok s) = ok s1 ∧
        ∃ bytes : Array U8 N, s1 = { s with bytes := bytes } ∧
          (∀ p, a.val ≤ p → p < a.val + n.val → heldAt s.held p = false →
            bytes.val.getD p 0#u8 = data.val.getD (fr.val + k.val + (p - a.val)) 0#u8) ∧
          (∀ p, (¬ (a.val ≤ p ∧ p < a.val + n.val) ∨ heldAt s.held p = true) →
            bytes.val.getD p 0#u8 = s.bytes.val.getD p 0#u8) := by
      split
      · rename_i hz
        have hfree : ∀ p, a.val ≤ p → p < a.val + n.val → heldAt s.held p = false := by
          intro p h1 h2
          have := (eq_zero_iff_bits _).mp hz (bit.val + (p - a.val)) (by rw [c.bit_eq]; omega)
          rw [bv_and, BitVec.getLsbD_and, hmb, ← hheld' p h1 h2] at this
          simpa [show bit.val ≤ bit.val + (p - a.val) ∧ bit.val + (p - a.val) < bit.val + n.val by omega] using this
        obtain ⟨e, he, hev⟩ := ok_of_spec (Usize.add_spec (x := a) (y := n) (by rw [c.at_eq]; scalar_tac))
        obtain ⟨⟨s0, back⟩, hs0, hs0v, hs0l, hback⟩ := ok_of_spec (Array.index_mut_SliceIndexRangeUsizeSlice.step
          s.bytes { start := a, «end» := e } ((UScalar.le_equiv _ _).mpr (by simp only; omega))
          ((UScalar.le_equiv _ _).mpr (by simp only; rw [hev, c.at_eq]; omega)))
        obtain ⟨q, hq, hqv⟩ := ok_of_spec (Usize.add_spec (x := fr) (y := k) (by scalar_tac))
        obtain ⟨q2, hq2, hq2v⟩ := ok_of_spec (Usize.add_spec (x := q) (y := n) (by scalar_tac))
        obtain ⟨s1', hs1', hs1v', hs1l'⟩ := ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
          { start := q, «end» := q2 } data ((UScalar.le_equiv _ _).mpr (show q.val ≤ q2.val by omega))
          (show q2.val ≤ data.length by omega))
        simp only at hs0v hs0l hback hs1v' hs1l'
        obtain ⟨s2, hs2, hs2v⟩ := ok_of_spec (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s0 s1'
          (by rw [hs0l, hs1l']; omega))
        have hs1l'' : s1'.val.length = q2.val - q.val := hs1l'
        refine ⟨_, ?_, back s2, rfl, ?_, ?_⟩
        · simp only [he, bind_ok, hs0, uncurry_apply_pair, hq, hq2]
          rw [show core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) data
            { start := q, «end» := q2 } = core.slice.index.SliceIndexRangeUsizeSlice.index { start := q, «end» := q2 } data
            from rfl, hs1']
          simp only [bind_ok, hs2]
        · intro p h1 h2 _
          rw [hback, hs2v, List.getD_eq_getElem?_getD, List.setSlice!_getElem?_middle _ _ _ _
            ⟨h1, by rw [hs1l'']; omega, by rw [s.bytes.property]; omega⟩, hs1v', List.getElem?_slice _ _ _ _
            ⟨by omega, by omega⟩, ← List.getD_eq_getElem?_getD, hqv]
        · intro p hp
          rcases hp with hp | hp
          · rw [hback, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
            rw [List.setSlice!_getElem?_same _ _ _ _ (by rw [hs2v, hs1l'']; omega)]
          · by_cases hc : a.val ≤ p ∧ p < a.val + n.val
            · rw [hfree p hc.1 hc.2] at hp; cases hp
            · rw [hback, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
              rw [List.setSlice!_getElem?_same _ _ _ _ (by rw [hs2v, hs1l'']; omega)]
      · rename_i hz
        simp only [lift, bind_ok]
        split
        · rename_i hne
          obtain ⟨q, hq, hqv⟩ := ok_of_spec (Usize.add_spec (x := fr) (y := k) (by scalar_tac))
          obtain ⟨t, ht, _, htb⟩ := ok_of_spec (U64.ShiftRight_spec (s.held.val.getD wi.val 0#u64) bit
            (by rw [c.bit_eq]; omega))
          obtain ⟨bytes, hg, hgv⟩ := store_gaps_spec s data q a n t (by rw [c.at_eq]; omega)
            (by rw [hqv]; omega) (by omega)
          refine ⟨_, by simp only [hq, ht, bind_ok, hg], bytes, rfl, ?_, ?_⟩
          · intro p h1 h2 hh
            have hbit' : (UScalar.bv t).getLsbD (p - a.val) = false := by
              rw [htb, BitVec.getLsbD_ushiftRight, ← hheld' p h1 h2]; exact hh
            rw [hgv p, ite_eq_left ⟨h1, h2, hbit'⟩, hqv]
          · intro p hp
            rw [hgv p]
            rcases hp with hp | hp
            · rw [ite_eq_right (fun h => hp ⟨h.1, h.2.1⟩)]
            · by_cases hc : a.val ≤ p ∧ p < a.val + n.val
              · rw [ite_eq_right]
                intro h
                have := h.2.2
                rw [htb, BitVec.getLsbD_ushiftRight, ← hheld' p hc.1 hc.2, hp] at this
                cases this
              · rw [ite_eq_right (fun h => hc ⟨h.1, h.2.1⟩)]
        · rename_i heq
          have heq' : s.held.val.getD wi.val 0#u64 &&& mask = mask :=
            Classical.byContradiction fun h => heq (bne_iff_ne.mpr h)
          have hall : ∀ p, a.val ≤ p → p < a.val + n.val → heldAt s.held p = true := by
            intro p h1 h2
            have := (eq_iff_bits _ _).mp heq' (bit.val + (p - a.val)) (by rw [c.bit_eq]; omega)
            rw [bv_and, BitVec.getLsbD_and, hmb, ← hheld' p h1 h2] at this
            simpa [show bit.val ≤ bit.val + (p - a.val) ∧ bit.val + (p - a.val) < bit.val + n.val by omega] using this
          refine ⟨s, rfl, s.bytes, rfl, ?_, fun p _ => rfl⟩
          intro p h1 h2 hh
          rw [hall p h1 h2] at hh; cases hh
    simp only [lift, bind_ok] at hs1
    have hbody : byte_stream.ReceiveBuffer.store_words_loop.body data fr start len s k =
        ok (ControlFlow.cont (s1, k1)) := by
      simp only [byte_stream.ReceiveBuffer.store_words_loop.body, lt_of_val_lt hk, ↓reduceIte, ha, hi, hn, hbit,
        hmask, hwi, index_ok s.held wi hwl 0#u64, lift, bind_ok, hs1, hk1]
    simp only [hbody, bind_ok]
    have hst1 : Stored b data.val fr.val start.val k1.val bytes := by
      refine ⟨fun p h1 h2 hh => ?_, fun p hp => ?_⟩
      · by_cases hpa : p < a.val
        · rw [hkeep p (Or.inl (by omega))]
          exact hst.1 p h1 (by omega) hh
        · rw [hin p (by omega) (by rw [hk1v] at h2; omega) (by rw [hsh' p]; exact hh)]
          congr 1
          omega
      · rcases hp with hp | hp
        · rw [hkeep p (Or.inl (by rw [hk1v] at hp; omega))]
          exact hst.2 p (Or.inl (by omega))
        · rw [hkeep p (Or.inr (by rw [hsh' p]; exact hp))]
          exact hst.2 p (Or.inr hp)
    obtain ⟨r, hr, rest⟩ := ih (len.val - k1.val) (by omega) s1 k1 rfl (by omega)
      (by rw [hs1eq]; exact hsh) (by rw [hs1eq]; exact hst1)
    unfold byte_stream.ReceiveBuffer.store_words_loop at hr
    rw [hs1eq] at hr ⊢
    exact ⟨r, hr, rest⟩
  · simp only [byte_stream.ReceiveBuffer.store_words_loop.body, not_lt_of_val_le (show len.val ≤ k.val by omega),
      ↓reduceIte, bind_ok]
    have hkl : k.val = len.val := by omega
    rw [hkl] at hst
    exact ⟨s.bytes, rfl, hst⟩

theorem store_words_spec (b : byte_stream.ReceiveBuffer N W) (hw : N.val = 64 * W.val) (data : Slice U8)
    (fr start len : Usize) (hb : start.val + len.val ≤ N.val) (hd : fr.val + len.val ≤ data.length) :
    ∃ bytes, byte_stream.ReceiveBuffer.store_words b data fr start len = ok { b with bytes := bytes } ∧
      Stored b data.val fr.val start.val len.val bytes := by
  unfold byte_stream.ReceiveBuffer.store_words
  exact store_words_loop_spec b hw data fr start len hb hd _ b 0#usize rfl (by simp) rfl
    ⟨fun p _ h2 _ => by rw [zero_val] at h2; omega, fun p _ => rfl⟩

/-- The run's bytes as a store leaves them, then the run's bits set: each
slot of the run holds its old byte if it had one, else the segment's. -/
theorem store_mark (b : byte_stream.ReceiveBuffer N W) (data : List U8) (fr start len : Nat) (bytes : Array U8 N)
    (hst : Stored b data fr start len bytes) (h' : Array U64 W)
    (hh : ∀ p, heldAt h' p = (heldAt b.held p || decide (start ≤ p ∧ p < start + len))) (p : Nat) :
    slotAt { b with bytes := bytes, held := h' } p = storedAt b data fr start len p := by
  unfold slotAt storedAt
  simp only
  rw [hh p]
  by_cases hc : start ≤ p ∧ p < start + len
  · rw [ite_eq_left hc]
    simp only [decide_eq_true hc, Bool.or_true, ↓reduceIte]
    unfold slotAt
    by_cases hb : heldAt b.held p = true
    · rw [ite_eq_left hb, hst.2 p (Or.inr hb)]
    · rw [ite_eq_right hb, hst.1 p hc.1 hc.2 (by simpa using hb)]
  · rw [ite_eq_right hc]
    simp only [decide_eq_false hc, Bool.or_false]
    unfold slotAt
    by_cases hb : heldAt b.held p = true
    · rw [ite_eq_left hb, ite_eq_left hb, hst.2 p (Or.inl hc)]
    · rw [ite_eq_right hb, ite_eq_right hb]

theorem store_run_spec (b : byte_stream.ReceiveBuffer N W) (hw : N.val = 64 * W.val) (data : Slice U8)
    (fr start len : Usize) (hb : start.val + len.val ≤ N.val) (hd : fr.val + len.val ≤ data.length) :
    ∃ r, byte_stream.ReceiveBuffer.store_run b data fr start len = ok r ∧
      r.head = b.head ∧ r.base = b.base ∧ r.right_edge = b.right_edge ∧ r.readable_len = b.readable_len ∧
      ∀ p, p < N.val → slotAt r p = storedAt b data.val fr.val start.val len.val p := by
  unfold byte_stream.ReceiveBuffer.store_run
  split
  · rename_i hpos
    have hl : 0 < len.val := by have := (UScalar.lt_equiv _ _).mp hpos; rw [zero_val] at this; exact this
    obtain ⟨x, hx, hxz⟩ := held_bits_spec b hw start len hl hb
    by_cases hz : x = 0#u64
    · have hfree := hxz.mp hz
      have hdl : data.val.length = data.length := rfl
      obtain ⟨e, he, hev⟩ := ok_of_spec (Usize.add_spec (x := start) (y := len) (by scalar_tac))
      obtain ⟨⟨s0, back⟩, hs0, hs0v, hs0l, hback⟩ := ok_of_spec (Array.index_mut_SliceIndexRangeUsizeSlice.step
        b.bytes { start := start, «end» := e } ((UScalar.le_equiv _ _).mpr (by simp only; omega))
        ((UScalar.le_equiv _ _).mpr (by simp only; omega)))
      obtain ⟨q2, hq2, hq2v⟩ := ok_of_spec (Usize.add_spec (x := fr) (y := len) (by scalar_tac))
      obtain ⟨s1', hs1', hs1v', hs1l'⟩ := ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
        { start := fr, «end» := q2 } data ((UScalar.le_equiv _ _).mpr (show fr.val ≤ q2.val by omega))
        (show q2.val ≤ data.length by omega))
      simp only at hs0v hs0l hback hs1v' hs1l'
      obtain ⟨s2, hs2, hs2v⟩ := ok_of_spec (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s0 s1'
        (by rw [hs0l, hs1l']; omega))
      have hs1l'' : s1'.val.length = q2.val - fr.val := hs1l'
      have hst : Stored b data.val fr.val start.val len.val (back s2) := by
        refine ⟨fun p h1 h2 _ => ?_, fun p hp => ?_⟩
        · rw [hback, hs2v, List.getD_eq_getElem?_getD, List.setSlice!_getElem?_middle _ _ _ _
            ⟨h1, by rw [hs1l'']; omega, by rw [b.bytes.property]; omega⟩, hs1v', List.getElem?_slice _ _ _ _
            ⟨by omega, by omega⟩, ← List.getD_eq_getElem?_getD]
        · rcases hp with hp | hp
          · rw [hback, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
            rw [List.setSlice!_getElem?_same _ _ _ _ (by rw [hs2v, hs1l'']; omega)]
          · by_cases hc : start.val ≤ p ∧ p < start.val + len.val
            · rw [hfree p hc.1 hc.2] at hp; cases hp
            · rw [hback, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
              rw [List.setSlice!_getElem?_same _ _ _ _ (by rw [hs2v, hs1l'']; omega)]
      obtain ⟨h', hmark, hh'⟩ := mark_spec { b with bytes := back s2 } hw start len hl hb
      refine ⟨{ b with bytes := back s2, held := h' }, ?_, rfl, rfl, rfl, rfl,
        fun p _ => store_mark b data.val fr.val start.val len.val (back s2) hst h' hh' p⟩
      simp only [hx, bind_ok, hz, ↓reduceIte, he, hs0, uncurry_apply_pair, hq2]
      rw [show core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) data
        { start := fr, «end» := q2 } = core.slice.index.SliceIndexRangeUsizeSlice.index { start := fr, «end» := q2 } data
        from rfl, hs1']
      simp only [bind_ok, hs2, hmark]
    · obtain ⟨bytes, hsw, hst⟩ := store_words_spec b hw data fr start len hb hd
      obtain ⟨h', hmark, hh'⟩ := mark_spec { b with bytes := bytes } hw start len hl hb
      refine ⟨{ b with bytes := bytes, held := h' }, ?_, rfl, rfl, rfl, rfl,
        fun p _ => store_mark b data.val fr.val start.val len.val bytes hst h' hh' p⟩
      simp only [hx, bind_ok, hz, ↓reduceIte, hsw, hmark]
  · rename_i h0
    have hl : len.val = 0 := by
      have : ¬ (0#usize).val < len.val := fun h => h0 (lt_of_val_lt h)
      rw [zero_val] at this; omega
    exact ⟨b, rfl, rfl, rfl, rfl, rfl, fun p _ => by unfold storedAt; rw [ite_eq_right (by omega)]⟩

/-- Slot `j` after `count` bytes of `data` from `skip` were put in the slots
from `first` on: held bytes stay, empty slots in range take the segment's. -/
def stored (b : byte_stream.ReceiveBuffer N W) (data : List U8) (skip first count j : Nat) : Option UInt8 :=
  if first ≤ j ∧ j < first + count then
    match cell b j with
    | some x => some x
    | none => some (conv (data.getD (skip + (j - first)) 0#u8))
  else cell b j

theorem stored_match (o : Option U8) (x : U8) :
    (match o with | some y => some y | none => some x).map conv =
      match o.map conv with | some y => some y | none => some (conv x) := by
  cases o <;> rfl

theorem store_spec (b : byte_stream.ReceiveBuffer N W) (hv : Valid b) (data : Slice U8)
    (skip first count : Usize) (hb : first.val + count.val ≤ N.val) (hd : skip.val + count.val ≤ data.length) :
    ∃ r, byte_stream.ReceiveBuffer.store b data skip first count = ok r ∧
      r.head = b.head ∧ r.base = b.base ∧ r.right_edge = b.right_edge ∧ r.readable_len = b.readable_len ∧
      ∀ j, j < N.val → cell r j = stored b data.val skip.val first.val count.val j := by
  unfold byte_stream.ReceiveBuffer.store
  obtain ⟨start, hs, hsv⟩ := slot_spec b (head_le b hv) first
  have hsl : start.val ≤ N.val := by
    have := head_le b hv; rw [hsv]; unfold pos; split <;> omega
  obtain ⟨room, hr, hrv, _⟩ := ok_of_spec (Usize.sub_spec (x := N) (y := start) (by omega))
  have hpos : ∀ i, i < count.val → pos N.val b.head.val (first.val + i) =
      if i < room.val then start.val + i else i - room.val := by
    intro i hi
    rw [ReceiveBufferFacts.pos_wrap hv.head (by omega), ← hsv, ← hrv]
  /- A slot outside the segment's range is no slot of the segment. -/
  have hout : ∀ j, j < N.val → ¬ (first.val ≤ j ∧ j < first.val + count.val) →
      ∀ i, i < count.val → pos N.val b.head.val j ≠ pos N.val b.head.val (first.val + i) := by
    intro j hj hn i hi h
    exact hn (by have := ReceiveBufferFacts.pos_inj hj (by omega) h; omega)
  simp only [hs, hr, bind_ok]
  split
  · rename_i hle
    have hcr : count.val ≤ room.val := (UScalar.le_equiv _ _).mp hle
    obtain ⟨r, hrun, h1, h2, h3, h4, hslots⟩ := store_run_spec b hv.words data skip start count (by omega) hd
    refine ⟨r, hrun, h1, h2, h3, h4, fun j hj => ?_⟩
    rw [cell_eq, h1, hslots _ (ReceiveBufferFacts.pos_lt hj)]
    unfold stored storedAt
    by_cases hin : first.val ≤ j ∧ j < first.val + count.val
    · have hp := hpos (j - first.val) (by omega)
      rw [show first.val + (j - first.val) = j by omega, ite_eq_left (by omega)] at hp
      rw [ite_eq_left hin, hp, ite_eq_left (by omega), cell_eq, hp, stored_match,
        show start.val + (j - first.val) - start.val = j - first.val by omega]
    · rw [ite_eq_right hin, cell_eq, ite_eq_right]
      rintro ⟨h1, h2⟩
      apply hout j hj hin (pos N.val b.head.val j - start.val) (by omega)
      rw [hpos _ (by omega), ite_eq_left (by omega)]
      omega
  · rename_i hle
    have hcr : room.val < count.val := by
      have : ¬ count.val ≤ room.val := fun h2 => hle ((UScalar.le_equiv _ _).mpr h2)
      omega
    obtain ⟨s1, hrun1, h1, h2, h3, h4, hslots1⟩ := store_run_spec b hv.words data skip start room (by omega)
      (by omega)
    obtain ⟨q, hq, hqv⟩ := ok_of_spec (Usize.add_spec (x := skip) (y := room) (by scalar_tac))
    obtain ⟨d, hdd, hdv, _⟩ := ok_of_spec (Usize.sub_spec (x := count) (y := room) (by omega))
    obtain ⟨r, hrun2, h1', h2', h3', h4', hslots2⟩ := store_run_spec s1 hv.words data q 0#usize d
      (by simp only [zero_val]; omega) (by omega)
    refine ⟨r, by simp only [hrun1, hq, hdd, bind_ok, hrun2], by rw [h1', h1], by rw [h2', h2], by rw [h3', h3],
      by rw [h4', h4], fun j hj => ?_⟩
    rw [cell_eq, h1', h1, hslots2 _ (ReceiveBufferFacts.pos_lt hj)]
    unfold stored
    have hz0 : (0#usize).val = 0 := zero_val
    by_cases hin : first.val ≤ j ∧ j < first.val + count.val
    · rw [ite_eq_left hin, cell_eq]
      have hp := hpos (j - first.val) (by omega)
      rw [show first.val + (j - first.val) = j by omega] at hp
      by_cases hir : j - first.val < room.val
      · rw [ite_eq_left hir] at hp
        unfold storedAt
        rw [hp, ite_eq_right (by omega), hslots1 _ (by omega)]
        unfold storedAt
        rw [ite_eq_left (by omega), stored_match, show start.val + (j - first.val) - start.val = j - first.val by omega]
      · rw [ite_eq_right hir] at hp
        unfold storedAt
        rw [hp, ite_eq_left (by omega), hslots1 _ (by omega)]
        unfold storedAt
        rw [ite_eq_right (by omega), stored_match, show q.val + (j - first.val - room.val - (0#usize).val) = skip.val + (j - first.val)
          by omega]
    · rw [ite_eq_right hin, cell_eq]
      unfold storedAt
      rw [ite_eq_right, hslots1 _ (ReceiveBufferFacts.pos_lt hj)]
      · unfold storedAt
        rw [ite_eq_right]
        rintro ⟨g1, g2⟩
        apply hout j hj hin (pos N.val b.head.val j - start.val) (by omega)
        rw [hpos _ (by omega), ite_eq_left (by omega)]
        omega
      · intro g
        apply hout j hj hin (room.val + pos N.val b.head.val j) (by omega)
        rw [hpos _ (by omega), ite_eq_right (by omega)]
        omega

/-! ## Moving the frontier -/

/-- `cell` reads only the bytes, the held flags and the head. -/
theorem cell_ready (b : byte_stream.ReceiveBuffer N W) (r : Usize) (j : Nat) :
    cell { b with readable_len := r } j = cell b j := rfl

theorem view_ready (b : byte_stream.ReceiveBuffer N W) (r : Usize) :
    view { b with readable_len := r } = view b := rfl

theorem advance_loop_spec (b : byte_stream.ReceiveBuffer N W) (hw : N.val = 64 * W.val) (hh : b.head.val ≤ N.val) :
    ∀ (m : Nat) (r : Usize), N.val - r.val = m → r.val ≤ N.val → (∀ j, j < r.val → ∃ x, cell b j = some x) →
      ∃ e : Usize, byte_stream.ReceiveBuffer.advance_loop { b with readable_len := r } =
        ok (b.bytes, b.held, b.head, b.base, b.right_edge, e) ∧
        e.val = (ByteStream.ReceiveBuffer.leadingRun (view b).slots).length := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro r hm hle hsome
  unfold byte_stream.ReceiveBuffer.advance_loop
  rw [loop]
  have hlen : (view b).slots.length = N.val := by rw [← ByteStream.ReceiveBuffer.capacity, view_capacity]
  by_cases hlt : r.val < N.val
  · obtain ⟨at', hat, hatv⟩ := slot_spec { b with readable_len := r } hh r
    have hatl : at'.val < N.val := by rw [hatv]; exact ReceiveBufferFacts.pos_lt hlt
    obtain ⟨i, hi, hiv, _⟩ := ok_of_spec (Usize.sub_spec (x := N) (y := r) (by omega))
    obtain ⟨n, hn, hnv⟩ := chunk_spec at' i
    obtain ⟨wi, hwi, hwv⟩ := ok_of_spec (Usize.div_spec at' (y := byte_stream.WORD_BITS) (by rw [word_bits_val]; omega))
    obtain ⟨bit, hbit, hbv⟩ := ok_of_spec (Usize.rem_spec at' (y := byte_stream.WORD_BITS) (by rw [word_bits_val]; omega))
    rw [word_bits_val] at hwv hbv
    have hwl : wi.val < W.val := by rw [hwv]; exact word_lt hatl hw
    have hnw : at'.val % 64 + n.val ≤ 64 := by have : at'.val % 64 < 64 := Nat.mod_lt _ (by omega); omega
    have hn0 : 0 < n.val := by have : at'.val % 64 < 64 := Nat.mod_lt _ (by omega); omega
    have hnN : n.val ≤ N.val - r.val := by omega
    have hatn : at'.val + n.val ≤ N.val := by omega
    obtain ⟨x4, hx4, _, hx4b⟩ := ok_of_spec (U64.ShiftRight_spec (b.held.val.getD wi.val 0#u64) bit (by omega))
    /- Slots after the frontier, from `at'` on, before the end of the ring. -/
    have hposj : ∀ j, at'.val + j < N.val → pos N.val b.head.val (r.val + j) = at'.val + j := by
      intro j hj
      rw [ReceiveBufferFacts.pos_add (by rw [← hatv]; exact hj)]; rw [← hatv]
    /- Whole held words from `at'` on, when its word is held from `at'` to its end. -/
    obtain ⟨whole, hwhole, hwle, hwcell⟩ : ∃ whole : Usize,
        (if x4 = core.num.U64.MAX then
          (if n = byte_stream.WORD_BITS then
            byte_stream.ReceiveBuffer.full_run { b with readable_len := r } at' i
          else ok 0#usize)
        else ok 0#usize) = ok whole ∧
        whole.val ≤ N.val - r.val ∧ ∀ j, j < whole.val → ∃ x, cell b (r.val + j) = some x := by
      split
      · split
        · rename_i hn64
          have hn64' : n.val = 64 := by rw [hn64, word_bits_val]
          have hal : at'.val % 64 = 0 := by omega
          obtain ⟨c, hc, hcl, hcN, hcf⟩ := full_run_spec { b with readable_len := r } hw at' i hatl hal
          refine ⟨c, hc, by omega, fun j hj => ?_⟩
          have hheld : heldAt b.held (at'.val + j) = true := hcf _ (by omega) (by omega)
          unfold cell
          rw [hposj j (by omega), ite_eq_left hheld]
          exact ⟨_, rfl⟩
        · exact ⟨0#usize, rfl, by simp, fun j hj => by simp at hj⟩
      · exact ⟨0#usize, rfl, by simp, fun j hj => by simp at hj⟩
    by_cases hwp : 0 < whole.val
    · obtain ⟨r1, hr1, hr1v⟩ := ok_of_spec (Usize.add_spec (x := r) (y := whole) (by scalar_tac))
      have hbody : byte_stream.ReceiveBuffer.advance_loop.body { b with readable_len := r } =
          ok (ControlFlow.cont { b with readable_len := r1 }) := by
        simp only [byte_stream.ReceiveBuffer.advance_loop.body, lt_of_val_lt hlt, ↓reduceIte, hat, hi, hn, hwi,
          index_ok b.held wi hwl 0#u64, hbit, hx4, hwhole, bind_ok,
          show whole > 0#usize from lt_of_val_lt (by rw [zero_val]; exact hwp), hr1]
      simp only [hbody, bind_ok]
      obtain ⟨e, he, hev⟩ := ih (N.val - r1.val) (by omega) r1 rfl (by omega) (fun j hj => by
        by_cases hjr : j < r.val
        · exact hsome j hjr
        · have := hwcell (j - r.val) (by omega)
          rwa [show r.val + (j - r.val) = j by omega] at this)
      unfold byte_stream.ReceiveBuffer.advance_loop at he
      exact ⟨e, he, hev⟩
    · have hw0 : ¬ whole > 0#usize := fun h => hwp (by
        have := (UScalar.lt_equiv _ _).mp h; rw [zero_val] at this; exact this)
      obtain ⟨ones, hones, hle', hset, hclear⟩ := low_ones_spec x4 n (by omega)
      obtain ⟨r1, hr1, hr1v⟩ := ok_of_spec (Usize.add_spec (x := r) (y := ones) (by scalar_tac))
      /- The run's slots are the chunk's. -/
      have hcell : ∀ j, j < n.val → cell b (r.val + j) =
          if (UScalar.bv x4).getLsbD j then
            some (conv (b.bytes.val.getD (at'.val + j) 0#u8)) else none := by
        intro j hj
        have hp : pos N.val b.head.val (r.val + j) = at'.val + j := by
          rw [ReceiveBufferFacts.pos_add (by rw [← hatv]; omega)]; rw [← hatv]
        unfold cell
        rw [hp, hx4b, BitVec.getLsbD_ushiftRight, heldAt_chunk b.held hnw j hj, hwv, hbv]
      have hsome' : ∀ j, j < r1.val → ∃ x, cell b j = some x := by
        intro j hj
        by_cases hjr : j < r.val
        · exact hsome j hjr
        · have := hcell (j - r.val) (by omega)
          rw [show r.val + (j - r.val) = j by omega, ite_eq_left (hset _ (by omega))] at this
          exact ⟨_, this⟩
      by_cases hon : ones.val < n.val
      · have hbody : byte_stream.ReceiveBuffer.advance_loop.body { b with readable_len := r } =
            ok (ControlFlow.done (b.bytes, b.held, b.head, b.base, b.right_edge, r1)) := by
          simp only [byte_stream.ReceiveBuffer.advance_loop.body, lt_of_val_lt hlt, ↓reduceIte, hat, hi, hn, hwi,
            index_ok b.held wi hwl 0#u64, hbit, hx4, hwhole, hw0, hones, hr1, bind_ok, lt_of_val_lt hon]
        simp only [hbody, bind_ok]
        refine ⟨r1, rfl, ?_⟩
        symm
        apply ReceiveBufferFacts.leadingRun_length_eq
        · rw [hlen]; omega
        · intro j hj
          obtain ⟨x, hx⟩ := hsome' j hj
          exact ⟨x, by rw [view_slot, ite_eq_left (by omega), hx]⟩
        · intro _
          have := hcell ones.val hon
          rw [ite_eq_right (by simp [hclear hon])] at this
          rw [view_slot, ite_eq_left (by omega), hr1v, this]
      · have hon' : ones.val = n.val := by omega
        have hbody : byte_stream.ReceiveBuffer.advance_loop.body { b with readable_len := r } =
            ok (ControlFlow.cont { b with readable_len := r1 }) := by
          simp only [byte_stream.ReceiveBuffer.advance_loop.body, lt_of_val_lt hlt, ↓reduceIte, hat, hi, hn, hwi,
            index_ok b.held wi hwl 0#u64, hbit, hx4, hwhole, hw0, hones, hr1, bind_ok,
            show ¬ ones < n from not_lt_of_val_le (by omega)]
        simp only [hbody, bind_ok]
        obtain ⟨e, he, hev⟩ := ih (N.val - r1.val) (by omega) r1 rfl (by omega) hsome'
        unfold byte_stream.ReceiveBuffer.advance_loop at he
        exact ⟨e, he, hev⟩
  · have hrN : r.val = N.val := by omega
    simp only [byte_stream.ReceiveBuffer.advance_loop.body, not_lt_of_val_le (show N.val ≤ r.val by omega), ↓reduceIte,
      bind_ok]
    refine ⟨r, rfl, ?_⟩
    symm
    apply ReceiveBufferFacts.leadingRun_length_eq
    · rw [hlen]; omega
    · intro j hj
      obtain ⟨x, hx⟩ := hsome j hj
      exact ⟨x, by rw [view_slot, ite_eq_left (by omega), hx]⟩
    · intro h; rw [hlen] at h; omega

theorem advance_spec (b : byte_stream.ReceiveBuffer N W) (hw : N.val = 64 * W.val) (hh : b.head.val ≤ N.val)
    (hr : b.readable_len.val ≤ N.val) (hsome : ∀ j, j < b.readable_len.val → ∃ x, cell b j = some x) :
    ∃ e : Usize, byte_stream.ReceiveBuffer.advance b = ok { b with readable_len := e } ∧
      e.val = (view b).readableLength := by
  obtain ⟨e, he, hev⟩ := advance_loop_spec b hw hh _ b.readable_len rfl hr hsome
  refine ⟨e, ?_, hev⟩
  unfold byte_stream.ReceiveBuffer.advance
  have hb : ({ b with readable_len := b.readable_len } : byte_stream.ReceiveBuffer N W) = b := rfl
  rw [hb] at he
  simp only [he, bind_ok]
  rfl

/-! ## Freeing slots -/

theorem release_run_spec (s : byte_stream.ReceiveBuffer N W) (hw : N.val = 64 * W.val) (start len : Usize)
    (hb : start.val + len.val ≤ N.val) :
    ∃ h', byte_stream.ReceiveBuffer.release_run s start len = ok { s with held := h' } ∧
      ∀ p, heldAt h' p = (heldAt s.held p && !decide (start.val ≤ p ∧ p < start.val + len.val)) := by
  unfold byte_stream.ReceiveBuffer.release_run
  split
  · rename_i hpos
    have hl : 0 < len.val := by have := (UScalar.lt_equiv _ _).mp hpos; rw [zero_val] at this; exact this
    obtain ⟨e, he, first, hf, i, hi, last, hla, lo, hlo, ⟨hsE, hsF, hsL, hsO⟩⟩ := span_steps start len hl hb
    have hfl : first.val ≤ last.val := by omega
    have hlW : last.val < W.val := by omega
    have hfW : first.val < W.val := by omega
    have hlo64 : lo.val < 64 := by omega
    simp only [he, hf, hi, hla, hlo, bind_ok]
    split
    · rename_i heq
      have hsame : first.val = last.val := by rw [heq]
      obtain ⟨m, hm, hmb⟩ := bits_spec lo len hlo64
        (by omega)
      refine ⟨s.held.set first (s.held.val.getD first.val 0#u64 &&& ~~~m),
        by simp only [hm, index_ok s.held first hfW 0#u64, lift, bind_ok, update_ok s.held first hfW],
        fun p => ?_⟩
      exact heldAt_andnot s.held first hfW (a := start.val) (n := len.val) hsF
        (by omega) m (by intro i; rw [hmb, hsO]) p
    · rename_i hne
      have hlt : first.val < last.val := by
        have : first.val ≠ last.val := fun h => hne (UScalar.eq_of_val_eq h)
        omega
      obtain ⟨r1, hr1, hr1v, _⟩ := ok_of_spec (Usize.sub_spec (x := byte_stream.WORD_BITS) (y := lo)
        (by rw [word_bits_val]; omega))
      rw [word_bits_val] at hr1v
      obtain ⟨m1, hm1, hm1b⟩ := bits_spec lo r1 hlo64 (by omega)
      obtain ⟨f1, hf1, hf1v⟩ := ok_of_spec (Usize.add_spec (x := first) (y := 1#usize) (by scalar_tac))
      rw [one_val] at hf1v
      obtain ⟨h1, hh1⟩ : ∃ h1, h1 = s.held.set first (s.held.val.getD first.val 0#u64 &&& ~~~m1) := ⟨_, rfl⟩
      obtain ⟨⟨sl, back⟩, hsl, hslv, hsll, hback⟩ := ok_of_spec (Array.index_mut_SliceIndexRangeUsizeSlice.step
        h1 { start := f1, «end» := last } ((UScalar.le_equiv _ _).mpr (by simp only; omega))
        ((UScalar.le_equiv _ _).mpr (by simp only; omega)))
      simp only at hslv hsll hback
      obtain ⟨sl2, hsl2, hsl2l, hsl2v⟩ := ok_of_spec (core.slice.Slice.fill.spec core.clone.CloneU64 sl
        0#u64 (by simp))
      obtain ⟨t, ht, htv⟩ := ok_of_spec (Usize.mul_spec (x := last) (y := byte_stream.WORD_BITS)
        (by rw [word_bits_val]; have : N.val ≤ Usize.max := by scalar_tac
            omega))
      rw [word_bits_val] at htv
      obtain ⟨u, hu, huv, _⟩ := ok_of_spec (Usize.sub_spec (x := e) (y := t)
        (by omega))
      obtain ⟨m3, hm3, hm3b⟩ := bits_spec 0#usize u (by simp)
        (by simp only [zero_val]; omega)
      refine ⟨(back sl2).set last ((back sl2).val.getD last.val 0#u64 &&& ~~~m3), ?_, fun p => ?_⟩
      · simp only [hr1, hm1, index_ok s.held first hfW 0#u64, lift, bind_ok, update_ok s.held first hfW, ← hh1, hf1,
          hsl, uncurry_apply_pair, hsl2, ht, hu, hm3, index_ok (back sl2) last hlW 0#u64,
          update_ok (back sl2) last hlW]
      · have hl1 : sl.length = last.val - f1.val := hsll
        rw [heldAt_andnot (back sl2) last hlW (a := t.val) (n := u.val) (by rw [htv]; omega)
          (by omega) m3
          (by intro i; rw [hm3b, zero_val, show t.val % 64 = 0 by rw [htv]; omega]) p]
        rw [heldAt_fill h1 (back sl2) f1.val sl.length 0#u64 (by omega) (by rw [hback, hsl2v]) p]
        rw [hh1, heldAt_andnot s.held first hfW (a := start.val) (n := r1.val) hsF
          (by omega) m1 (by intro i; rw [hm1b, hsO]) p]
        by_cases hmid : f1.val ≤ p / 64 ∧ p / 64 < f1.val + sl.length
        · rw [ite_eq_left hmid, zero_bits]
          have hin : start.val ≤ p ∧ p < start.val + len.val := by
            omega
          simp [hin]
        · rw [ite_eq_right hmid, Bool.and_assoc]
          congr 1
          rw [Bool.eq_iff_iff]
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
          rw [hl1] at hmid
          constructor
          · intro h; omega
          · intro h; omega
  · rename_i h0
    have hl : len.val = 0 := by
      have : ¬ (0#usize).val < len.val := fun h => h0 (lt_of_val_lt h)
      rw [zero_val] at this; omega
    refine ⟨s.held, rfl, fun p => ?_⟩
    simp [show ¬ (start.val ≤ p ∧ p < start.val + len.val) by omega]
/-! ## Inserting a segment -/

/-- The code's segment argument, the offset and the bytes, as the spec's. -/
def segment (offset : U64) (data : Slice U8) : ByteStream.OffsetData UInt8 := ⟨offset.val, data.val.map conv⟩

/-- The code's choices as the spec's. -/
def choice (c : byte_stream.Choice) : ByteStream.ReceiveBuffer.Choice :=
  ⟨match c.conflict with
    | .KeepFirst => .keepFirst
    | .Refuse => .refuse,
   match c.overflow with
    | .Trim => .trim
    | .Refuse => .refuse⟩

/-- The code's refusal as the spec's. -/
def refusal : byte_stream.Refusal → ByteStream.ReceiveBuffer.Refusal
  | .Overflow => .overflow
  | .Conflict => .conflict

/-- The refusal the code returned, if any. -/
def outcome : core.result.Result Unit byte_stream.Refusal → Option byte_stream.Refusal
  | .Ok _ => none
  | .Err e => some e

theorem rb_ext {x y : ByteStream.ReceiveBuffer UInt8} (hb : x.base = y.base) (hs : x.slots = y.slots) : x = y := by
  cases x; cases y; simp_all

theorem segment_length (offset : U64) (data : Slice U8) : (segment offset data).data.length = data.length := by
  simp [segment]

/-- Slot `j` after the store is the spec's: held bytes stay, empty slots take
the segment's byte. -/
theorem stored_eq (b : byte_stream.ReceiveBuffer N W) (offset : U64) (data : Slice U8) (s f k : Usize)
    (ho : (s.val, f.val, k.val) = overlapOf b.base.val N.val offset.val data.length) (j : Nat) (hj : j < N.val) :
    stored b data.val s.val f.val k.val j =
      match cell b j with
      | some x => some x
      | none => (segment offset data).get (b.base.val + j) := by
  have hbd := ReceiveBufferFacts.overlapOf_bounds b.base.val N.val offset.val data.length
  rw [← ho] at hbd
  simp only at hbd
  have hg := ReceiveBufferFacts.get_overlapOf (segment offset data) b.base.val N.val j hj
  rw [segment_length, show (segment offset data).offset = offset.val from rfl, ← ho] at hg
  simp only at hg
  unfold stored
  rw [hg]
  by_cases hin : f.val ≤ j ∧ j < f.val + k.val
  · rw [ite_eq_left hin, ite_eq_left hin]
    have hlt : s.val + (j - f.val) < data.length := by omega
    have hd : (segment offset data).data[s.val + (j - f.val)]? = some (conv (data.val.getD (s.val + (j - f.val)) 0#u8)) := by
      simp only [segment, List.getElem?_map, getD_eq _ _ _ hlt, List.getElem?_eq_getElem hlt, Option.map_some]
    rw [hd]
  · rw [ite_eq_right hin, ite_eq_right hin]
    cases cell b j <;> rfl

/-- Storing and moving the frontier is the spec's `store`. -/
theorem commit_spec (b : byte_stream.ReceiveBuffer N W) (hv : Valid b) (offset : U64) (data : Slice U8) (s f k : Usize)
    (ho : (s.val, f.val, k.val) = overlapOf b.base.val N.val offset.val data.length) :
    ∃ b1 b2, byte_stream.ReceiveBuffer.store b data s f k = ok b1 ∧ byte_stream.ReceiveBuffer.advance b1 = ok b2 ∧
      Valid b2 ∧ view b2 = (view b).store (segment offset data) := by
  have hbd := ReceiveBufferFacts.overlapOf_bounds b.base.val N.val offset.val data.length
  rw [← ho] at hbd
  simp only at hbd
  obtain ⟨b1, hst, hhead, hbase, hedge, hready, hcells⟩ := store_spec b hv data s f k hbd.1 hbd.2
  have hview1 : view b1 = (view b).store (segment offset data) := by
    apply rb_ext (by simp only [view_base, hbase]; rfl)
    apply List.ext_getElem?
    intro j
    rw [view_slot, ByteStream.ReceiveBuffer.slots_store, view_slot]
    by_cases hj : j < N.val
    · rw [ite_eq_left hj, ite_eq_left hj, Option.map_some, hcells j hj, stored_eq b offset data s f k ho j hj]
      cases cell b j <;> rfl
    · rw [ite_eq_right hj, ite_eq_right hj]
      rfl
  have hsome : ∀ j, j < b1.readable_len.val → ∃ x, cell b1 j = some x := by
    intro j hj
    rw [hready] at hj
    have hjN : j < N.val := by have := ready_le b hv; omega
    obtain ⟨x, hx⟩ := cell_of_lt_ready b hv j hj
    refine ⟨x, ?_⟩
    rw [hcells j hjN]
    unfold stored
    split
    · rw [hx]
    · exact hx
  obtain ⟨e, had, hev⟩ := advance_spec b1 hv.words (by rw [hhead]; exact head_le b hv)
    (by rw [hready]; exact ready_le b hv) hsome
  refine ⟨b1, _, hst, had, ⟨hv.words, ?_, ?_, ?_⟩, by rw [view_ready, hview1]⟩
  · show HeadOk N.val b1.head.val
    rw [hhead]; exact hv.head
  · show b1.right_edge.val = b1.base.val + N.val
    rw [hedge, hbase]; exact hv.edge
  · show e.val = (view { b1 with readable_len := e }).readableLength
    rw [view_ready]; exact hev

open Classical in
/-- The code's conflict question is the spec's `Conflicts`. -/
theorem conflicts_iff_differs (b : byte_stream.ReceiveBuffer N W) (offset : U64) (data : Slice U8) (s f k : Usize)
    (ho : (s.val, f.val, k.val) = overlapOf b.base.val N.val offset.val data.length) :
    (view b).Conflicts (segment offset data) ↔ ∃ i, i < k.val ∧ Differs b data.val s.val f.val i := by
  have hbd := ReceiveBufferFacts.overlapOf_bounds b.base.val N.val offset.val data.length
  rw [← ho] at hbd
  simp only at hbd
  rw [ReceiveBufferFacts.conflicts_iff_slots, view_base]
  constructor
  · rintro ⟨j, x, y, hjs, hjg, hne⟩
    rw [view_slot] at hjs
    split at hjs
    · rename_i hj
      simp only [Option.some.injEq] at hjs
      have hg := ReceiveBufferFacts.get_overlapOf (segment offset data) b.base.val N.val j hj
      rw [segment_length, show (segment offset data).offset = offset.val from rfl, ← ho] at hg
      simp only at hg
      rw [hg] at hjg
      split at hjg
      · rename_i hin
        have hlt : s.val + (j - f.val) < data.length := by omega
        simp only [segment, List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some,
          Option.some.injEq] at hjg
        refine ⟨j - f.val, by omega, x, by rw [show f.val + (j - f.val) = j by omega, hjs], ?_⟩
        rw [getD_eq _ _ _ hlt, hjg]
        exact hne
      · cases hjg
    · cases hjs
  · rintro ⟨i, hi, x, hx, hne⟩
    have hj : f.val + i < N.val := by omega
    have hlt : s.val + i < data.length := by omega
    refine ⟨f.val + i, x, conv (data.val.getD (s.val + i) 0#u8), ?_, ?_, hne⟩
    · rw [view_slot, ite_eq_left hj, hx]
    · have hg := ReceiveBufferFacts.get_overlapOf (segment offset data) b.base.val N.val (f.val + i) hj
      rw [segment_length, show (segment offset data).offset = offset.val from rfl, ← ho] at hg
      simp only at hg
      rw [hg, ite_eq_left (by omega), show f.val + i - f.val = i by omega]
      simp only [segment, List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some, getD_eq _ _ _ hlt]

theorem overflows_iff_view (b : byte_stream.ReceiveBuffer N W) (offset : U64) (data : Slice U8) :
    (view b).Overflows (segment offset data) ↔
      data.length ≠ 0 ∧ b.base.val + N.val < offset.val + data.length := by
  rw [ReceiveBufferFacts.overflows_iff_length, segment_length, view_capacity, view_base]
  rfl

theorem insert_spec (b : byte_stream.ReceiveBuffer N W) (hv : Valid b) (c : byte_stream.Choice) (offset : U64)
    (data : Slice U8) :
    ∃ r b', byte_stream.ReceiveBuffer.insert b c offset data = ok (r, b') ∧ Valid b' ∧
      match (view b).insert (choice c) (segment offset data) with
      | .ok v => outcome r = none ∧ view b' = v
      | .error e => (outcome r).map refusal = some e ∧ view b' = view b := by
  have hlenv : (UScalar.cast .U64 (Slice.len data)).val = data.length := by rw [wide, Slice.len_val]
  obtain ⟨s, f, k, ho, hov⟩ := overlap_spec b hv offset (UScalar.cast .U64 (Slice.len data))
    (by rw [hlenv]; exact data.property)
  rw [hlenv] at hov
  have hbd := ReceiveBufferFacts.overlapOf_bounds b.base.val N.val offset.val data.length
  rw [← hov] at hbd
  simp only at hbd
  obtain ⟨b1, b2, hst, had, hv2, hview2⟩ := commit_spec b hv offset data s f k hov
  have hconf := conflicts_spec b hv data s f k hbd.1 hbd.2
  have hover := overflows_spec b hv offset (UScalar.cast .U64 (Slice.len data))
  rw [hlenv] at hover
  have hciff := conflicts_iff_differs b offset data s f k hov
  have hoiff := overflows_iff_view b offset data
  unfold byte_stream.ReceiveBuffer.insert ByteStream.ReceiveBuffer.insert
  simp only [lift, bind_ok]
  obtain ⟨cc, co⟩ := c
  cases co <;> cases cc
  · -- trim, keepFirst
    simp only [ho, bind_ok, choice]
    simp only [uncurry_apply_pair]
    simp only [hst, had, bind_ok]
    refine ⟨_, _, rfl, hv2, ?_⟩
    simp only [reduceCtorEq, false_and, ↓reduceIte]
    exact ⟨rfl, hview2⟩
  · -- trim, refuse
    simp only [ho, bind_ok, choice]
    simp only [uncurry_apply_pair]
    simp only [hconf, bind_ok]
    by_cases hC : ∃ i, i < k.val ∧ Differs b data.val s.val f.val i
    · simp only [hC, decide_true, ↓reduceIte]
      refine ⟨_, _, rfl, hv, ?_⟩
      simp only [reduceCtorEq, false_and, ↓reduceIte, true_and, hciff.mpr hC]
      simp [outcome, refusal]
    · simp only [hC, decide_false, Bool.false_eq_true, ↓reduceIte, hst, had, bind_ok]
      refine ⟨_, _, rfl, hv2, ?_⟩
      simp only [reduceCtorEq, false_and, ↓reduceIte, true_and, show ¬ (view b).Conflicts (segment offset data)
        from fun h => hC (hciff.mp h)]
      exact ⟨rfl, hview2⟩
  · -- refuse, keepFirst
    simp only [hover, bind_ok, choice]
    by_cases hO : data.length ≠ 0 ∧ b.base.val + N.val < offset.val + data.length
    · simp only [decide_eq_true hO, ↓reduceIte]
      refine ⟨_, _, rfl, hv, ?_⟩
      simp only [true_and, hoiff.mpr hO, ↓reduceIte]
      simp [outcome, refusal]
    · simp only [decide_eq_false hO, Bool.false_eq_true, ↓reduceIte, ho, bind_ok]
      simp only [uncurry_apply_pair]
      simp only [hst, had, bind_ok]
      refine ⟨_, _, rfl, hv2, ?_⟩
      simp only [true_and, show ¬ (view b).Overflows (segment offset data) from fun h => hO (hoiff.mp h),
        ↓reduceIte, reduceCtorEq, false_and]
      exact ⟨rfl, hview2⟩
  · -- refuse, refuse
    simp only [hover, bind_ok, choice]
    by_cases hO : data.length ≠ 0 ∧ b.base.val + N.val < offset.val + data.length
    · simp only [decide_eq_true hO, ↓reduceIte]
      refine ⟨_, _, rfl, hv, ?_⟩
      simp only [true_and, hoiff.mpr hO, ↓reduceIte]
      simp [outcome, refusal]
    · simp only [decide_eq_false hO, Bool.false_eq_true, ↓reduceIte, ho, bind_ok]
      simp only [uncurry_apply_pair]
      simp only [hconf, bind_ok]
      have hnO : ¬ (view b).Overflows (segment offset data) := fun h => hO (hoiff.mp h)
      by_cases hC : ∃ i, i < k.val ∧ Differs b data.val s.val f.val i
      · simp only [hC, decide_true, ↓reduceIte]
        refine ⟨_, _, rfl, hv, ?_⟩
        simp only [true_and, hnO, hciff.mpr hC, ↓reduceIte]
        simp [outcome, refusal]
      · simp only [hC, decide_false, Bool.false_eq_true, ↓reduceIte, hst, had, bind_ok]
        refine ⟨_, _, rfl, hv2, ?_⟩
        simp only [true_and, hnO, show ¬ (view b).Conflicts (segment offset data) from fun h => hC (hciff.mp h),
          ↓reduceIte]
        exact ⟨rfl, hview2⟩

/-! ## Reading and taking -/

/-- How many bytes a read of `n` covers: `min n readable_len`. -/
theorem count_spec (b : byte_stream.ReceiveBuffer N W) (n : U64) :
    ∃ c : Usize, (if n < UScalar.cast .U64 b.readable_len then ok (UScalar.cast .Usize n) else ok b.readable_len) =
      ok c ∧ c.val = min n.val b.readable_len.val := by
  split
  · rename_i h
    have hlt : n.val < b.readable_len.val := by have := (UScalar.lt_equiv _ _).mp h; rw [wide] at this; exact this
    refine ⟨_, rfl, ?_⟩
    rw [narrow n (by have := b.readable_len.hBounds; scalar_tac)]
    omega
  · rename_i h
    have hge : b.readable_len.val ≤ n.val := by
      have : ¬ n.val < (UScalar.cast .U64 b.readable_len).val := fun h2 => h ((UScalar.lt_equiv _ _).mpr h2)
      rw [wide] at this; omega
    exact ⟨_, rfl, by omega⟩

theorem cell_some_eq (b : byte_stream.ReceiveBuffer N W) (j : Nat) (x : UInt8) (h : cell b j = some x) :
    x = conv (b.bytes.val.getD (pos N.val b.head.val j) 0#u8) := by
  unfold cell at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

/-- The first `k` readable bytes are the bytes in the ring slots from the head
on. -/
theorem run_take (b : byte_stream.ReceiveBuffer N W) (hv : Valid b) (k : Nat) (hk : k ≤ b.readable_len.val) :
    (ByteStream.ReceiveBuffer.leadingRun (view b).slots).take k =
      (List.range k).map fun j => conv (b.bytes.val.getD (pos N.val b.head.val j) 0#u8) := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_take, List.getElem?_map]
  by_cases hj : j < k
  · rw [ite_eq_left hj, List.getElem?_range hj, Option.map_some]
    have hlt : j < (ByteStream.ReceiveBuffer.leadingRun (view b).slots).length := by
      rw [← ReceiveBufferFacts.readableLength_eq, ← hv.ready]; omega
    have h := ReceiveBufferFacts.getElem?_of_lt_leadingRun (view b).slots j hlt
    obtain ⟨x, hx⟩ := cell_of_lt_ready b hv j (by omega)
    rw [view_slot, ite_eq_left (by have := ready_le b hv; omega), hx] at h
    simp only [Option.some.injEq] at h
    rw [List.getElem?_eq_getElem hlt, ← h, cell_some_eq b j x hx]
  · rw [ite_eq_right hj, List.getElem?_eq_none (by simp; omega)]
    rfl

theorem slice_eq_range (l : List U8) (start stop : Nat) (h1 : start ≤ stop) (h2 : stop ≤ l.length) :
    l.slice start stop = (List.range (stop - start)).map fun j => l.getD (start + j) 0#u8 := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_map]
  by_cases hj : j < stop - start
  · rw [List.getElem?_range hj, List.getElem?_slice _ _ _ _ ⟨h2, by omega⟩, Option.map_some,
      List.getElem?_eq_getElem (by omega), getD_eq _ _ _ (by omega)]
  · have h3 : (List.range (stop - start))[j]? = none := List.getElem?_eq_none (by simp; omega)
    have h4 : (l.slice start stop)[j]? = none := List.getElem?_eq_none (by rw [List.slice_length]; omega)
    rw [h3, h4]
    rfl

theorem readable_spec (b : byte_stream.ReceiveBuffer N W) (hv : Valid b) (n : U64) :
    ∃ x y, byte_stream.ReceiveBuffer.readable b n = ok (x, y) ∧
      (x.val ++ y.val).map conv = ((view b).take n.val).1 := by
  rw [ReceiveBufferFacts.take_fst, ← hv.ready]
  obtain ⟨c, hc, hcv⟩ := count_spec b n
  rw [← hcv, run_take b hv c.val (by omega)]
  have hr := ready_le b hv
  have hh := head_le b hv
  have hbl : b.bytes.val.length = N.val := b.bytes.property
  unfold byte_stream.ReceiveBuffer.readable
  simp only [lift, bind_ok, hc]
  obtain ⟨room, hroom, hroomv, _⟩ := ok_of_spec (Usize.sub_spec (x := N) (y := b.head) hh)
  simp only [hroom, bind_ok]
  split
  · rename_i hle
    have hcr : c.val ≤ room.val := (UScalar.le_equiv _ _).mp hle
    obtain ⟨e, he, hev⟩ := ok_of_spec (Usize.add_spec (x := b.head) (y := c) (by scalar_tac))
    obtain ⟨x, hx, hxv, _⟩ := ok_of_spec (Array.index_SliceIndexRangeUsizeSlice.step b.bytes
      { start := b.head, «end» := e } ((UScalar.le_equiv _ _).mpr (by simp only; omega))
      ((UScalar.le_equiv _ _).mpr (by simp only; omega)))
    obtain ⟨y, hy, hyv, _⟩ := ok_of_spec (Array.index_SliceIndexRangeUsizeSlice.step b.bytes
      { start := 0#usize, «end» := 0#usize } ((UScalar.le_equiv _ _).mpr (le_refl _))
      ((UScalar.le_equiv _ _).mpr (by simp)))
    refine ⟨x, y, by simp only [he, hx, hy, bind_ok], ?_⟩
    simp only at hxv hyv
    rw [hxv, hyv, slice_eq_range _ _ _ (by omega) (by omega), slice_eq_range _ _ _ (le_refl _) (by simp)]
    simp only [Nat.sub_self, List.range_zero, List.map_nil, List.append_nil, List.map_map]
    rw [show e.val - b.head.val = c.val by omega]
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    simp only [Function.comp, pos]
    rw [ite_eq_left (by omega)]
  · rename_i hle
    have hcr : room.val < c.val := by
      have : ¬ c.val ≤ room.val := fun h2 => hle ((UScalar.le_equiv _ _).mpr h2)
      omega
    obtain ⟨x, hx, hxv, _⟩ := ok_of_spec (Array.index_SliceIndexRangeUsizeSlice.step b.bytes
      { start := b.head, «end» := N } ((UScalar.le_equiv _ _).mpr (by simp only; omega))
      ((UScalar.le_equiv _ _).mpr (le_refl _)))
    obtain ⟨d, hd, hdv, _⟩ := ok_of_spec (Usize.sub_spec (x := c) (y := room) (by omega))
    obtain ⟨y, hy, hyv, _⟩ := ok_of_spec (Array.index_SliceIndexRangeUsizeSlice.step b.bytes
      { start := 0#usize, «end» := d } ((UScalar.le_equiv _ _).mpr (by simp))
      ((UScalar.le_equiv _ _).mpr (by simp only; omega)))
    refine ⟨x, y, by simp only [hx, hd, hy, bind_ok], ?_⟩
    simp only at hxv hyv
    rw [hxv, hyv, slice_eq_range _ _ _ (by omega) (by omega), slice_eq_range _ _ _ (by simp) (by simp; omega)]
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_map, List.getElem?_map]
    by_cases hj1 : j < room.val
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_map, List.getElem?_range (by omega),
        List.getElem?_range (by omega)]
      simp only [Option.map_some, pos]
      rw [ite_eq_left (by omega)]
    · by_cases hj2 : j < c.val
      · rw [List.getElem?_append_right (by simp; omega), List.getElem?_map, List.getElem?_range (by simp; omega),
          List.getElem?_range hj2]
        simp only [Option.map_some, List.length_map, List.length_range, pos]
        rw [ite_eq_right (by omega)]
        congr 3
        simp only [show (0#usize).val = 0 from rfl]
        omega
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
        rfl

/-- Freeing the first `c` slots from the head: one stretch, or two when they
wrap. -/
theorem release_spec (b : byte_stream.ReceiveBuffer N W) (hv : Valid b) (e2 : U64) (c room : Usize)
    (hcN : c.val ≤ N.val) (hroom : room.val = N.val - b.head.val) :
    ∃ a, (if c ≤ room then byte_stream.ReceiveBuffer.release_run { b with right_edge := e2 } b.head c
      else do
        let self2 ← byte_stream.ReceiveBuffer.release_run { b with right_edge := e2 } b.head room
        let i3 ← c - room
        byte_stream.ReceiveBuffer.release_run self2 0#usize i3) =
        ok { ({ b with right_edge := e2 } : byte_stream.ReceiveBuffer N W) with held := a } ∧
      ∀ j, j < N.val → heldAt a (pos N.val b.head.val j) =
        if j < c.val then false else heldAt b.held (pos N.val b.head.val j) := by
  have hh := head_le b hv
  split
  · rename_i hle
    have hcr : c.val ≤ room.val := (UScalar.le_equiv _ _).mp hle
    obtain ⟨a, ha, hav⟩ := release_run_spec { b with right_edge := e2 } hv.words b.head c (by omega)
    refine ⟨a, ha, fun j hj => ?_⟩
    rw [hav]
    simp only
    by_cases hjc : j < c.val
    · have hp : pos N.val b.head.val j = b.head.val + j := by unfold pos; rw [ite_eq_left (by omega)]
      rw [ite_eq_left hjc, hp]
      simp [show b.head.val ≤ b.head.val + j ∧ b.head.val + j < b.head.val + c.val by omega]
    · rw [ite_eq_right hjc]
      have : ¬ (b.head.val ≤ pos N.val b.head.val j ∧ pos N.val b.head.val j < b.head.val + c.val) := by
        unfold pos; split <;> omega
      simp [this]
  · rename_i hle
    have hcr : room.val < c.val := by
      have : ¬ c.val ≤ room.val := fun h2 => hle ((UScalar.le_equiv _ _).mpr h2)
      omega
    obtain ⟨a1, ha1, hav1⟩ := release_run_spec { b with right_edge := e2 } hv.words b.head room (by omega)
    obtain ⟨d, hd, hdv, _⟩ := ok_of_spec (Usize.sub_spec (x := c) (y := room) (by omega))
    obtain ⟨a2, ha2, hav2⟩ := release_run_spec
      ({ ({ b with right_edge := e2 } : byte_stream.ReceiveBuffer N W) with held := a1 }) hv.words 0#usize d
      (by simp only [zero_val]; omega)
    refine ⟨a2, by simp only [ha1, hd, bind_ok, ha2], fun j hj => ?_⟩
    rw [hav2]
    simp only
    rw [hav1]
    simp only [zero_val, Nat.zero_le, true_and, Nat.zero_add]
    by_cases hjc : j < c.val
    · rw [ite_eq_left hjc]
      by_cases hjr : j < room.val
      · have hp : pos N.val b.head.val j = b.head.val + j := by unfold pos; rw [ite_eq_left (by omega)]
        rw [hp]
        simp [show b.head.val ≤ b.head.val + j ∧ b.head.val + j < b.head.val + room.val by omega]
      · have hp : pos N.val b.head.val j = j - room.val := by unfold pos; rw [ite_eq_right (by omega)]; omega
        rw [hp]
        simp [show j - room.val < d.val by omega]
    · rw [ite_eq_right hjc]
      have h1 : ¬ (b.head.val ≤ pos N.val b.head.val j ∧ pos N.val b.head.val j < b.head.val + room.val) := by
        unfold pos; split <;> omega
      have h2 : ¬ pos N.val b.head.val j < d.val := by
        unfold pos; split <;> omega
      simp [h1, h2]

/-- `skip` returns exactly when the moved right edge fits in a `u64`, and
what it returns is the `Valid` buffer the spec's take leaves. -/
theorem skip_spec (b : byte_stream.ReceiveBuffer N W) (hv : Valid b) (n : U64) :
    ((∃ b', byte_stream.ReceiveBuffer.skip b n = ok b') ↔
      b.right_edge.val + min n.val b.readable_len.val ≤ U64.max) ∧
    ∀ b', byte_stream.ReceiveBuffer.skip b n = ok b' → Valid b' ∧ view b' = ((view b).take n.val).2 := by
  have fits_of_ok : ∀ r, byte_stream.ReceiveBuffer.skip b n = ok r →
      b.right_edge.val + min n.val b.readable_len.val ≤ U64.max := by
    intro r h
    obtain ⟨c, hc, hcv⟩ := count_spec b n
    unfold byte_stream.ReceiveBuffer.skip at h
    simp only [lift, bind_ok, hc] at h
    obtain ⟨e2, he2, _⟩ := bind_ok_inv h
    have := add_ok_bound he2
    rw [wide, hcv] at this
    exact this
  have made : b.right_edge.val + min n.val b.readable_len.val ≤ U64.max →
      ∃ b', byte_stream.ReceiveBuffer.skip b n = ok b' ∧ Valid b' ∧ view b' = ((view b).take n.val).2 := by
    intro fits
    have hr := ready_le b hv
    have hh := head_le b hv
    have he := hv.edge
    obtain ⟨c, hc, hcv⟩ := count_spec b n
    have hcN : c.val ≤ N.val := by omega
    obtain ⟨e2, he2, he2v⟩ := ok_of_spec (U64.add_spec (x := b.right_edge) (y := UScalar.cast .U64 c)
      (by rw [wide, hcv]; exact fits))
    rw [wide] at he2v
    obtain ⟨room, hroom, hroomv, _⟩ := ok_of_spec (Usize.sub_spec (x := N) (y := b.head) hh)
    obtain ⟨a, hrel, hav⟩ := release_spec b hv e2 c room hcN hroomv
    obtain ⟨h3, hs3, hs3v⟩ := slot_spec
      ({ ({ b with right_edge := e2 } : byte_stream.ReceiveBuffer N W) with held := a }) hh c
    obtain ⟨b5, hb5, hb5v⟩ := ok_of_spec (U64.add_spec (x := b.base) (y := UScalar.cast .U64 c)
      (by rw [wide]; omega))
    rw [wide] at hb5v
    obtain ⟨r6, hr6, hr6v, _⟩ := ok_of_spec (Usize.sub_spec (x := b.readable_len) (y := c) (by omega))
    unfold byte_stream.ReceiveBuffer.skip
    simp only [lift, bind_ok, hc, he2, hroom, hrel, hs3, hb5, hr6]
    refine ⟨_, rfl, ?_⟩
    have hview : view { b with held := a, head := h3, base := b5, right_edge := e2, readable_len := r6 } =
        ((view b).take n.val).2 := by
      rw [ReceiveBufferFacts.take_snd, ← hv.ready, ← hcv]
      apply rb_ext (by simp only [view, hb5v])
      apply List.ext_getElem?
      intro j
      rw [view_slot]
      have hdl : ((view b).slots.drop c.val).length = N.val - c.val := by
        rw [List.length_drop, ← ByteStream.ReceiveBuffer.capacity, view_capacity]
      by_cases hj : j < N.val
      · rw [ite_eq_left hj]
        by_cases hw : c.val + j < N.val
        · rw [List.getElem?_append_left (by omega), List.getElem?_drop, view_slot, ite_eq_left hw]
          simp only [cell, hs3v, ReceiveBufferFacts.pos_pos hv.head hcN hj, hw, ↓reduceIte]
          rw [hav _ hw, ite_eq_right (show ¬ (c.val + j < c.val) by omega)]
        · rw [List.getElem?_append_right (by omega), hdl, List.getElem?_replicate, ite_eq_left (by omega)]
          simp only [cell, hs3v, ReceiveBufferFacts.pos_pos hv.head hcN hj, hw, ↓reduceIte]
          rw [hav (c.val + j - N.val) (by omega), ite_eq_left (show c.val + j - N.val < c.val by omega)]
          rfl
      · rw [ite_eq_right hj, List.getElem?_eq_none]
        rw [List.length_append, hdl, List.length_replicate]
        omega
    refine ⟨⟨hv.words, ?_, ?_, ?_⟩, hview⟩
    · show HeadOk N.val h3.val
      rw [hs3v]; exact ReceiveBufferFacts.headOk_pos hv.head hcN
    · show e2.val = b5.val + N.val
      omega
    · show r6.val = _
      rw [hview, ReceiveBufferFacts.readableLength_take, ← hv.ready, hr6v]
      omega
  refine ⟨⟨fun ⟨r, hr⟩ => fits_of_ok r hr, fun fits => ?_⟩, fun r hr => ?_⟩
  · obtain ⟨r, hr, _⟩ := made fits
    exact ⟨r, hr⟩
  · obtain ⟨r', hr', hv', hview⟩ := made (fits_of_ok r hr)
    rw [hr] at hr'
    simp only [Result.ok.injEq] at hr'
    subst hr'
    exact ⟨hv', hview⟩

/-! ## Derived functions -/

theorem on_conflict_clone_spec (c : byte_stream.OnConflict) :
    byte_stream.OnConflict.Insts.CoreCloneClone.clone c = ok c := rfl

theorem on_conflict_eq_spec (a c : byte_stream.OnConflict) :
    byte_stream.OnConflict.Insts.CoreCmpPartialEqOnConflict.eq a c = ok (decide ((choice ⟨a, .Trim⟩).conflict = (choice ⟨c, .Trim⟩).conflict)) := by
  unfold byte_stream.OnConflict.Insts.CoreCmpPartialEqOnConflict.eq
  cases a <;> cases c <;> simp [choice, byte_stream.OnConflict.read_discriminant]

theorem on_overflow_clone_spec (o : byte_stream.OnOverflow) :
    byte_stream.OnOverflow.Insts.CoreCloneClone.clone o = ok o := rfl

theorem on_overflow_eq_spec (a o : byte_stream.OnOverflow) :
    byte_stream.OnOverflow.Insts.CoreCmpPartialEqOnOverflow.eq a o = ok (decide ((choice ⟨.KeepFirst, a⟩).overflow = (choice ⟨.KeepFirst, o⟩).overflow)) := by
  unfold byte_stream.OnOverflow.Insts.CoreCmpPartialEqOnOverflow.eq
  cases a <;> cases o <;> simp [choice, byte_stream.OnOverflow.read_discriminant]

theorem choice_clone_spec (c : byte_stream.Choice) : byte_stream.Choice.Insts.CoreCloneClone.clone c = ok c := rfl

theorem choice_eq_spec (a c : byte_stream.Choice) :
    byte_stream.Choice.Insts.CoreCmpPartialEqChoice.eq a c = ok (decide (choice a = choice c)) := by
  obtain ⟨ac, ao⟩ := a
  obtain ⟨cc, co⟩ := c
  unfold byte_stream.Choice.Insts.CoreCmpPartialEqChoice.eq
  rw [on_conflict_eq_spec]
  cases ac <;> cases cc <;> cases ao <;> cases co <;> simp [choice, on_overflow_eq_spec]

theorem choice_assert_fields_are_eq_spec (c : byte_stream.Choice) :
    byte_stream.Choice.Insts.CoreCmpEq.assert_fields_are_eq c = ok () := rfl

theorem refusal_clone_spec (r : byte_stream.Refusal) : byte_stream.Refusal.Insts.CoreCloneClone.clone r = ok r := rfl

theorem refusal_eq_spec (a r : byte_stream.Refusal) :
    byte_stream.Refusal.Insts.CoreCmpPartialEqRefusal.eq a r = ok (decide (refusal a = refusal r)) := by
  unfold byte_stream.Refusal.Insts.CoreCmpPartialEqRefusal.eq
  cases a <;> cases r <;> simp [refusal, byte_stream.Refusal.read_discriminant]

/-! ## The obligations -/

/-- The translation as a `ByteStream.ReceiveBuffer.Implementation` over
`UInt8`: each operation is the translated function, its numbers converted to
the code's words; a take is `readable` then `skip`. -/
abbrev implementation (N W : Usize) : ByteStream.ReceiveBuffer.Implementation UInt8 where
  Machine := byte_stream.ReceiveBuffer N W
  Input := U64 × Slice U8
  ChoiceInput := byte_stream.Choice
  RefusalOutput := byte_stream.Refusal
  Output := Slice U8 × Slice U8
  Byte := U8
  capacity := N.val
  bound := 2 ^ 62
  create base := (CreditProofs.word base).bind fun x => Option.ofResult (byte_stream.ReceiveBuffer.new N W x)
  insert c s x := (Option.ofResult (byte_stream.ReceiveBuffer.insert s c x.1 x.2)).map fun p => (outcome p.1, p.2)
  take s n := (CreditProofs.word n).bind fun x =>
    (Option.ofResult (byte_stream.ReceiveBuffer.readable s x)).bind fun out =>
      (Option.ofResult (byte_stream.ReceiveBuffer.skip s x)).map fun s' => (out, s')
  frontier s := (Option.ofResult (byte_stream.ReceiveBuffer.frontier s)).map (·.val)
  rightEdge s := (Option.ofResult (byte_stream.ReceiveBuffer.impl.right_edge s)).map (·.val)
  window s := (Option.ofResult (byte_stream.ReceiveBuffer.window s)).map (·.val)
  get s p := (CreditProofs.word p).bind fun x => Option.ofResult (byte_stream.ReceiveBuffer.get s x)
  view := view
  segment x := segment x.1 x.2
  choice := choice
  refusal := refusal
  bytes out := (out.1.val ++ out.2.val).map conv
  byte := conv

theorem ofResult_some {α : Type} {r : Result α} {a : α} (h : Option.ofResult r = some a) : r = ok a := by
  unfold Option.ofResult at h
  split at h
  · rename_i x hx
    simp only [Option.some.injEq] at h
    subst h
    exact Result.match.isOk.mp hx
  · cases h

/-- Every buffer the code reaches is `Valid`. -/
theorem reachable_valid (N W : Usize) (s : (implementation N W).Machine) (h : (implementation N W).Reachable s) :
    Valid s := by
  induction h with
  | create hc =>
    rename_i base s
    cases hw : CreditProofs.word base with
    | none => simp [hw] at hc
    | some x =>
      simp only [hw, Option.bind_some] at hc
      exact ((new_spec N W x).2 s (ofResult_some hc)).1
  | insert hr hi ih =>
    rename_i c s x r s'
    obtain ⟨r0, b', hins, hvb, _⟩ := insert_spec s ih c x.1 x.2
    simp only [hins, CreditProofs.ofResult_ok, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hi
    rw [← hi.2]; exact hvb
  | take hr ht ih =>
    rename_i s n out s'
    cases hw : CreditProofs.word n with
    | none => simp [hw] at ht
    | some x =>
      simp only [hw, Option.bind_some] at ht
      cases hrd : Option.ofResult (byte_stream.ReceiveBuffer.readable s x) with
      | none => simp [hrd] at ht
      | some o =>
        simp only [hrd, Option.bind_some] at ht
        cases hsk : Option.ofResult (byte_stream.ReceiveBuffer.skip s x) with
        | none => simp [hsk] at ht
        | some s2 =>
          simp only [hsk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ht
          rw [← ht.2]
          exact ((skip_spec s ih x).2 s2 (ofResult_some hsk)).1

theorem obligations (N W : Usize) (hw : N.val = 64 * W.val) : ByteStream.ReceiveBuffer.Obligations (implementation N W) where
  bound_large := le_refl _
  segments_cover s hstop hlen := by
    simp only [ByteStream.OffsetData.stop] at hstop
    have hoff : s.offset < 2 ^ 64 := by omega
    have hsl : (s.data.map unconv).length ≤ Usize.max := by
      rw [List.length_map]
      unfold ByteStream.ReceiveBuffer.segmentMaximum at hlen
      rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp only [U32.max_eq, U64.max_eq] <;> omega
    refine ⟨(UScalar.ofNatCore s.offset hoff, Slice.from (s.data.map unconv) hsl), ?_⟩
    show segment _ _ = s
    simp only [segment, Slice.from_val, List.map_map]
    have hid : (conv ∘ unconv) = id := funext conv_unconv
    rw [hid, List.map_id]
    rfl
  choices_cover c := by
    obtain ⟨cc, co⟩ := c
    refine ⟨⟨match cc with | .keepFirst => .KeepFirst | .refuse => .Refuse,
      match co with | .trim => .Trim | .refuse => .Refuse⟩, ?_⟩
    cases cc <;> cases co <;> rfl
  create base h := by
    obtain ⟨x, hx, hxv⟩ := CreditProofs.word_of_lt (n := base) (by simp only at h; omega)
    obtain ⟨b, hb⟩ := (new_spec N W x).1.mpr ⟨hw, by rw [hxv, U64.max_eq]; simp only at h; omega⟩
    obtain ⟨_, hview⟩ := (new_spec N W x).2 b hb
    refine ⟨b, by simp [hx, hb], ?_⟩
    show view b = _
    rw [hview, hxv]
  capacity s _ := view_capacity s
  insert c s x hr _ _ := by
    obtain ⟨r, b', hins, _, hm⟩ := insert_spec s (reachable_valid N W s hr) c x.1 x.2
    refine ⟨outcome r, b', by simp [hins], ?_⟩
    split
    · rename_i v heq; rw [heq] at hm; exact hm
    · rename_i e heq; rw [heq] at hm; exact hm
  take s n hr hrange hn := by
    have hv := reachable_valid N W s hr
    simp only at hrange hn
    have hfr : (view s).frontier = s.base.val + s.readable_len.val := by
      rw [hv.ready]; rfl
    obtain ⟨x, hx, hxv⟩ := CreditProofs.word_of_lt (n := n) (by omega)
    obtain ⟨o1, o2, hrd, hbytes⟩ := readable_spec s hv x
    obtain ⟨b', hsk⟩ := (skip_spec s hv x).1.mpr (by rw [hv.edge, U64.max_eq]; omega)
    obtain ⟨_, hview⟩ := (skip_spec s hv x).2 b' hsk
    refine ⟨(o1, o2), b', by simp [hx, hrd, hsk], ?_, ?_⟩
    · show (o1.val ++ o2.val).map conv = _
      rw [hbytes, hxv]
    · show view b' = _
      rw [hview, hxv]
  frontier s hr hrange := by
    have hv := reachable_valid N W s hr
    simp only at hrange
    have hfr : (view s).frontier = s.base.val + s.readable_len.val := by
      rw [hv.ready]; rfl
    obtain ⟨f, hf, hfv⟩ := frontier_spec s hv (by rw [U64.max_eq]; omega)
    simp [hf, hfv]
  rightEdge s hr _ := by
    obtain ⟨he, hev⟩ := right_edge_spec s (reachable_valid N W s hr)
    simp [he, hev]
  window s hr _ := by
    obtain ⟨w, hw, hwv⟩ := window_spec s (reachable_valid N W s hr)
    simp [hw, hwv]
  get s p hr _ hp := by
    obtain ⟨x, hx, hxv⟩ := CreditProofs.word_of_lt (n := p) (by simp only at hp; omega)
    obtain ⟨o, ho, hov⟩ := get_spec s (reachable_valid N W s hr) x
    refine ⟨o, by simp [hx, ho], ?_⟩
    show o.map conv = _
    rw [hov, hxv]

/-- With at least 4097 slots the code meets RFC 9000 section 7.5 under the
span reading, the one this buffer can meet (`ByteStream.ReceiveBuffer.not_meetsCrypto_count`).
The bitmap layout rounds the smallest concrete capacity up to 4160 slots. -/
theorem crypto_obligations (N W : Usize) (hw : N.val = 64 * W.val)
    (h : ByteStream.ReceiveBuffer.cryptoMinimum + 1 ≤ N.val) :
    ByteStream.ReceiveBuffer.CryptoObligations .span (implementation N W) :=
  { obligations N W hw with meetsCrypto := ByteStream.ReceiveBuffer.meetsCrypto_span N.val h }

#print axioms obligations
#print axioms crypto_obligations

end ReceiveBufferProofs
