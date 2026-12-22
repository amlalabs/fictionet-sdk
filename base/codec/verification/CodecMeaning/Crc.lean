module

public import CodecMeaning.Checksum
public import FictionetCodec.Groups.checksum_Crc
public import FictionetCodec.Groups.checksum_entry
public import FictionetCodec.Groups.checksum_Crc_TABLES
public import FictionetCodec.Groups.checksum_Crc_TABLES_loop0_loop0
public import FictionetCodec.Groups.checksum_Crc_value
public import FictionetCodec.Groups.checksum_Crc_Insts_Fictionet_codecParseBytewise_byte
public import FictionetCodec.Groups.checksum_Crc_Insts_Fictionet_codecParseBytewise_run_loop0
import all FictionetCodec.Groups.checksum_Crc_Insts_Fictionet_codecParseBytewise_byte
import all FictionetCodec.Groups.checksum_Crc_Insts_Fictionet_codecParseBytewise_run_loop0
import all FictionetCodec.Groups.checksum_Crc_TABLES
import all FictionetCodec.Groups.checksum_Crc_TABLES_loop0_loop0
import all FictionetCodec.Groups.checksum_entry

@[expose] public section

/-! # `checksum::Crc`: the reflected CRC

`Crc<POLY>` keeps a 32-bit register. Each byte is added to its low eight
bits, then the register takes eight reflected polynomial steps
(`reflectedBits POLY 8`, `crcStep`). The code takes them by table: table
`k` holds `8 (k + 1)` steps of each byte value (`tables_spec`), `byte`
looks one up (`byte_spec`), and `run` takes eight bytes at a time through
all eight tables (`block`) and the rest one at a time (`run_spec`). The
steps are linear over GF(2) (`reflectedBits_xor`), which is what lets a
lookup of each byte stand for the steps of the whole register. -/

open Aeneas Aeneas.Std Result fictionet_codec Wire

namespace CodecMeaning.Crc

/-- One reflected polynomial step over GF(2). The polynomial is in
least-significant-bit-first representation. -/
def reflectedBit (polynomial state : BitVec 32) : BitVec 32 :=
  if state &&& 1#32 = 0#32 then state >>> 1 else polynomial ^^^ (state >>> 1)

def reflectedBits (polynomial : BitVec 32) : Nat → BitVec 32 → BitVec 32
  | 0, state => state
  | n+1, state => reflectedBits polynomial n (reflectedBit polynomial state)

/-- The bit loop that generates the first CRC lookup table performs
one reflected polynomial step for each remaining bit. The theorem is
uniform in the polynomial, including IEEE and Castagnoli. -/
theorem table_bits {polynomial state : U32} {bit : I32} (remaining : Nat)
    (hbit : bit.val + (remaining : Int) = 8) (hn : 0 ≤ bit.val) :
    ∃ result, checksum.Crc.TABLES_loop0_loop0 polynomial state bit = ok result ∧
      result.bv = reflectedBits polynomial.bv remaining state.bv := by
  induction remaining generalizing bit state with
  | zero =>
    have hstop : ¬ bit < 8#i32 := by scalar_tac
    refine ⟨state, ?_, rfl⟩
    rw [checksum.Crc.TABLES_loop0_loop0]
    simp only [hstop, ↓reduceIte]
  | succ remaining ih =>
    have hgo : bit < 8#i32 := by scalar_tac
    obtain ⟨shifted, hshift, _, hshifted⟩ := Library.ok_of_spec
      (U32.ShiftRight_IScalar_spec state 1#i32 (by decide) (by decide))
    obtain ⟨next, hnext, hnextVal⟩ := Library.ok_of_spec
      (I32.add_spec (x := bit) (y := 1#i32) (by scalar_tac) (by scalar_tac))
    let step := if state &&& 1#u32 = 0#u32 then shifted else polynomial ^^^ shifted
    have hstep : step.bv = reflectedBit polynomial.bv state.bv := by
      have hzero : state &&& 1#u32 = 0#u32 ↔ state.bv &&& 1#32 = 0#32 := by
        constructor
        · exact fun h => congrArg UScalar.bv h
        · exact fun h => UScalar.eq_of_val_eq (congrArg BitVec.toNat h)
      by_cases h : state &&& 1#u32 = 0#u32
      · simp only [step, reflectedBit, h, hzero.mp h, ↓reduceIte]
        exact hshifted
      · simp only [step, reflectedBit, h, mt hzero.mpr h, ↓reduceIte]
        exact congrArg (fun b => polynomial.bv ^^^ b) hshifted
    obtain ⟨result, hrec, hv⟩ := ih (state := step) (bit := next)
      (by scalar_tac) (by scalar_tac)
    refine ⟨result, ?_, ?_⟩
    · rw [checksum.Crc.TABLES_loop0_loop0]
      by_cases h : state &&& 1#u32 = 0#u32 <;>
      simp only [hgo, ↓reduceIte, lift, bind_ok, h, bne_iff_ne, ne_eq, not_true_eq_false,
        not_false_eq_true, hshift, hnext] <;> simpa only [step, h, ↓reduceIte] using hrec
    · simp only [reflectedBits, hv, hstep]

theorem first_table_entry (polynomial state : U32) :
    ∃ result, checksum.Crc.TABLES_loop0_loop0 polynomial state 0#i32 = ok result ∧
      result.bv = reflectedBits polynomial.bv 8 state.bv :=
  table_bits 8 (by decide) (by decide)

theorem and_one_eq_zero (s : BitVec 32) : s &&& 1#32 = 0#32 ↔ s.getLsbD 0 = false := by
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  cases s.getLsbD 0 <;> decide

theorem bv_xor_left_comm {n : Nat} (a b c : BitVec n) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← BitVec.xor_assoc, BitVec.xor_comm a b, BitVec.xor_assoc]

theorem bv_xor_cancel_left {n : Nat} (a b : BitVec n) : a ^^^ (a ^^^ b) = b := by
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

theorem reflectedBit_xor (p a b : BitVec 32) :
    reflectedBit p (a ^^^ b) = reflectedBit p a ^^^ reflectedBit p b := by
  simp only [reflectedBit, and_one_eq_zero, BitVec.getLsbD_xor, BitVec.ushiftRight_xor_distrib]
  cases a.getLsbD 0 <;> cases b.getLsbD 0 <;>
    simp [BitVec.xor_comm, bv_xor_left_comm, bv_xor_cancel_left]

theorem reflectedBits_xor (p : BitVec 32) (n : Nat) (a b : BitVec 32) :
    reflectedBits p n (a ^^^ b) = reflectedBits p n a ^^^ reflectedBits p n b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => simp only [reflectedBits, reflectedBit_xor, ih]

theorem reflectedBits_add (p : BitVec 32) (m n : Nat) (s : BitVec 32) :
    reflectedBits p (m + n) s = reflectedBits p n (reflectedBits p m s) := by
  induction m generalizing s with
  | zero => simp [reflectedBits]
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [reflectedBits, ih]

theorem reflectedBits_shift (p : BitVec 32) (k : Nat) (s : BitVec 32) (h : s.toNat % 2 ^ k = 0) :
    reflectedBits p k s = s >>> k := by
  induction k generalizing s with
  | zero => simp [reflectedBits]
  | succ k ih =>
    have h2 : s.getLsbD 0 = false := by
      rw [BitVec.getLsbD, Nat.testBit_zero]
      have : s.toNat % 2 = 0 := by
        apply Nat.mod_eq_zero_of_dvd
        exact Nat.dvd_trans ⟨2 ^ k, by rw [Nat.pow_succ, Nat.mul_comm]⟩ (Nat.dvd_of_mod_eq_zero h)
      simp [this]
    have h1 : reflectedBit p s = s >>> 1 := by
      simp [reflectedBit, (and_one_eq_zero s).mpr h2]
    simp only [reflectedBits, h1]
    rw [ih]
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
      rw [Nat.pow_succ, Nat.mul_comm, pow_zero, Nat.one_mul, Nat.mul_comm, ← Nat.pow_succ']
    · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, pow_one]
      rw [Nat.pow_succ] at h
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h
      rw [hq]
      rw [show 2 ^ k * 2 * q = (2 ^ k * q) * 2 by ring, Nat.mul_div_cancel _ (by decide)]
      simp

theorem low_high (s : BitVec 32) : s = (s &&& 255#32) ^^^ ((s >>> 8) <<< 8) := by
  ext i hi
  have h255 : (255#32)[i] = decide (i < 8) := by
    rw [← BitVec.getLsbD_eq_getElem, show (255#32) = BitVec.ofNat 32 (2 ^ 8 - 1) from rfl,
      BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
    simp [hi]
  simp only [BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_shiftLeft,
    BitVec.getElem_ushiftRight, h255]
  by_cases h : i < 8
  · simp [h]
  · simp [h, BitVec.getLsbD_eq_getElem, show 8 + (i - 8) = i by omega, hi]

/-- The byte step: eight steps of the register are its high bits shifted
down, plus eight steps of its low byte. -/
theorem reflectedBits_byte (p s : BitVec 32) :
    reflectedBits p 8 s = (s >>> 8) ^^^ reflectedBits p 8 (s &&& 255#32) := by
  have hhi : reflectedBits p 8 ((s >>> 8) <<< 8) = s >>> 8 := by
    have hlt : (s >>> 8).toNat * 256 < 2 ^ 32 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have := s.isLt
      omega
    have hv : ((s >>> 8) <<< 8).toNat = (s >>> 8).toNat * 256 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by simpa using hlt)]
    rw [reflectedBits_shift]
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, hv, Nat.shiftRight_eq_div_pow]
      simp
    · rw [hv]; simp
  conv => lhs; rw [low_high s]
  rw [reflectedBits_xor, hhi, BitVec.xor_comm]

/-- One byte into the register: the byte added to the low eight bits, then
eight steps. -/
def crcStep (p s : BitVec 32) (b : Nat) : BitVec 32 :=
  reflectedBits p 8 (s ^^^ BitVec.ofNat 32 b)

/-- The low `k` bytes of a word, least significant first. -/
def wordBytes (w : Nat) (k : Nat) : List Nat :=
  (List.range k).map fun j => w / 256 ^ j % 256

theorem ofNat_mod (w : BitVec 32) : BitVec.ofNat 32 (w.toNat % 256) = w &&& 255#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (255#32).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem and_xor_low (s w : BitVec 32) :
    (s ^^^ (w &&& 255#32)) &&& 255#32 = (s ^^^ w) &&& 255#32 := by
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_xor]
  cases s[i] <;> cases w[i] <;> cases (255#32)[i] <;> rfl

theorem low_shift (w : BitVec 32) : (w &&& 255#32) >>> 8 = 0#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_and, show (255#32).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  simp only [BitVec.toNat_ofNat, Nat.zero_mod]
  omega

/-- Eight steps of the register with a word added are eight steps with its
low byte added, then the rest of the word shifted down. -/
theorem reflectedBits_word (p s w : BitVec 32) :
    reflectedBits p 8 (s ^^^ w) =
      reflectedBits p 8 (s ^^^ BitVec.ofNat 32 (w.toNat % 256)) ^^^ (w >>> 8) := by
  rw [ofNat_mod, reflectedBits_byte p (s ^^^ w), reflectedBits_byte p (s ^^^ (w &&& 255#32)),
    and_xor_low, BitVec.ushiftRight_xor_distrib, BitVec.ushiftRight_xor_distrib, low_shift,
    BitVec.xor_zero]
  simp only [BitVec.xor_assoc, BitVec.xor_comm, bv_xor_left_comm]

theorem wordBytes_succ (w k : Nat) : wordBytes w (k + 1) = w % 256 :: wordBytes (w / 256) k := by
  simp only [wordBytes, List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Nat.pow_zero, Nat.div_one, List.cons.injEq, true_and]
  apply List.map_congr_left
  intro j _
  simp only [Function.comp, Nat.pow_succ, Nat.div_div_eq_div_mul]
  rw [Nat.mul_comm]

/-- `k` bytes of a word into the register, one at a time, are `8 k` steps
of the register with the word added. -/
theorem fold_word (p : BitVec 32) (k : Nat) (s w : BitVec 32) (hw : w.toNat < 2 ^ (8 * k)) :
    (wordBytes w.toNat k).foldl (crcStep p) s = reflectedBits p (8 * k) (s ^^^ w) := by
  induction k generalizing s w with
  | zero =>
    have : w = 0#32 := by apply BitVec.eq_of_toNat_eq; simp at hw; simp [hw]
    subst this
    simp [wordBytes, reflectedBits]
  | succ k ih =>
    rw [wordBytes_succ, List.foldl_cons, show 8 * (k + 1) = 8 + 8 * k by omega,
      reflectedBits_add, reflectedBits_word]
    have hdiv : w.toNat / 256 = (w >>> 8).toNat := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [hdiv, ih]
    · rfl
    · rw [← hdiv]
      rw [show 8 * (k + 1) = 8 * k + 8 by omega, Nat.pow_add] at hw
      have : (2 : Nat) ^ 8 = 256 := rfl
      rw [this] at hw
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hw)

theorem shr_shr (x : BitVec 32) (a b : Nat) : x >>> a >>> b = x >>> (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
    Nat.pow_add]

/-- `m + 8` steps: `m` steps of the register shifted down a byte, plus
`m + 8` steps of its low byte. -/
theorem reflectedBits_split (p : BitVec 32) (m : Nat) (y : BitVec 32) :
    reflectedBits p (m + 8) y =
      reflectedBits p m (y >>> 8) ^^^ reflectedBits p (m + 8) (BitVec.ofNat 32 (y.toNat % 256)) := by
  rw [Nat.add_comm m 8, reflectedBits_add, reflectedBits_add, reflectedBits_byte,
    reflectedBits_xor, ofNat_mod]

theorem top_byte (x : BitVec 32) : x >>> 24 = BitVec.ofNat 32 ((x >>> 24).toNat % 256) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  have := x.isLt
  omega

/-- A whole word, `n + 32` steps: the four table lookups of its bytes. -/
theorem reflectedBits_bytes (p : BitVec 32) (n : Nat) (x : BitVec 32) :
    reflectedBits p (n + 32) x =
      reflectedBits p (n + 32) (BitVec.ofNat 32 (x.toNat % 256))
      ^^^ reflectedBits p (n + 24) (BitVec.ofNat 32 ((x >>> 8).toNat % 256))
      ^^^ reflectedBits p (n + 16) (BitVec.ofNat 32 ((x >>> 16).toNat % 256))
      ^^^ reflectedBits p (n + 8) (BitVec.ofNat 32 ((x >>> 24).toNat % 256)) := by
  have e1 : reflectedBits p (n + 32) x = reflectedBits p (n + 24) (x >>> 8) ^^^
      reflectedBits p (n + 32) (BitVec.ofNat 32 (x.toNat % 256)) := by
    rw [show n + 32 = n + 24 + 8 by omega]; exact reflectedBits_split p (n + 24) x
  have e2 : reflectedBits p (n + 24) (x >>> 8) = reflectedBits p (n + 16) (x >>> 16) ^^^
      reflectedBits p (n + 24) (BitVec.ofNat 32 ((x >>> 8).toNat % 256)) := by
    rw [show n + 24 = n + 16 + 8 by omega, ← shr_shr x 8 8]
    exact reflectedBits_split p (n + 16) (x >>> 8)
  have e3 : reflectedBits p (n + 16) (x >>> 16) = reflectedBits p (n + 8) (x >>> 24) ^^^
      reflectedBits p (n + 16) (BitVec.ofNat 32 ((x >>> 16).toNat % 256)) := by
    rw [show n + 16 = n + 8 + 8 by omega, ← shr_shr x 16 8]
    exact reflectedBits_split p (n + 8) (x >>> 16)
  rw [e1, e2, e3, ← top_byte]
  simp only [BitVec.xor_assoc, BitVec.xor_comm]

/-- Eight bytes at once, as the tables take them: the low word with the
register added and the high word, each byte looked up in its table, is the
eight bytes into the register one at a time. -/
theorem block_steps (p : BitVec 32) (tab : Nat → Nat → BitVec 32)
    (htab : ∀ k b, tab k b = reflectedBits p (8 * (k + 1)) (BitVec.ofNat 32 b))
    (s w0 w1 : BitVec 32) :
    tab 7 ((w0 ^^^ s).toNat % 256) ^^^ tab 6 (((w0 ^^^ s) >>> 8).toNat % 256)
      ^^^ tab 5 (((w0 ^^^ s) >>> 16).toNat % 256) ^^^ tab 4 (((w0 ^^^ s) >>> 24).toNat % 256)
      ^^^ tab 3 (w1.toNat % 256) ^^^ tab 2 ((w1 >>> 8).toNat % 256)
      ^^^ tab 1 ((w1 >>> 16).toNat % 256) ^^^ tab 0 ((w1 >>> 24).toNat % 256) =
    (wordBytes w0.toNat 4 ++ wordBytes w1.toNat 4).foldl (crcStep p) s := by
  rw [List.foldl_append, fold_word p 4 s w0 w0.isLt, fold_word p 4 _ w1 w1.isLt,
    reflectedBits_xor, ← reflectedBits_add, BitVec.xor_comm s w0]
  have hlo := reflectedBits_bytes p 32 (w0 ^^^ s)
  have hhi := reflectedBits_bytes p 0 w1
  simp only [Nat.zero_add] at hhi
  simp only [htab]
  rw [show 8 * 4 + 8 * 4 = 32 + 32 from rfl, hlo, show 8 * 4 = 32 from rfl, hhi]
  simp only [BitVec.xor_assoc]

/-! ## The tables -/

/-- Entry `b` of table `k`: `8 (k + 1)` steps of the register holding `b`. -/
def table (p : BitVec 32) (k b : Nat) : BitVec 32 :=
  reflectedBits p (8 * (k + 1)) (BitVec.ofNat 32 b)

/-- Entries `0` to `upto - 1` of row `k` of `T` are table `k`'s. -/
def RowFull (p : BitVec 32) (T : Array (Array U32 256#usize) 8#usize) (k upto : Nat) : Prop :=
  ∀ b < upto, ((T[k]!)[b]!).bv = table p k b

theorem u32_cast_usize (x : Usize) (h : x.val < 256) :
    U32.bv (UScalar.cast .U32 x) = BitVec.ofNat 32 x.val := by
  apply BitVec.eq_of_toNat_eq
  have hc : (UScalar.cast .U32 x).val = x.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq .U32 x (by scalar_tac)
  rw [U32.bv_toNat, BitVec.toNat_ofNat, hc, Nat.mod_eq_of_lt (by omega)]

theorem tables_loop0 (POLY : U32) : ∀ (n : Nat) (T : Array (Array U32 256#usize) 8#usize)
    (byte : Usize), byte.val + n = 256 → RowFull POLY.bv T 0 byte.val →
    ∃ T', checksum.Crc.TABLES_loop0 POLY T byte = ok T' ∧ RowFull POLY.bv T' 0 256 ∧
      ∀ j, j ≠ 0 → T'[j]! = T[j]! := by
  intro n
  induction n with
  | zero =>
    intro T byte hb hT
    have hb' : byte.val = 256 := by omega
    rw [hb'] at hT
    refine ⟨T, ?_, hT, fun _ _ => rfl⟩
    rw [checksum.Crc.TABLES_loop0]
    simp only [show ¬ byte < 256#usize by scalar_tac, ↓reduceIte]
  | succ n ih =>
    intro T byte hb hT
    have hlt : byte < 256#usize := by scalar_tac
    obtain ⟨check1, hc1, hc1v⟩ := first_table_entry POLY (UScalar.cast .U32 byte)
    rw [u32_cast_usize byte (by scalar_tac)] at hc1v
    obtain ⟨⟨row, back⟩, hm, hrow, hback⟩ := Library.ok_of_spec
      (Array.index_mut_usize_spec T 0#usize (by scalar_tac))
    obtain ⟨row1, hu, hrow1⟩ := Library.ok_of_spec
      (Array.update_spec row byte check1 (by scalar_tac))
    obtain ⟨byte1, hadd, hbyte1⟩ := Library.ok_of_spec
      (Usize.add_spec (x := byte) (y := 1#usize) (by scalar_tac))
    obtain ⟨T', hrec, hfull, hrest⟩ := ih (back row1) byte1 (by scalar_tac) (by
      intro b hb'
      subst hback hrow1 hrow
      have h0 : (T.set 0#usize ((T.val[(0#usize).val]).set byte check1))[0]! =
          (T.val[(0#usize).val]).set byte check1 :=
        Array.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by scalar_tac⟩
      rw [h0]
      by_cases hbb : b = byte.val
      · subst hbb
        rw [Array.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by scalar_tac⟩, hc1v]
        rfl
      · rw [Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hbb)]
        have hT0 : T.val[(0#usize).val] = T[0]! := by
          simp [Array.getElem!_Nat_eq]
        rw [hT0]
        exact hT b (by scalar_tac))
    refine ⟨T', ?_, hfull, fun j hj => ?_⟩
    · rw [checksum.Crc.TABLES_loop0]
      simp only [hlt, ↓reduceIte, lift, bind_ok, hc1, hm, hu, hadd, hrec, uncurry_apply_pair]
    · rw [hrest j hj, hback]
      exact Array.getElem!_Nat_set_ne T 0#usize j row1 (Ne.symm hj)

theorem val_get {α : Type} [Inhabited α] {n : Usize} (T : Array α n) (i : Nat)
    (h : i < T.val.length) : T.val[i] = T[i]! := by
  simp only [Array.getElem!_Nat_eq]
  rw [getElem!_pos T.val i h]

theorem and_255 (x : U32) : (x &&& 255#u32).val = x.val % 256 := by
  rw [UScalar.val_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.val 8

/-- A byte of table `k + 1` is the eight steps after that byte of table `k`. -/
theorem table_succ (p : BitVec 32) (k b : Nat) (before : BitVec 32) (hb : before = table p k b) :
    (before >>> 8) ^^^ table p 0 (before.toNat % 256) = table p (k + 1) b := by
  simp only [table, Nat.zero_add, Nat.mul_one]
  rw [ofNat_mod, ← reflectedBits_byte, hb, table, ← reflectedBits_add]
  congr 1

theorem tables_loop1_loop0 (POLY : U32) (t : Usize) (ht : 1 ≤ t.val) (ht8 : t.val < 8) :
    ∀ (n : Nat) (T : Array (Array U32 256#usize) 8#usize) (byte : Usize), byte.val + n = 256 →
    (∀ k < t.val, RowFull POLY.bv T k 256) → RowFull POLY.bv T t.val byte.val →
    ∃ T', checksum.Crc.TABLES_loop1_loop0 T t byte = ok T' ∧
      ∀ k ≤ t.val, RowFull POLY.bv T' k 256 := by
  intro n
  induction n with
  | zero =>
    intro T byte hb hlow hT
    have hb' : byte.val = 256 := by omega
    rw [hb'] at hT
    refine ⟨T, ?_, fun k hk => ?_⟩
    · rw [checksum.Crc.TABLES_loop1_loop0]
      simp only [show ¬ byte < 256#usize by scalar_tac, ↓reduceIte]
    · rcases Nat.lt_or_eq_of_le hk with hk | hk
      · exact hlow k hk
      · rw [hk]; exact hT
  | succ n ih =>
    intro T byte hb hlow hT
    have hlt : byte < 256#usize := by scalar_tac
    obtain ⟨prev, hprev, hprevv⟩ := Library.ok_of_spec
      (Usize.sub_spec (x := t) (y := 1#usize) (by scalar_tac))
    obtain ⟨rowp, hrowp, hrowpv⟩ := Library.ok_of_spec
      (Array.index_usize_spec T prev (by scalar_tac))
    obtain ⟨before, hbef, hbefv⟩ := Library.ok_of_spec
      (Array.index_usize_spec rowp byte (by scalar_tac))
    obtain ⟨i1, hi1, -, hi1v⟩ := Library.ok_of_spec
      (U32.ShiftRight_IScalar_spec before 8#i32 (by decide) (by decide))
    obtain ⟨row0, hrow0, hrow0v⟩ := Library.ok_of_spec
      (Array.index_usize_spec T 0#usize (by scalar_tac))
    have hidx : (UScalar.cast .Usize (before &&& 255#u32)).val = before.val % 256 := by
      rw [UScalar.cast_val_mod_pow_of_inBounds_eq .Usize _ (by
        have := and_255 before; scalar_tac), and_255]
    obtain ⟨i4, hi4, hi4v⟩ := Library.ok_of_spec
      (Array.index_usize_spec row0 (UScalar.cast .Usize (before &&& 255#u32)) (by
        rw [hidx]; scalar_tac))
    obtain ⟨⟨rowt, back⟩, hm, hrowt, hback⟩ := Library.ok_of_spec
      (Array.index_mut_usize_spec T t (by scalar_tac))
    obtain ⟨rowt1, hu, hrowt1⟩ := Library.ok_of_spec
      (Array.update_spec rowt byte (i1 ^^^ i4) (by scalar_tac))
    obtain ⟨byte1, hadd, hbyte1⟩ := Library.ok_of_spec
      (Usize.add_spec (x := byte) (y := 1#usize) (by scalar_tac))
    have hbefore : before.bv = table POLY.bv prev.val byte.val := by
      rw [hbefv, hrowpv, val_get, val_get, ← hlow prev.val (by scalar_tac) byte.val (by scalar_tac)]
    have hi4' : UScalar.bv i4 = table POLY.bv 0 (before.bv.toNat % 256) := by
      rw [hi4v, hrow0v, U32.bv_toNat, val_get, val_get, hidx]
      exact hlow 0 (by omega) _ (by scalar_tac)
    have hi5 : U32.bv (i1 ^^^ i4) = table POLY.bv t.val byte.val := by
      show UScalar.bv (i1 ^^^ i4) = _
      rw [UScalar.bv_xor, hi1v, hi4', show (8#i32 : I32).toNat = 8 from rfl,
        table_succ POLY.bv prev.val byte.val before.bv hbefore]
      congr 1
      scalar_tac
    have hset : ∀ k, k ≠ t.val → (back rowt1)[k]! = T[k]! := by
      intro k hk
      rw [hback]
      exact Array.getElem!_Nat_set_ne T t k rowt1 (Ne.symm hk)
    have hsett : (back rowt1)[t.val]! = rowt1 := by
      rw [hback]
      exact Array.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by scalar_tac⟩
    obtain ⟨T', hrec, hfull⟩ := ih (back rowt1) byte1 (by scalar_tac)
      (fun k hk b hb' => by rw [hset k (by omega)]; exact hlow k hk b hb')
      (by
        intro b hb'
        rw [hsett, hrowt1]
        by_cases hbb : b = byte.val
        · subst hbb
          rw [Array.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by scalar_tac⟩, hi5]
        · rw [Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hbb), hrowt, val_get]
          exact hT b (by scalar_tac))
    refine ⟨T', ?_, hfull⟩
    rw [checksum.Crc.TABLES_loop1_loop0]
    simp only [hlt, ↓reduceIte, lift, bind_ok, hprev, hrowp, hbef, hi1, hrow0, hi4, hm, hu, hadd,
      hrec, uncurry_apply_pair]

theorem tables_loop1 (POLY : U32) : ∀ (n : Nat) (T : Array (Array U32 256#usize) 8#usize)
    (t : Usize), 1 ≤ t.val → t.val + n = 8 → (∀ k < t.val, RowFull POLY.bv T k 256) →
    ∃ T', checksum.Crc.TABLES_loop1 T t = ok T' ∧ ∀ k < 8, RowFull POLY.bv T' k 256 := by
  intro n
  induction n with
  | zero =>
    intro T t _ ht hT
    refine ⟨T, ?_, fun k hk => hT k (by omega)⟩
    rw [checksum.Crc.TABLES_loop1]
    simp only [show ¬ t < 8#usize by scalar_tac, ↓reduceIte]
  | succ n ih =>
    intro T t h1 ht hT
    have hlt : t < 8#usize := by scalar_tac
    obtain ⟨T1, h1T, hfull⟩ := tables_loop1_loop0 POLY t h1 (by scalar_tac) 256 T 0#usize rfl hT
      (fun b hb => absurd hb (by simp))
    obtain ⟨t1, hadd, ht1⟩ := Library.ok_of_spec
      (Usize.add_spec (x := t) (y := 1#usize) (by scalar_tac))
    obtain ⟨T', hrec, hall⟩ := ih T1 t1 (by scalar_tac) (by scalar_tac)
      (fun k hk => hfull k (by scalar_tac))
    refine ⟨T', ?_, hall⟩
    rw [checksum.Crc.TABLES_loop1]
    simp only [hlt, ↓reduceIte, h1T, bind_ok, hadd, hrec]

/-- `TABLES`: table `k` holds `8 (k + 1)` steps of each byte value. -/
theorem tables_spec (POLY : U32) :
    ∃ T, checksum.Crc.TABLES POLY = ok T ∧ ∀ k < 8, RowFull POLY.bv T k 256 := by
  obtain ⟨T0, h0, hrow0, -⟩ := tables_loop0 POLY 256
    (Array.repeat 8#usize (Array.repeat 256#usize 0#u32)) 0#usize rfl
    (fun b hb => absurd hb (by simp))
  obtain ⟨T, h1, hall⟩ := tables_loop1 POLY 7 T0 1#usize (by decide) rfl
    (fun k hk => by rw [show k = 0 by scalar_tac]; exact hrow0)
  refine ⟨T, ?_, hall⟩
  rw [checksum.Crc.TABLES]
  simp only [h0, bind_ok, h1]

/-! ## One byte -/

theorem get_u32 (s : Slice U32) (i : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U32) s i = ok s.val[i.val]? := by
  simp [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq]

/-- `entry` looks up the low byte of `index`. -/
theorem entry_spec (tab : Array U32 256#usize) (index : U32) :
    checksum.entry tab index = ok (tab[index.val % 256]!) := by
  have hi : (UScalar.cast .U8 index).val = index.val % 256 := by
    rw [UScalar.cast_val_eq]; rfl
  have hlen : tab.val.length = 256 := by simp
  have hlt : index.val % 256 < tab.val.length := by rw [hlen]; omega
  have hi2 : (core.convert.num.FromUsizeU8.from (UScalar.cast .U8 index)).val = index.val % 256 := by
    rw [core.convert.num.FromUsizeU8.from_val_eq, hi]
  unfold checksum.entry
  simp only [lift, bind_ok, get_u32, Array.val_to_slice, hi2, List.getElem?_eq_getElem hlt,
    Array.getElem!_Nat_eq]
  rw [getElem!_pos tab.val (index.val % 256) hlt]

theorem low_byte_shift (b : Nat) (h : b < 256) : BitVec.ofNat 32 b >>> 8 = 0#32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  simp
  omega

/-- The byte step as `byte` takes it: the table entry of the low byte of the
register with the byte added, and the register's high bits shifted down. -/
theorem crcStep_table (p s : BitVec 32) (b : Nat) (hb : b < 256) :
    crcStep p s b = table p 0 ((s ^^^ BitVec.ofNat 32 b).toNat % 256) ^^^ (s >>> 8) := by
  rw [crcStep, reflectedBits_byte, BitVec.ushiftRight_xor_distrib, low_byte_shift b hb,
    BitVec.xor_zero, table, ofNat_mod, BitVec.xor_comm]

/-- `byte` adds one byte to the register: `crcStep`. -/
theorem byte_spec {POLY : U32} (c : checksum.Crc POLY) (b : U8) :
    ∃ c', checksum.Crc.Insts.Fictionet_codecParseBytewise.byte c b = ok c' ∧
      c'.state.bv = crcStep POLY.bv c.state.bv b.val := by
  obtain ⟨T, hT, hfull⟩ := tables_spec POLY
  obtain ⟨t0, ht0, ht0v⟩ := Library.ok_of_spec (Array.index_usize_spec T 0#usize (by scalar_tac))
  obtain ⟨i3, hi3, -, hi3v⟩ := Library.ok_of_spec
    (U32.ShiftRight_IScalar_spec c.state 8#i32 (by decide) (by decide))
  have hb : U32.bv (core.convert.num.FromU32U8.from b) = BitVec.ofNat 32 b.val := by
    rw [core.convert.num.FromU32U8.from_bv_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, U8.bv_toNat]
  let x := c.state ^^^ core.convert.num.FromU32U8.from b
  have hx : x.val % 256 = (c.state.bv ^^^ BitVec.ofNat 32 b.val).toNat % 256 := by
    rw [← hb, ← U32.bv_toNat]
    rfl
  refine ⟨{ state := t0[x.val % 256]! ^^^ i3 }, ?_, ?_⟩
  · unfold checksum.Crc.Insts.Fictionet_codecParseBytewise.byte
    simp only [hT, ht0, lift, bind_ok, entry_spec, hi3]
    rfl
  · show UScalar.bv (t0[x.val % 256]! ^^^ i3) = _
    rw [UScalar.bv_xor, hi3v, show (8#i32 : I32).toNat = 8 from rfl, crcStep_table _ _ _ b.hBounds,
      ht0v, val_get, hx]
    · congr 1
      rw [← hfull 0 (by decide) _ (by omega)]
      rfl

/-! ## Runs of bytes -/

/-- The register after the bytes `l`, one at a time from `s`. -/
def crcFold (p s : BitVec 32) (l : List U8) : BitVec 32 :=
  l.foldl (fun s b => crcStep p s b.val) s

theorem crcFold_append (p s : BitVec 32) (a b : List U8) :
    crcFold p s (a ++ b) = crcFold p (crcFold p s a) b := by
  simp only [crcFold, List.foldl_append]

theorem crcFold_map (p s : BitVec 32) (l : List U8) :
    crcFold p s l = (l.map (·.val)).foldl (crcStep p) s := by
  simp only [crcFold, List.foldl_map]

/-- `run`'s byte loop: the bytes from `pos` one at a time. -/
theorem run_loop1_spec {POLY : U32} (bytes : Slice U8) : ∀ (n : Nat) (pos : Usize)
    (c : checksum.Crc POLY), pos.val + n = bytes.val.length →
    ∃ c', checksum.Crc.Insts.Fictionet_codecParseBytewise.run_loop1 pos c bytes = ok c' ∧
      c'.state.bv = crcFold POLY.bv c.state.bv (bytes.val.drop pos.val) := by
  intro n
  induction n with
  | zero =>
    intro pos c hn
    refine ⟨c, ?_, ?_⟩
    · rw [checksum.Crc.Insts.Fictionet_codecParseBytewise.run_loop1, CodecMeaning.get_usize,
        List.getElem?_eq_none (by omega)]
      simp only [bind_ok]
    · rw [List.drop_of_length_le (by omega)]
      rfl
  | succ n ih =>
    intro pos c hn
    have hlt : pos.val < bytes.val.length := by omega
    obtain ⟨c1, hc1, hc1v⟩ := byte_spec c (bytes.val[pos.val])
    have hsat : (core.num.Usize.saturating_add pos 1#usize).val = pos.val + 1 := by
      rw [Library.usize_sat_add_val]
      have := bytes.property
      scalar_tac
    obtain ⟨c', hrec, hc'⟩ := ih (core.num.Usize.saturating_add pos 1#usize) c1 (by omega)
    refine ⟨c', ?_, ?_⟩
    · rw [checksum.Crc.Insts.Fictionet_codecParseBytewise.run_loop1, CodecMeaning.get_usize,
        List.getElem?_eq_getElem hlt]
      simp only [bind_ok, hc1, lift, hrec]
    · rw [hc', hsat, hc1v, List.drop_eq_getElem_cons hlt]
      rfl

/-- Every entry of `t` is table `k`'s. -/
def TableOk (p : BitVec 32) (t : Array U32 256#usize) (k : Nat) : Prop :=
  ∀ b < 256, (t[b]!).bv = table p k b

theorem wordBytes_le (a b c d : U8) :
    wordBytes (leNat [a, b, c, d]) 4 = [a.val, b.val, c.val, d.val] := by
  have ha : a.val < 256 := by scalar_tac
  have hb : b.val < 256 := by scalar_tac
  have hc : c.val < 256 := by scalar_tac
  have hd : d.val < 256 := by scalar_tac
  simp only [wordBytes, leNat, List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  simp only [Nat.pow_zero, Nat.pow_one, Nat.div_one]
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem leNat4_lt (a b c d : U8) : leNat [a, b, c, d] < 2 ^ 32 := by
  have ha : a.val < 256 := by scalar_tac
  have hb : b.val < 256 := by scalar_tac
  have hc : c.val < 256 := by scalar_tac
  have hd : d.val < 256 := by scalar_tac
  simp only [leNat]
  omega

theorem entry_table {p : BitVec 32} {t : Array U32 256#usize} {k : Nat} (ht : TableOk p t k)
    (x : U32) : UScalar.bv (t[x.val % 256]!) = table p k ((UScalar.bv x).toNat % 256) := by
  rw [UScalar.bv_toNat]
  exact ht _ (by omega)

theorem list8 {α : Type} (l : List α) (h : l.length = 8) :
    l = [l[0], l[1], l[2], l[3], l[4], l[5], l[6], l[7]] := by
  match l, h with
  | [_, _, _, _, _, _, _, _], _ => rfl

/-- `run`'s block loop: eight bytes at a time through the eight tables, while
eight are left. -/
theorem run_loop0_spec {p : BitVec 32} (t0 t1 t2 t3 t4 t5 t6 t7 : Array U32 256#usize)
    (h0 : TableOk p t0 0) (h1 : TableOk p t1 1) (h2 : TableOk p t2 2) (h3 : TableOk p t3 3)
    (h4 : TableOk p t4 4) (h5 : TableOk p t5 5) (h6 : TableOk p t6 6) (h7 : TableOk p t7 7)
    (bytes : Slice U8) : ∀ (n : Nat) (state : U32) (pos : Usize),
    pos.val + 8 * n ≤ bytes.val.length → bytes.val.length < pos.val + 8 * n + 8 →
    ∃ (state' : U32) (pos' : Usize),
      checksum.Crc.Insts.Fictionet_codecParseBytewise.run_loop0 bytes t0 t1 t2 t3 t4 t5 t6 t7
        state pos = ok (state', pos') ∧ pos'.val = pos.val + 8 * n ∧
      state'.bv = crcFold p state.bv ((bytes.val.drop pos.val).take (8 * n)) := by
  intro n
  induction n with
  | zero =>
    intro state pos _ hlt
    obtain ⟨o, ho, hov⟩ := Library.ok_of_spec (span_at_spec bytes pos 8#usize)
    cases o with
    | none =>
      refine ⟨state, pos, ?_, rfl, rfl⟩
      rw [checksum.Crc.Insts.Fictionet_codecParseBytewise.run_loop0, ho]
      simp only [bind_ok]
    | some _ =>
      exfalso
      have : pos.val + 8 ≤ bytes.val.length := hov.1
      scalar_tac
  | succ n ih =>
    intro state pos hle hlt
    obtain ⟨o, ho, hov⟩ := Library.ok_of_spec (span_at_spec bytes pos 8#usize)
    cases o with
    | none => exfalso; simp only at hov; scalar_tac
    | some block =>
    obtain ⟨hend, hblock⟩ := hov
    have hbl : block.val.length = 8 := by rw [hblock]; simp; scalar_tac
    have hb : ∀ k : Usize, (hk : k.val < 8) →
        checksum.byte_in block k = ok (block.val[k.val]'(by omega)) :=
      fun k hk => byte_in_spec block k (by omega)
    let w0 := core.num.U32.from_le_bytes (Array.make 4#usize
      [block.val[(0#usize : Usize).val]'(by scalar_tac), block.val[(1#usize : Usize).val]'(by scalar_tac), block.val[(2#usize : Usize).val]'(by scalar_tac), block.val[(3#usize : Usize).val]'(by scalar_tac)])
    let w1 := core.num.U32.from_le_bytes (Array.make 4#usize
      [block.val[(4#usize : Usize).val]'(by scalar_tac), block.val[(5#usize : Usize).val]'(by scalar_tac), block.val[(6#usize : Usize).val]'(by scalar_tac), block.val[(7#usize : Usize).val]'(by scalar_tac)])
    let low := w0 ^^^ state
    obtain ⟨i10, hi10, -, hi10v⟩ := Library.ok_of_spec
      (U32.ShiftRight_IScalar_spec low 8#i32 (by decide) (by decide))
    obtain ⟨i13, hi13, -, hi13v⟩ := Library.ok_of_spec
      (U32.ShiftRight_IScalar_spec low 16#i32 (by decide) (by decide))
    obtain ⟨i16, hi16, -, hi16v⟩ := Library.ok_of_spec
      (U32.ShiftRight_IScalar_spec low 24#i32 (by decide) (by decide))
    obtain ⟨i21, hi21, -, hi21v⟩ := Library.ok_of_spec
      (U32.ShiftRight_IScalar_spec w1 8#i32 (by decide) (by decide))
    obtain ⟨i24, hi24, -, hi24v⟩ := Library.ok_of_spec
      (U32.ShiftRight_IScalar_spec w1 16#i32 (by decide) (by decide))
    obtain ⟨i27, hi27, -, hi27v⟩ := Library.ok_of_spec
      (U32.ShiftRight_IScalar_spec w1 24#i32 (by decide) (by decide))
    let state1 := t7[low.val % 256]! ^^^ t6[i10.val % 256]! ^^^ t5[i13.val % 256]! ^^^
      t4[i16.val % 256]! ^^^ t3[w1.val % 256]! ^^^ t2[i21.val % 256]! ^^^
      t1[i24.val % 256]! ^^^ t0[i27.val % 256]!
    have hsat : (core.num.Usize.saturating_add pos 8#usize).val = pos.val + 8 := by
      rw [Library.usize_sat_add_val]
      have := bytes.property
      scalar_tac
    obtain ⟨state', pos', hrec, hpos', hstate'⟩ :=
      ih state1 (core.num.Usize.saturating_add pos 8#usize) (by omega) (by omega)
    refine ⟨state', pos', ?_, by omega, ?_⟩
    · have hi10' := hi10; have hi13' := hi13; have hi16' := hi16
      have hi21' := hi21; have hi24' := hi24; have hi27' := hi27
      simp only [low, w0, w1] at hi10' hi13' hi16' hi21' hi24' hi27'
      rw [checksum.Crc.Insts.Fictionet_codecParseBytewise.run_loop0, ho]
      simp only [bind_ok, hb 0#usize (by decide), hb 1#usize (by decide), hb 2#usize (by decide),
        hb 3#usize (by decide), hb 4#usize (by decide), hb 5#usize (by decide),
        hb 6#usize (by decide), hb 7#usize (by decide), lift, entry_spec, hi10', hi13', hi16',
        hi21', hi24', hi27']
      exact hrec
    · have htake : (bytes.val.drop pos.val).take (8 * (n + 1)) =
          block.val ++ (bytes.val.drop (pos.val + 8)).take (8 * n) := by
        rw [hblock, show 8 * (n + 1) = 8 + 8 * n by ring, List.take_add, List.drop_drop]
        congr 3
      rw [hstate', hsat, htake, crcFold_append]
      congr 1
      have hw0 : U32.bv w0 = BitVec.ofNat 32 (leNat [block.val[(0#usize : Usize).val]'(by scalar_tac),
          block.val[(1#usize : Usize).val]'(by scalar_tac), block.val[(2#usize : Usize).val]'(by scalar_tac),
          block.val[(3#usize : Usize).val]'(by scalar_tac)]) := by
        apply BitVec.eq_of_toNat_eq
        rw [U32.bv_toNat, u32_from_le_bytes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
        · rfl
        · exact leNat4_lt _ _ _ _
      have hw1 : U32.bv w1 = BitVec.ofNat 32 (leNat [block.val[(4#usize : Usize).val]'(by scalar_tac),
          block.val[(5#usize : Usize).val]'(by scalar_tac), block.val[(6#usize : Usize).val]'(by scalar_tac),
          block.val[(7#usize : Usize).val]'(by scalar_tac)]) := by
        apply BitVec.eq_of_toNat_eq
        rw [U32.bv_toNat, u32_from_le_bytes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
        · rfl
        · exact leNat4_lt _ _ _ _
      have hlow : UScalar.bv low = U32.bv w0 ^^^ state.bv := UScalar.bv_xor _ _
      have e8 : (8#i32 : I32).toNat = 8 := rfl
      have e16 : (16#i32 : I32).toNat = 16 := rfl
      have e24 : (24#i32 : I32).toNat = 24 := rfl
      show UScalar.bv state1 = _
      simp only [state1, UScalar.bv_xor]
      rw [entry_table h7, entry_table h6, entry_table h5, entry_table h4, entry_table h3,
        entry_table h2, entry_table h1, entry_table h0, hi10v, hi13v, hi16v, hi21v, hi24v, hi27v,
        e8, e16, e24, hlow]
      have hlow' : U32.bv low = U32.bv w0 ^^^ state.bv := UScalar.bv_xor _ _
      rw [hlow', block_steps p (table p) (fun _ _ => rfl) state.bv (U32.bv w0) (U32.bv w1)]
      rw [hw0, hw1, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (leNat4_lt _ _ _ _),
        Nat.mod_eq_of_lt (leNat4_lt _ _ _ _), wordBytes_le, wordBytes_le, crcFold_map]
      conv => rhs; rw [list8 block.val hbl]
      rfl

theorem table_ok {p : BitVec 32} (T : Array (Array U32 256#usize) 8#usize)
    (hT : ∀ k < 8, RowFull p T k 256) (k : Nat) (hk : k < 8) :
    TableOk p (T.val[k]'(by simp; omega)) k := by
  rw [val_get]
  exact hT k hk

/-- `run` takes every byte of the run, one at a time as `byte` would:
the register ends at `crcFold` of them. -/
theorem run_spec {POLY : U32} (c : checksum.Crc POLY) (bytes : Slice U8) :
    ∃ c', checksum.Crc.Insts.Fictionet_codecParseBytewise.run c bytes = ok (Slice.len bytes, c') ∧
      c'.state.bv = crcFold POLY.bv c.state.bv bytes.val := by
  obtain ⟨T, hT, hfull⟩ := tables_spec POLY
  have hix : ∀ k : Usize, (hk : k.val < 8) → ∃ t, T.index_usize k = ok t ∧ TableOk POLY.bv t k.val :=
    fun k hk => by
      obtain ⟨x, hx, hxv⟩ := Library.ok_of_spec (Array.index_usize_spec T k (by simp; omega))
      exact ⟨x, hx, by rw [hxv]; exact table_ok T hfull k.val hk⟩
  obtain ⟨t0, ht0, g0⟩ := hix 0#usize (by decide)
  obtain ⟨t1, ht1, g1⟩ := hix 1#usize (by decide)
  obtain ⟨t2, ht2, g2⟩ := hix 2#usize (by decide)
  obtain ⟨t3, ht3, g3⟩ := hix 3#usize (by decide)
  obtain ⟨t4, ht4, g4⟩ := hix 4#usize (by decide)
  obtain ⟨t5, ht5, g5⟩ := hix 5#usize (by decide)
  obtain ⟨t6, ht6, g6⟩ := hix 6#usize (by decide)
  obtain ⟨t7, ht7, g7⟩ := hix 7#usize (by decide)
  obtain ⟨state', pos', h0, hpos, hstate⟩ := run_loop0_spec (p := POLY.bv)
    t0 t1 t2 t3 t4 t5 t6 t7 g0 g1 g2 g3 g4 g5 g6 g7
    bytes (bytes.val.length / 8) c.state 0#usize (by simp; omega) (by simp; omega)
  obtain ⟨c', h1, hc'⟩ := run_loop1_spec (POLY := POLY) bytes (bytes.val.length - pos'.val) pos'
    { state := state' } (by simp at hpos; omega)
  refine ⟨c', ?_, ?_⟩
  · unfold checksum.Crc.Insts.Fictionet_codecParseBytewise.run
    simp only [hT, bind_ok, ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, h0, uncurry_apply_pair, h1]
  · rw [hc']
    show crcFold POLY.bv state'.bv _ = _
    have hz : (0#usize : Usize).val = 0 := rfl
    rw [hstate, ← crcFold_append, hpos, hz, List.drop_zero, Nat.zero_add, List.take_append_drop]

end CodecMeaning.Crc
