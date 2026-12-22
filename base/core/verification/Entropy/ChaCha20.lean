module

public import Entropy.Ops
import all FictionetCore.Groups.entropy_ChaCha20_Insts_Fictionet_coreEntropyGenerator_block_loop0_body
import all FictionetCore.Groups.entropy_double_round
import all FictionetCore.Groups.entropy_quarter_round

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_core
open TableProofs (ok_of_spec)
open EntropyFacts

namespace EntropyProofs

open EntropySpec (Generator Seed keystreamLength)
variable {G : Type}

/-! ## ChaCha20 (RFC 8439 2.1 to 2.3, Bernstein's counter layout) -/

/-- A Rust `u32` as the `UInt32` the crypto spec computes with. -/
def uint32Of (x : U32) : UInt32 := UInt32.ofBitVec x.bv

/-- A ChaCha20 state as the crypto spec's array of words. -/
def stateOf (s : Std.Array U32 16#usize) : _root_.Array UInt32 := (s.val.map uint32Of).toArray

/-- `wrapping_add` is `UInt32` addition. -/
theorem uint32Of_wrapping_add (x y : U32) : uint32Of (core.num.U32.wrapping_add x y) = uint32Of x + uint32Of y := rfl

/-- `^` is `UInt32` exclusive or. -/
theorem uint32Of_xor (x y : U32) : uint32Of (x ^^^ y) = uint32Of x ^^^ uint32Of y := rfl

/-- `rotate_left` by 1 to 31 is the crypto spec's rotation. -/
theorem uint32Of_rotate_left (x r : U32) (h0 : 0 < r.val) (h : r.val < 32) :
    uint32Of (core.num.U32.rotate_left x r) =
      (uint32Of x <<< uint32Of r) ||| (uint32Of x >>> (32 - uint32Of r)) := by
  apply UInt32.toBitVec_inj.mp
  simp only [uint32Of, core.num.U32.rotate_left, UScalar.rotate_left, UInt32.toBitVec_or,
    UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight, UInt32.toBitVec_sub]
  rw [BitVec.rotateLeft_def]
  have hr : r.bv.toNat = r.val := rfl
  rw [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq']
  show (x.bv <<< _ ||| x.bv >>> _) = _
  simp only [UScalarTy.U32_numBits_eq, BitVec.toNat_umod, BitVec.toNat_sub, hr]
  congr 2
  simp
  omega

/-- Reading an array inside its bounds. -/
theorem index_ok {α : Type} {n : Usize} (s : Std.Array α n) (i : Usize) (h : i.val < n.val) :
    Std.Array.index_usize s i = ok (s.val[i.val]'(by simp; omega)) := by
  have hl : i.val < s.val.length := by simp; omega
  simp [Std.Array.index_usize, List.getElem?_eq_getElem hl]

/-- Writing an array inside its bounds. -/
theorem update_ok {α : Type} {n : Usize} (s : Std.Array α n) (i : Usize) (x : α)
    (h : i.val < n.val) : Std.Array.update s i x = ok (s.set i x) := by
  have hl : i.val < s.val.length := by simp; omega
  simp [Std.Array.update, List.getElem?_eq_getElem hl, Std.Array.set]

theorem uint32Of_rotate_left_16 (x : U32) : uint32Of (core.num.U32.rotate_left x 16#u32) =
    (uint32Of x <<< 16) ||| (uint32Of x >>> (32 - 16)) := uint32Of_rotate_left x 16#u32 (by decide) (by decide)
theorem uint32Of_rotate_left_12 (x : U32) : uint32Of (core.num.U32.rotate_left x 12#u32) =
    (uint32Of x <<< 12) ||| (uint32Of x >>> (32 - 12)) := uint32Of_rotate_left x 12#u32 (by decide) (by decide)
theorem uint32Of_rotate_left_8 (x : U32) : uint32Of (core.num.U32.rotate_left x 8#u32) =
    (uint32Of x <<< 8) ||| (uint32Of x >>> (32 - 8)) := uint32Of_rotate_left x 8#u32 (by decide) (by decide)
theorem uint32Of_rotate_left_7 (x : U32) : uint32Of (core.num.U32.rotate_left x 7#u32) =
    (uint32Of x <<< 7) ||| (uint32Of x >>> (32 - 7)) := uint32Of_rotate_left x 7#u32 (by decide) (by decide)

theorem quarter_round_spec (s : Std.Array U32 16#usize) (a b c d : Usize)
    (ha : a.val < 16) (hb : b.val < 16) (hc : c.val < 16) (hd : d.val < 16)
    (hab : a.val ≠ b.val) (hac : a.val ≠ c.val) (had : a.val ≠ d.val)
    (hbc : b.val ≠ c.val) (hbd : b.val ≠ d.val) (hcd : c.val ≠ d.val) :
    ∃ s', entropy.quarter_round s a b c d = ok s' ∧
      stateOf s' = CryptoSpec.chachaQuarter (stateOf s) a.val b.val c.val d.val := by
  unfold entropy.quarter_round
  simp only [index_ok (n := 16#usize) _ _ ha, index_ok (n := 16#usize) _ _ hb, index_ok (n := 16#usize) _ _ hc, index_ok (n := 16#usize) _ _ hd, lift, bind_ok,
    update_ok (n := 16#usize) _ _ _ ha, update_ok (n := 16#usize) _ _ _ hb, update_ok (n := 16#usize) _ _ _ hc, update_ok (n := 16#usize) _ _ _ hd]
  refine ⟨_, rfl, ?_⟩
  have hl : s.val.length = 16 := by simp
  have ea : (stateOf s).getD a.val 0 = uint32Of s.val[a.val] := by
    simp [stateOf, Array.getD_eq_getD_getElem?, List.getElem?_eq_getElem (show a.val < s.val.length by omega)]
  have eb : (stateOf s).getD b.val 0 = uint32Of s.val[b.val] := by
    simp [stateOf, Array.getD_eq_getD_getElem?, List.getElem?_eq_getElem (show b.val < s.val.length by omega)]
  have ec : (stateOf s).getD c.val 0 = uint32Of s.val[c.val] := by
    simp [stateOf, Array.getD_eq_getD_getElem?, List.getElem?_eq_getElem (show c.val < s.val.length by omega)]
  have ed : (stateOf s).getD d.val 0 = uint32Of s.val[d.val] := by
    simp [stateOf, Array.getD_eq_getD_getElem?, List.getElem?_eq_getElem (show d.val < s.val.length by omega)]
  simp only [CryptoSpec.chachaQuarter, ea, eb, ec, ed]
  simp only [Std.Array.set_val_eq, List.getElem_set, Ne.symm hab, Ne.symm hac, Ne.symm had,
    Ne.symm hbc, Ne.symm hbd, Ne.symm hcd, hab, hac, had, hbc, hbd, hcd, ite_false, ite_true]
  apply Array.ext
  · simp [stateOf]
  · intro j h1 h2
    simp only [stateOf, Std.Array.set_val_eq, List.getElem_toArray, List.getElem_map, List.getElem_set,
      Array.set!_eq_setIfInBounds]
    by_cases jd : d.val = j
    · subst jd; simp [hbd, hcd, uint32Of_wrapping_add, uint32Of_xor, uint32Of_rotate_left_16, uint32Of_rotate_left_12, uint32Of_rotate_left_8]
    by_cases jc : c.val = j
    · subst jc; simp [hbc, Ne.symm hcd, uint32Of_wrapping_add, uint32Of_xor, uint32Of_rotate_left_16, uint32Of_rotate_left_12, uint32Of_rotate_left_8]
    by_cases jb : b.val = j
    · simp [jb, jc, jd, uint32Of_wrapping_add, uint32Of_xor, uint32Of_rotate_left_16, uint32Of_rotate_left_12, uint32Of_rotate_left_8, uint32Of_rotate_left_7]
    by_cases ja : a.val = j
    · simp [ja, jb, jc, jd, uint32Of_wrapping_add, uint32Of_xor, uint32Of_rotate_left_16, uint32Of_rotate_left_12]
    simp [ja, jb, jc, jd]

/-- The spec's double round: the `double` of `CryptoSpec.chachaBlock`. -/
def chachaDouble (s : _root_.Array UInt32) : _root_.Array UInt32 :=
  let s := CryptoSpec.chachaQuarter s 0 4 8 12
  let s := CryptoSpec.chachaQuarter s 1 5 9 13
  let s := CryptoSpec.chachaQuarter s 2 6 10 14
  let s := CryptoSpec.chachaQuarter s 3 7 11 15
  let s := CryptoSpec.chachaQuarter s 0 5 10 15
  let s := CryptoSpec.chachaQuarter s 1 6 11 12
  let s := CryptoSpec.chachaQuarter s 2 7 8 13
  CryptoSpec.chachaQuarter s 3 4 9 14

theorem double_round_spec (s : Std.Array U32 16#usize) :
    ∃ s', entropy.double_round s = ok s' ∧ stateOf s' = chachaDouble (stateOf s) := by
  obtain ⟨s1, h1, e1⟩ := quarter_round_spec s 0#usize 4#usize 8#usize 12#usize
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨s2, h2, e2⟩ := quarter_round_spec s1 1#usize 5#usize 9#usize 13#usize
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨s3, h3, e3⟩ := quarter_round_spec s2 2#usize 6#usize 10#usize 14#usize
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨s4, h4, e4⟩ := quarter_round_spec s3 3#usize 7#usize 11#usize 15#usize
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨s5, h5, e5⟩ := quarter_round_spec s4 0#usize 5#usize 10#usize 15#usize
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨s6, h6, e6⟩ := quarter_round_spec s5 1#usize 6#usize 11#usize 12#usize
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨s7, h7, e7⟩ := quarter_round_spec s6 2#usize 7#usize 8#usize 13#usize
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨s8, h8, e8⟩ := quarter_round_spec s7 3#usize 4#usize 9#usize 14#usize
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  refine ⟨s8, by simp only [entropy.double_round, h1, h2, h3, h4, h5, h6, h7, h8, bind_ok], ?_⟩
  simp only [e8, e7, e6, e5, e4, e3, e2, e1, chachaDouble]
  simp

/-- The loop of the 20 rounds: from round `r` on, `10 - r` double rounds. -/
theorem chacha20_block_loop1_spec :
    ∀ (k : Nat) (s : Std.Array U32 16#usize) (r : I32), 0 ≤ r.val → r.val + k = 10 →
      ∃ s', entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop1 s r = ok s' ∧
        stateOf s' = chachaDouble^[k] (stateOf s) := by
  intro k
  induction k with
  | zero =>
    intro s r _ hk
    have hn : ¬ r < 10#i32 := by rw [IScalar.lt_equiv]; simp; omega
    refine ⟨s, ?_, rfl⟩
    unfold entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop1
    rw [loop]
    simp [entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop1.body, hn]
  | succ k ih =>
    intro s r h0 hk
    have hy : r < 10#i32 := by rw [IScalar.lt_equiv]; simp; omega
    obtain ⟨s1, h1, e1⟩ := double_round_spec s
    obtain ⟨r1, hr1, hr1v⟩ := TableProofs.ok_of_spec (I32.add_spec (x := r) (y := 1#i32)
      (by scalar_tac) (by scalar_tac))
    obtain ⟨s', h', e'⟩ := ih s1 r1 (by simp [hr1v]; omega) (by simp [hr1v]; omega)
    refine ⟨s', ?_, by rw [e', e1, Function.iterate_succ_apply]⟩
    unfold entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop1
    rw [loop]
    simp only [entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop1.body, hy,
      ↓reduceIte, h1, hr1, bind_ok]
    unfold entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop1 at h'
    exact h'

/-- A `u32` is the `UInt32` of its value. -/
theorem uint32Of_eq_ofNat (x : U32) : uint32Of x = UInt32.ofNat x.val := by
  apply UInt32.toBitVec_inj.mp
  show x.bv = BitVec.ofNat 32 x.bv.toNat
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt x.bv.isLt).symm

/-- Word `j` of the key, as `CryptoSpec.chachaBlock` reads it. -/
def keyWord (seed : Std.Array U8 32#usize) (j : Nat) : UInt32 :=
  CryptoSpec.leWord ((seed.val.drop (4 * j)).take 4)

/-- Four bytes from `4 j`. -/
theorem take_four_drop (l : List U8) (j : Nat) (h : 4 * j + 4 ≤ l.length) :
    (l.drop (4 * j)).take 4 =
      [l[4 * j]'(by omega), l[4 * j + 1]'(by omega), l[4 * j + 2]'(by omega), l[4 * j + 3]'(by omega)] := by
  apply List.ext_getElem
  · simp; omega
  · intro k h1 h2
    simp only [List.length_cons, List.length_nil] at h2
    simp only [List.getElem_take, List.getElem_drop]
    obtain h | h | h | h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    all_goals subst h; rfl

/-- The key loop: from word `i` on, state word `4 + j` is key word `j`. -/
theorem chacha20_block_loop0_spec (seed : Std.Array U8 32#usize) :
    ∀ (k : Nat) (init : Std.Array U32 16#usize) (i : Usize), i.val + k = 8 →
      ∃ init', entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop0 seed init i =
          ok init' ∧
        ∀ t (ht : t < 16), uint32Of (init'.val[t]'(by simp; omega)) =
          if 4 + i.val ≤ t ∧ t < 12 then keyWord seed (t - 4)
          else uint32Of (init.val[t]'(by simp; omega)) := by
  have hs : seed.val.length = 32 := by simp
  intro k
  induction k with
  | zero =>
    intro init i hk
    have hn : ¬ i < 8#usize := by rw [UScalar.lt_equiv]; simp; omega
    refine ⟨init, ?_, fun t ht => by simp; omega⟩
    unfold entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop0
    rw [loop]
    simp [entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop0.body, hn]
  | succ k ih =>
    intro init i hk
    have hi : i.val < 8 := by omega
    have hy : i < 8#usize := by rw [UScalar.lt_equiv]; simpa using hi
    obtain ⟨at4, h1, v1⟩ := TableProofs.ok_of_spec (Usize.mul_spec (x := 4#usize) (y := i) (by scalar_tac))
    simp only [show (4#usize).val = 4 from rfl] at v1
    obtain ⟨a1, ha1, va1⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := at4) (y := 1#usize) (by scalar_tac))
    obtain ⟨a2, ha2, va2⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := at4) (y := 2#usize) (by scalar_tac))
    obtain ⟨a3, ha3, va3⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := at4) (y := 3#usize) (by scalar_tac))
    simp only [show (1#usize).val = 1 from rfl, show (2#usize).val = 2 from rfl,
      show (3#usize).val = 3 from rfl] at va1 va2 va3
    set b0 := seed.val[4 * i.val]'(by omega) with hb0
    set b1 := seed.val[4 * i.val + 1]'(by omega) with hb1
    set b2 := seed.val[4 * i.val + 2]'(by omega) with hb2
    set b3 := seed.val[4 * i.val + 3]'(by omega) with hb3
    have r0 : Std.Array.index_usize seed at4 = ok b0 := by
      rw [index_ok seed at4 (show at4.val < 32 by omega)]; simp [hb0, v1]
    have r1 : Std.Array.index_usize seed a1 = ok b1 := by
      rw [index_ok seed a1 (show a1.val < 32 by omega)]; simp [hb1, va1, v1]
    have r2 : Std.Array.index_usize seed a2 = ok b2 := by
      rw [index_ok seed a2 (show a2.val < 32 by omega)]; simp [hb2, va2, v1]
    have r3 : Std.Array.index_usize seed a3 = ok b3 := by
      rw [index_ok seed a3 (show a3.val < 32 by omega)]; simp [hb3, va3, v1]
    have c0 : (UScalar.cast .U32 b0).val = b0.val := by simp
    have c1 : (UScalar.cast .U32 b1).val = b1.val := by simp
    have c2 : (UScalar.cast .U32 b2).val = b2.val := by simp
    have c3 : (UScalar.cast .U32 b3).val = b3.val := by simp
    have l0 : b0.val < 256 := by scalar_tac
    have l1 : b1.val < 256 := by scalar_tac
    have l2 : b2.val < 256 := by scalar_tac
    have l3 : b3.val < 256 := by scalar_tac
    obtain ⟨i6, e6, v6⟩ := TableProofs.ok_of_spec (U32.mul_spec (x := UScalar.cast .U32 b1) (y := 256#u32)
      (by simp only [c1]; simp [U32.max, U32.numBits]; omega))
    obtain ⟨i7, e7, v7⟩ := TableProofs.ok_of_spec (U32.add_spec (x := UScalar.cast .U32 b0) (y := i6)
      (by simp only [c0, v6, c1]; simp [U32.max, U32.numBits]; omega))
    obtain ⟨i11, e11, v11⟩ := TableProofs.ok_of_spec (U32.mul_spec (x := UScalar.cast .U32 b2) (y := 65536#u32)
      (by simp only [c2]; simp [U32.max, U32.numBits]; omega))
    obtain ⟨i12, e12, v12⟩ := TableProofs.ok_of_spec (U32.add_spec (x := i7) (y := i11)
      (by simp only [v7, c0, v6, c1, v11, c2]; simp [U32.max, U32.numBits]; omega))
    obtain ⟨i16, e16, v16⟩ := TableProofs.ok_of_spec (U32.mul_spec (x := UScalar.cast .U32 b3)
      (y := 16777216#u32) (by simp only [c3]; simp [U32.max, U32.numBits]; omega))
    obtain ⟨i17, e17, v17⟩ := TableProofs.ok_of_spec (U32.add_spec (x := i12) (y := i16)
      (by simp only [v12, v7, c0, v6, c1, v11, c2, v16, c3]; simp [U32.max, U32.numBits]; omega))
    obtain ⟨i18, e18, v18⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := 4#usize) (y := i) (by scalar_tac))
    simp only [show (4#usize).val = 4 from rfl] at v18
    obtain ⟨i19, e19, v19⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    simp only [show (1#usize).val = 1 from rfl] at v19
    have hu : Std.Array.update init i18 i17 = ok (init.set i18 i17) :=
      update_ok init i18 i17 (show i18.val < 16 by omega)
    obtain ⟨init', h', e'⟩ := ih (init.set i18 i17) i19 (by omega)
    refine ⟨init', ?_, ?_⟩
    · have hbody : entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop0.body seed init i =
          ok (ControlFlow.cont (init.set i18 i17, i19)) := by
        simp only [entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop0.body, hy,
          ↓reduceIte, h1, r0, r1, r2, r3, ha1, ha2, ha3, lift, from_u8, bind_ok, e6, e7, e11, e12, e16, e17,
          e18, hu, e19]
      unfold entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop0
      rw [loop]
      simp only [hbody, bind_ok]
      unfold entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop0 at h'
      exact h'
    · intro t ht
      rw [e' t ht]
      simp only [Std.Array.set_val_eq, List.getElem_set, v18, v19]
      by_cases hti : t = 4 + i.val
      · subst hti
        have hw : uint32Of i17 = keyWord seed i.val := by
          rw [uint32Of_eq_ofNat, keyWord, take_four_drop seed.val i.val (by omega), CryptoSpec.leWord]
          simp only [v17, v12, v7, c0, v6, c1, v11, c2, v16, c3, Wire.leNat, ← hb0, ← hb1, ← hb2, ← hb3,
            show (256#u32).val = 256 from rfl, show (65536#u32).val = 65536 from rfl,
            show (16777216#u32).val = 16777216 from rfl]
          show UInt32.ofNat _ = UInt32.ofNat _
          congr 1
          omega
        simp [hw, show 4 + i.val < 12 by omega]
      · have : ¬ (4 + i.val = t) := fun h => hti h.symm
        simp only [this, ↓reduceIte]
        by_cases hr : 4 + (i.val + 1) ≤ t ∧ t < 12
        · simp only [hr, and_self, ↓reduceIte]
          have : 4 + i.val ≤ t ∧ t < 12 := ⟨by omega, hr.2⟩
          simp [this]
        · simp only [hr, ↓reduceIte]
          have : ¬ (4 + i.val ≤ t ∧ t < 12) := by omega
          simp [this]

/-- The output loop: from word `i` on, bytes `4 i` to 63 are the words of
`state + init`, little-endian. -/
theorem chacha20_block_loop2_spec (init state : Std.Array U32 16#usize) :
    ∀ (k : Nat) (out : Std.Array U8 64#usize) (i : Usize), i.val + k = 16 →
      ∃ out', entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop2 init state out i =
          ok out' ∧
        ∀ t (ht : t < 64), out'.val[t]'(by simp; omega) =
          if 4 * i.val ≤ t then
            Wire.byte ((core.num.U32.wrapping_add (state.val[t / 4]'(by simp; omega))
              (init.val[t / 4]'(by simp; omega))).val / 256 ^ (t % 4))
          else out.val[t]'(by simp; omega) := by
  intro k
  induction k with
  | zero =>
    intro out i hk
    have hn : ¬ i < 16#usize := by rw [UScalar.lt_equiv]; simp; omega
    refine ⟨out, ?_, fun t ht => by simp; omega⟩
    unfold entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop2
    rw [loop]
    simp [entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop2.body, hn]
  | succ k ih =>
    intro out i hk
    have hi : i.val < 16 := by omega
    have hy : i < 16#usize := by rw [UScalar.lt_equiv]; simpa using hi
    set w := core.num.U32.wrapping_add (state.val[i.val]'(by simp; omega))
      (init.val[i.val]'(by simp; omega)) with hw
    have rs : Std.Array.index_usize state i = ok (state.val[i.val]'(by simp; omega)) :=
      index_ok state i (show i.val < 16 by omega)
    have ri : Std.Array.index_usize init i = ok (init.val[i.val]'(by simp; omega)) :=
      index_ok init i (show i.val < 16 by omega)
    obtain ⟨at4, h1, v1⟩ := TableProofs.ok_of_spec (Usize.mul_spec (x := 4#usize) (y := i) (by scalar_tac))
    simp only [show (4#usize).val = 4 from rfl] at v1
    obtain ⟨a1, ha1, va1⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := at4) (y := 1#usize) (by scalar_tac))
    obtain ⟨a2, ha2, va2⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := at4) (y := 2#usize) (by scalar_tac))
    obtain ⟨a3, ha3, va3⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := at4) (y := 3#usize) (by scalar_tac))
    simp only [show (1#usize).val = 1 from rfl, show (2#usize).val = 2 from rfl,
      show (3#usize).val = 3 from rfl] at va1 va2 va3
    obtain ⟨w8, e8, v8, -⟩ := TableProofs.ok_of_spec (U32.ShiftRight_IScalar_spec w 8#i32 (by decide) (by decide))
    obtain ⟨w16, e16, v16, -⟩ := TableProofs.ok_of_spec (U32.ShiftRight_IScalar_spec w 16#i32 (by decide) (by decide))
    obtain ⟨w24, e24, v24, -⟩ := TableProofs.ok_of_spec (U32.ShiftRight_IScalar_spec w 24#i32 (by decide) (by decide))
    obtain ⟨i13, e13, v13⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    simp only [show (1#usize).val = 1 from rfl] at v13
    set o1 := out.set at4 (UScalar.cast .U8 w) with ho1
    set o2 := o1.set a1 (UScalar.cast .U8 w8) with ho2
    set o3 := o2.set a2 (UScalar.cast .U8 w16) with ho3
    set o4 := o3.set a3 (UScalar.cast .U8 w24) with ho4
    have u1 : Std.Array.update out at4 (UScalar.cast .U8 w) = ok o1 := update_ok _ _ _ (show at4.val < 64 by omega)
    have u2 : Std.Array.update o1 a1 (UScalar.cast .U8 w8) = ok o2 := update_ok _ _ _ (show a1.val < 64 by omega)
    have u3 : Std.Array.update o2 a2 (UScalar.cast .U8 w16) = ok o3 := update_ok _ _ _ (show a2.val < 64 by omega)
    have u4 : Std.Array.update o3 a3 (UScalar.cast .U8 w24) = ok o4 := update_ok _ _ _ (show a3.val < 64 by omega)
    obtain ⟨out', h', e'⟩ := ih o4 i13 (by omega)
    refine ⟨out', ?_, ?_⟩
    · have hbody : entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop2.body init state out i =
          ok (ControlFlow.cont (o4, i13)) := by
        simp only [entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop2.body, hy,
          ↓reduceIte, rs, ri, lift, bind_ok, h1, ha1, ha2, ha3, e8, e16, e24, e13, u1, u2, u3, u4, ← hw]
      unfold entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop2
      rw [loop]
      simp only [hbody, bind_ok]
      unfold entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop2 at h'
      exact h'
    · intro t ht
      rw [e' t ht, v13]
      by_cases hlo : 4 * (i.val + 1) ≤ t
      · have : 4 * i.val ≤ t := by omega
        simp [hlo, this]
      · simp only [hlo, ↓reduceIte]
        have hbyte : ∀ (x : U32) (n : Nat), x.val = w.val / 256 ^ n →
            UScalar.cast .U8 x = Wire.byte (w.val / 256 ^ n) := by
          intro x n hx
          apply UScalar.eq_of_val_eq
          rw [Wire.byte_val, ← hx]
          simp
        by_cases hge : 4 * i.val ≤ t
        · simp only [hge, ↓reduceIte]
          have hq : t / 4 = i.val := by omega
          simp only [hq, ← hw]
          simp only [ho4, ho3, ho2, ho1, Std.Array.set_val_eq, List.getElem_set, v1, va1, va2, va3]
          obtain h | h | h | h : t = 4 * i.val ∨ t = 4 * i.val + 1 ∨ t = 4 * i.val + 2 ∨
              t = 4 * i.val + 3 := by omega
          · subst h
            simp only [show 4 * i.val + 3 ≠ 4 * i.val by omega, show 4 * i.val + 2 ≠ 4 * i.val by omega,
              show 4 * i.val + 1 ≠ 4 * i.val by omega, ↓reduceIte]
            simp only [Nat.mul_mod_right, pow_zero, Nat.div_one]
            simpa using hbyte w 0 (by simp)
          · subst h
            simp only [show 4 * i.val + 3 ≠ 4 * i.val + 1 by omega,
              show 4 * i.val + 2 ≠ 4 * i.val + 1 by omega, ↓reduceIte]
            rw [show (4 * i.val + 1) % 4 = 1 by omega]
            exact hbyte w8 1 (by rw [v8, Nat.shiftRight_eq_div_pow]; rfl)
          · subst h
            simp only [show 4 * i.val + 3 ≠ 4 * i.val + 2 by omega, ↓reduceIte]
            rw [show (4 * i.val + 2) % 4 = 2 by omega]
            exact hbyte w16 2 (by rw [v16, Nat.shiftRight_eq_div_pow]; rfl)
          · subst h
            simp only [↓reduceIte]
            rw [show (4 * i.val + 3) % 4 = 3 by omega]
            exact hbyte w24 3 (by rw [v24, Nat.shiftRight_eq_div_pow]; rfl)
        · simp only [hge, ↓reduceIte]
          simp only [ho4, ho3, ho2, ho1, Std.Array.set_val_eq, List.getElem_set, v1, va1, va2, va3]
          simp only [show ¬ (4 * i.val + 3 = t) by omega, show ¬ (4 * i.val + 2 = t) by omega,
            show ¬ (4 * i.val + 1 = t) by omega, show ¬ (4 * i.val = t) by omega, ↓reduceIte]

/-- The initial state of `CryptoSpec.chachaBlock`. -/
def chachaInit (key : Wire.Bytes) (counter : Nat) (nonce : Wire.Bytes) : _root_.Array UInt32 :=
  let words := fun (l : Wire.Bytes) (n : Nat) =>
    (List.range n).map fun i => CryptoSpec.leWord ((l.drop (4 * i)).take 4)
  #[0x61707865, 0x3320646e, 0x79622d32, 0x6b206574] ++ (words key 8).toArray ++
    #[counter.toUInt32] ++ (words nonce 3).toArray

/-- A fold over `range n` that ignores the index is `n` iterations. -/
theorem foldl_range_eq_iterate {α : Type} (f : α → α) (n : Nat) (x : α) :
    (List.range n).foldl (fun s _ => f s) x = f^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, ih, Function.iterate_succ_apply']; rfl

/-- `CryptoSpec.chachaBlock`: 20 rounds from `chachaInit`, the input state
added, written little-endian. -/
theorem chachaBlock_eq (key : Wire.Bytes) (counter : Nat) (nonce : Wire.Bytes) :
    CryptoSpec.chachaBlock key counter nonce =
      (List.range 16).flatMap fun i =>
        Wire.leBytes 4 (((chachaDouble^[10] (chachaInit key counter nonce)).getD i 0 +
          (chachaInit key counter nonce).getD i 0).toNat) := by
  simp only [CryptoSpec.chachaBlock]
  rw [foldl_range_eq_iterate]
  rfl

/-- Byte `t` of pieces of four bytes each is byte `t % 4` of piece `t / 4`. -/
theorem getElem_flatMap_four {α : Type} (g : Nat → List α) (hg : ∀ i, (g i).length = 4) :
    ∀ (n t : Nat) (h : t < ((List.range n).flatMap g).length),
      ((List.range n).flatMap g)[t] = (g (t / 4))[t % 4]'(by rw [hg]; omega) := by
  have hlen : ∀ n, ((List.range n).flatMap g).length = 4 * n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.flatMap_append]; simp [ih, hg]; ring
  intro n
  induction n with
  | zero => intro t h; simp at h
  | succ n ih =>
    intro t h
    have hl := hlen n
    have ht' : t < 4 * (n + 1) := by rw [hlen] at h; exact h
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil] at h ⊢
    by_cases ht : t < 4 * n
    · rw [List.getElem_append_left (by omega), ih t (by omega)]
    · rw [List.getElem_append_right (by omega)]
      have hq : t / 4 = n := by omega
      simp only [hq, hl]
      congr 1
      omega

/-- Byte `i` of a little-endian number. -/
theorem leBytes_getElem (w n i : Nat) (h : i < (Wire.leBytes w n).length) :
    (Wire.leBytes w n)[i] = Wire.byte (n / 256 ^ i) := by
  have := Wire.leBytes_getElem? w n i (by simpa using h)
  rw [List.getElem?_eq_getElem h] at this
  exact Option.some.inj this

/-- The crypto spec's word of four little-endian bytes of `x`. -/
theorem leWord_leBytes (x : Nat) :
    CryptoSpec.leWord (Wire.leBytes 4 x) = UInt32.ofNat (x % 4294967296) := by
  simp only [CryptoSpec.leWord, Wire.leNat_leBytes]
  rfl

/-- The value of a `u32` as a `UInt32`. -/
theorem toNat_uint32Of (x : U32) : (uint32Of x).toNat = x.val := rfl

/-- Word `i` of a state, as the crypto spec reads it. -/
theorem getD_stateOf (s : Std.Array U32 16#usize) (i : Nat) (h : i < 16) :
    (stateOf s).getD i 0 = uint32Of (s.val[i]'(by simp; omega)) := by
  simp [stateOf, Array.getD_eq_getD_getElem?, List.getElem?_eq_getElem (show i < s.val.length by simp; omega)]

/-- `ChaCha20::block`: the spec generator's block for the seed and counter. -/
theorem chacha20_block_spec (seed : Std.Array U8 32#usize) (counter : U64) :
    ∃ out, entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block () seed counter = ok out ∧
      out.val = CryptoSpec.chachaBlock seed.val (counter.val % 2 ^ 32)
        (Wire.leBytes 4 (counter.val / 2 ^ 32) ++ Wire.leBytes 8 0) := by
  set z := Std.Array.repeat 16#usize 0#u32 with hz
  have hzl : z.val.length = 16 := by simp
  set i1 := z.set 0#usize 1634760805#u32
  set i2 := i1.set 1#usize 857760878#u32
  set i3 := i2.set 2#usize 2036477234#u32
  set i4 := i3.set 3#usize 1797285236#u32
  have u1 : Std.Array.update z 0#usize 1634760805#u32 = ok i1 := update_ok _ _ _ (by simp)
  have u2 : Std.Array.update i1 1#usize 857760878#u32 = ok i2 := update_ok _ _ _ (by simp)
  have u3 : Std.Array.update i2 2#usize 2036477234#u32 = ok i3 := update_ok _ _ _ (by simp)
  have u4 : Std.Array.update i3 3#usize 1797285236#u32 = ok i4 := update_ok _ _ _ (by simp)
  obtain ⟨k4, hk4, ek4⟩ := chacha20_block_loop0_spec seed 8 i4 0#usize (by simp)
  set lo := UScalar.cast .U32 counter with hlo
  obtain ⟨sh, esh, vsh, -⟩ := TableProofs.ok_of_spec (U64.ShiftRight_IScalar_spec counter 32#i32
    (by decide) (by decide))
  set hi := UScalar.cast .U32 sh with hhi
  set k5 := k4.set 12#usize lo
  set k6 := k5.set 13#usize hi
  have u5 : Std.Array.update k4 12#usize lo = ok k5 := update_ok _ _ _ (by simp)
  have u6 : Std.Array.update k5 13#usize hi = ok k6 := update_ok _ _ _ (by simp)
  obtain ⟨st, hst, est⟩ := chacha20_block_loop1_spec 10 k6 0#i32 (by simp) (by simp)
  obtain ⟨out, hout, eout⟩ := chacha20_block_loop2_spec k6 st 16 (Std.Array.repeat 64#usize 0#u8) 0#usize
    (by simp)
  refine ⟨out, ?_, ?_⟩
  · simp only [entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block, ← hz, u1, u2, u3, u4,
      bind_ok, hk4, lift, ← hlo, u5, esh, ← hhi, u6, hst, hout]
  -- The initial states agree.
  have hinit : stateOf k6 = chachaInit seed.val (counter.val % 2 ^ 32)
      (Wire.leBytes 4 (counter.val / 2 ^ 32) ++ Wire.leBytes 8 0) := by
    have hshv : sh.val = counter.val / 2 ^ 32 := by
      rw [vsh, Nat.shiftRight_eq_div_pow]; rfl
    apply Array.ext
    · simp [stateOf, chachaInit]
    · intro t h1 h2
      have ht : t < 16 := by simpa [stateOf] using h1
      simp only [stateOf, List.getElem_toArray, List.getElem_map]
      have e4 := ek4 t ht
      simp only [show (0#usize).val = 0 from rfl, Nat.add_zero] at e4
      simp only [k6, k5, Std.Array.set_val_eq, List.getElem_set, show (12#usize).val = 12 from rfl,
        show (13#usize).val = 13 from rfl]
      obtain h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h :
          t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨
            t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 := by omega
      all_goals subst h
      all_goals first
        | (simp [e4, i4, i3, i2, i1, hz, chachaInit, keyWord, uint32Of_eq_ofNat, hlo, hhi, hshv]; done)
        | (simp [e4, i4, i3, i2, i1, hz, chachaInit, uint32Of_eq_ofNat, hhi, hshv, leWord_leBytes]; done)
        | simp [e4, i4, i3, i2, i1, hz, chachaInit, uint32Of_eq_ofNat, CryptoSpec.leWord, Wire.leBytes,
            Wire.leNat, Wire.byte_val]
  rw [chachaBlock_eq, ← hinit, ← est]
  apply List.ext_getElem
  · simp [List.length_flatMap]
  · intro t h1 h2
    have ht : t < 64 := by simpa using h1
    rw [getElem_flatMap_four _ (fun i => by simp) 16 t h2, eout t ht]
    simp only [show (0#usize).val = 0 from rfl, Nat.mul_zero, Nat.zero_le, ↓reduceIte,
      leBytes_getElem]
    rw [getD_stateOf _ _ (by omega), getD_stateOf _ _ (by omega), ← uint32Of_wrapping_add, toNat_uint32Of]


end EntropyProofs
