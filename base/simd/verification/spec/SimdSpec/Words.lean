module

public import SimdSpec.Lanes
import all FictionetSimd.Groups.plain_shl32_loop
import all FictionetSimd.Groups.plain_shr32_loop

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_simd

namespace SimdSpec
namespace Lanes

/-- Four consecutive lanes form a little-endian 32-bit word. -/
def word (a : Lanes n) (j : Nat) : BitVec 32 :=
  (BitVec.fromLEBytes [a.getD (4 * j) 0, a.getD (4 * j + 1) 0,
    a.getD (4 * j + 2) 0, a.getD (4 * j + 3) 0]).cast (by simp)

/-- Applies a word operation to consecutive groups of four lanes. -/
def mapWords (a : Lanes n) (f : BitVec 32 → BitVec 32) : Lanes n :=
  Vector.ofFn fun i => (f (word a (i.val / 4))).toLEBytes[i.val % 4]!

/-- Each little-endian word is shifted left by the same count. -/
def shl32 (a : Lanes n) (count : Nat) : Lanes n :=
  mapWords a (· <<< count)

/-- Each little-endian word is shifted right by the same count. -/
def shr32 (a : Lanes n) (count : Nat) : Lanes n :=
  mapWords a (· >>> count)

end Lanes

private theorem indexed_byte {N : Usize} (a : plain.Bytes N) (i : Nat) (hi : i < a.val.length) :
    a.val[i] = a[i]! := by
  rw [Array.getElem!_Nat_eq, getElem!_pos a.val i hi]

private theorem word_lanes {N : Usize} (a : plain.Bytes N) (i : Nat) (halign : i % 4 = 0)
    (hbound : i + 4 ≤ N.val) :
    Lanes.word (lanes a) (i / 4) = (BitVec.fromLEBytes
      [a[i]!.bv, a[i + 1]!.bv, a[i + 2]!.bv, a[i + 3]!.bv]).cast (by simp) := by
  have hbase : 4 * (i / 4) = i := by omega
  rw [Lanes.word, hbase, getD_lanes_of_lt a i (by omega) 0,
    getD_lanes_of_lt a (i + 1) (by omega) 0, getD_lanes_of_lt a (i + 2) (by omega) 0,
    getD_lanes_of_lt a (i + 3) (by omega) 0]

private theorem updateWord {N : Usize} (out : Array U8 N) (i : Nat)
    (lane next1 next2 next3 : Usize) (a b c d : U8)
    (h1 : next1.val = lane.val + 1) (h2 : next2.val = lane.val + 2)
    (h3 : next3.val = lane.val + 3) (hbound : lane.val + 4 ≤ N.val) :
    ((((out.set lane a).set next1 b).set next2 c).set next3 d)[i]! =
      if i < lane.val ∨ lane.val + 4 ≤ i then out[i]! else [a, b, c, d][i - lane.val]! := by
  by_cases outside : i < lane.val ∨ lane.val + 4 ≤ i
  · rw [ite_eq_left outside]
    repeat rw [Array.getElem!_Nat_set_ne _ _ _ _ (by omega)]
  · rw [ite_eq_right outside]
    have cases : i = lane.val ∨ i = lane.val + 1 ∨ i = lane.val + 2 ∨ i = lane.val + 3 :=
      by omega
    rcases cases with rfl | rfl | rfl | rfl <;>
      (repeat rw [Array.getElem!_Nat_set_ne _ _ _ _ (by omega)]) <;>
      rw [Array.getElem!_Nat_set_eq _ _ _ _ ⟨by omega, by scalar_tac⟩] <;>
      simp

private theorem wordBytes (word : BitVec 32) (bytes : Array U8 4#usize)
    (a b c d : U8) (hbytes : bytes.val = word.toLEBytes.map (@UScalar.mk .U8))
    (ha : a = bytes.val[0]'(by simp)) (hb : b = bytes.val[1]'(by simp))
    (hc : c = bytes.val[2]'(by simp)) (hd : d = bytes.val[3]'(by simp)) :
    [a.bv, b.bv, c.bv, d.bv] = word.toLEBytes := by
  have hinput : [a, b, c, d] = bytes.val := by
    apply List.ext_getElem (by simp)
    intro i hi _
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp at hi; omega
    rcases cases with rfl | rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  change [a, b, c, d].map U8.bv = _
  rw [hinput, hbytes, List.map_map, U8.bv_UScalar_mk, List.map_id]

private theorem finishWord {N : Usize} (value : plain.Bytes N) (out : Array U8 N)
    (i : Nat) (lane next1 next2 next3 : Usize) (f : BitVec 32 → BitVec 32) (a b c d : U8)
    (hi : i < N.val) (hbound : lane.val + 4 ≤ N.val) (halign : lane.val % 4 = 0)
    (h1 : next1.val = lane.val + 1) (h2 : next2.val = lane.val + 2)
    (h3 : next3.val = lane.val + 3)
    (hbytes : [a.bv, b.bv, c.bv, d.bv] = (f (Lanes.word (lanes value) (lane.val / 4))).toLEBytes) :
    (if i < lane.val + 4 then ((((out.set lane a).set next1 b).set next2 c).set next3 d)[i]!.bv
      else (Lanes.mapWords (lanes value) f)[i]) =
      if i < lane.val then out[i]!.bv else (Lanes.mapWords (lanes value) f)[i] := by
  rw [updateWord out i lane next1 next2 next3 a b c d h1 h2 h3 hbound]
  by_cases before : i < lane.val
  · simp [before, show i < lane.val + 4 by omega]
  · rw [ite_eq_right before]
    by_cases after : lane.val + 4 ≤ i
    · rw [ite_eq_right (by omega)]
    · rw [ite_eq_left (by omega), ite_eq_right (by omega)]
      have hdiv : i / 4 = lane.val / 4 := by omega
      have hmod : i % 4 = i - lane.val := by omega
      have hlist : i - lane.val < [a, b, c, d].length := by simp; omega
      have hmap : [a, b, c, d].map U8.bv =
          (f (Lanes.word (lanes value) (lane.val / 4))).toLEBytes := hbytes
      simp only [Lanes.mapWords, Vector.getElem_ofFn, hdiv, hmod, ← hmap]
      rw [getElem!_pos [a, b, c, d] _ hlist,
        getElem!_pos ([a, b, c, d].map U8.bv) _ (by simpa), List.getElem_map]

/-- The two translations share a single iteration with only the word operation varying. -/
private def wordLoopStep {N : Usize} (value : plain.Bytes N)
    (op : U32 → Result U32) (loop : Array U8 N → Usize → Result (Array U8 N))
    (out : Array U8 N) (lane : Usize) : Result (Array U8 N) :=
  if lane < N then do
    let a ← value.index_usize lane
    let next1 ← lane + 1#usize
    let b ← value.index_usize next1
    let next2 ← lane + 2#usize
    let c ← value.index_usize next2
    let next3 ← lane + 3#usize
    let d ← value.index_usize next3
    let word ← lift (core.num.U32.from_le_bytes (Array.make 4#usize [a, b, c, d]))
    let shifted ← op word
    let bytes ← lift (core.num.U32.to_le_bytes shifted)
    let a' ← bytes.index_usize 0#usize
    let b' ← bytes.index_usize 1#usize
    let c' ← bytes.index_usize 2#usize
    let d' ← bytes.index_usize 3#usize
    let out0 ← out.update lane a'
    let out1 ← out0.update next1 b'
    let out2 ← out1.update next2 c'
    let out3 ← out2.update next3 d'
    let lane' ← lane + 4#usize
    loop out3 lane'
  else ok out

/-- Each iteration consumes four lanes and preserves the completed prefix. -/
private theorem word_loop_spec {N : Usize} (value : plain.Bytes N)
    (op : U32 → Result U32) (f : BitVec 32 → BitVec 32)
    (wordSpec : ∀ w, op w ⦃ r => r.bv = f w.bv ⦄)
    (loop : Array U8 N → Usize → Result (Array U8 N))
    (progress : ∀ out lane, loop out lane = wordLoopStep value op loop out lane)
    (out : Array U8 N) (lane : Usize) (hN : N.val % 4 = 0)
    (halign : lane.val % 4 = 0) (hbound : lane.val ≤ N.val) :
    loop out lane ⦃ r => ∀ i (hi : i < N.val),
      r[i]!.bv = if i < lane.val then out[i]!.bv else (Lanes.mapWords (lanes value) f)[i] ⦄ := by
  induction fuelEq : N.val - lane.val using Nat.strong_induction_on generalizing lane out with
  | h fuel ih =>
    rw [progress out lane, wordLoopStep]
    split
    · rename_i active
      have hlt : lane.val < N.val := by scalar_tac
      have hword : lane.val + 4 ≤ N.val := by omega
      step as ⟨a0, ha0⟩
      step as ⟨i1, hi1⟩
      step as ⟨a1, ha1⟩
      step as ⟨i2, hi2⟩
      step as ⟨a2, ha2⟩
      step as ⟨i3, hi3⟩
      step as ⟨a3, ha3⟩
      step as ⟨word, hw⟩
      step with wordSpec as ⟨shifted, hshifted⟩
      step as ⟨bytes, hbytes⟩
      step as ⟨b0, hb0⟩
      step as ⟨b1, hb1⟩
      step as ⟨b2, hb2⟩
      step as ⟨b3, hb3⟩
      step as ⟨out0, ho0⟩
      step as ⟨out1, ho1⟩
      step as ⟨out2, ho2⟩
      step as ⟨out3, ho3⟩
      step as ⟨lane', hlane'⟩
      have hv : word.bv = Lanes.word (lanes value) (lane.val / 4) := by
        apply (BitVec.eq_iff _ _).2
        intro j hj
        simp only [hw, word_lanes value _ halign hword, BitVec.getElem!_cast,
          BitVec.fromLEBytes_getElem!, Array.make_val, List.map_cons, List.map_nil,
          ha0, ha1, ha2, ha3, indexed_byte, hi1, hi2, hi3]
      apply WP.spec_mono (ih (N.val - lane'.val) (by omega) out3 lane' (by omega) (by omega) rfl)
      intro r hr i hi
      rw [hr i hi, hlane', ho3, ho2, ho1, ho0]
      apply finishWord value out i lane i1 i2 i3 f b0 b1 b2 b3 hi hword halign hi1 hi2 hi3
      exact wordBytes _ bytes b0 b1 b2 b3 (by simpa [hshifted, hv] using hbytes)
        (by simpa using hb0) (by simpa using hb1) (by simpa using hb2) (by simpa using hb3)
    · rename_i done
      have hlast : lane.val = N.val := by scalar_tac
      simp only [WP.spec_ok]
      intro i hi
      rw [ite_eq_left (by omega)]

private theorem zero_word_byte (i : Nat) : (0 : BitVec 32).toLEBytes[i]! = 0 := by
  apply (Byte.eq_iff _ _).2
  intro j hj
  rw [BitVec.toLEBytes_getElem!_testBit _ _ _ hj]
  change (0#32)[8 * i + j]! = (0#8).toNat.testBit j
  simp only [BitVec.getElem!_zero, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_testBit]

private theorem word_shift_spec {N : Usize} (K : U32) (value : plain.Bytes N)
    (op : U32 → Result U32) (f : BitVec 32 → BitVec 32)
    (wordSpec : K.val < 32 → ∀ w, op w ⦃ r => r.bv = f w.bv ⦄)
    (wide : 32 ≤ K.val → ∀ w, f w = 0)
    (loop : Array U8 N → Usize → Result (Array U8 N))
    (progress : ∀ out lane, loop out lane = wordLoopStep value op loop out lane)
    (hN : N.val % 4 = 0) :
    (do
      let valid ← core.num.Usize.is_multiple_of N 4#usize
      massert valid
      let out := Array.repeat N 0#u8
      if K >= 32#u32 then ok out
      else let r ← loop out 0#usize
           ok r) ⦃ r => lanes r = Lanes.mapWords (lanes value) f ⦄ := by
  step
  step
  split
  · rename_i h
    have hwide : 32 ≤ K.val := by scalar_tac
    simp only [WP.spec_ok]
    apply Vector.ext
    intro i hi
    simp only [Lanes.mapWords, Vector.getElem_ofFn, wide hwide, getElem_lanes]
    have hbytes : i < (List.replicate N.val 0#u8).length := by simpa using hi
    simp only [Array.getElem!_Nat_eq, Array.repeat_val,
      getElem!_pos (List.replicate N.val 0#u8) i hbytes, List.getElem_replicate,
      zero_word_byte]
    rfl
  · rename_i h
    have hsmall : K.val < 32 := by scalar_tac
    apply WP.spec_bind (word_loop_spec value op f (wordSpec hsmall) loop progress
      _ 0#usize hN (by simp) (by simp))
    intro r hr
    simp only [WP.spec_ok]
    apply Vector.ext
    intro i hi
    simpa [getElem_lanes] using hr i hi

/-- The translated left shift agrees with independent little-endian words. -/
@[step] theorem shl32_spec {N : Usize} (K : U32) (value : plain.Bytes N) (hN : N.val % 4 = 0) :
    plain.shl32 K value ⦃ r => lanes r = Lanes.shl32 (lanes value) K.val ⦄ := by
  rw [plain.shl32, Lanes.shl32]
  refine word_shift_spec K value (· <<< K) (· <<< K.val) ?_ ?_ (plain.shl32_loop K value) ?_ hN
  · intro h w
    exact WP.spec_mono (U32.ShiftLeft_spec w K h) fun _ hw => hw.2
  · intro h w
    exact BitVec.shiftLeft_eq_zero h
  · intro out lane
    rw [plain.shl32_loop]
    rfl

/-- The translated right shift agrees with independent little-endian words. -/
@[step] theorem shr32_spec {N : Usize} (K : U32) (value : plain.Bytes N) (hN : N.val % 4 = 0) :
    plain.shr32 K value ⦃ r => lanes r = Lanes.shr32 (lanes value) K.val ⦄ := by
  rw [plain.shr32, Lanes.shr32]
  refine word_shift_spec K value (· >>> K) (· >>> K.val) ?_ ?_ (plain.shr32_loop K value) ?_ hN
  · intro h w
    exact WP.spec_mono (U32.ShiftRight_spec w K h) fun _ hw => hw.2
  · intro h w
    exact BitVec.ushiftRight_eq_zero h
  · intro out lane
    rw [plain.shr32_loop]
    rfl

end SimdSpec
