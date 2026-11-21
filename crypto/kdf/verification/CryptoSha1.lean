import CryptoObligations
import Entropy

/-! # SHA-1, over the translation

Theorems about the Aeneas translation of `crypto/kdf/src/sha1.rs`, one per
translated function, for every input. `compress_spec`: the compression
function is RFC 6234 6.1's (`CryptoSpec.Sha1.compress`). A state stands for
the message it has absorbed (`Absorbs`): its chaining value is the
compression of the message's full blocks, its block buffer holds the rest,
and its length is the message's modulo 2^64. `update` and `finish` keep and
read that, so the Lean incremental hash the translation gives (`sha1Hash`)
computes `CryptoSpec.sha1` (`sha1_computes`), the `sha1_computes` field of
`CryptoImpl.Obligations`.
-/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace CryptoProofs

open CryptoSpec
open EntropyProofs (uint32Of uint32Of_wrapping_add uint32Of_xor uint32Of_rotate_left
  uint32Of_eq_ofNat index_ok update_ok)

/-! ## Words -/

theorem uint32Of_and (x y : U32) : uint32Of (x &&& y) = uint32Of x &&& uint32Of y := rfl
theorem uint32Of_or (x y : U32) : uint32Of (x ||| y) = uint32Of x ||| uint32Of y := rfl
theorem uint32Of_not (x : U32) : uint32Of (~~~ x) = ~~~ uint32Of x := rfl

theorem uint32Of_const (n : Nat) (h : n < 2 ^ 32) :
    uint32Of (UScalar.ofNatCore n (by simpa using h) : U32) = UInt32.ofNat n := by
  rw [uint32Of_eq_ofNat, UScalar.ofNatCore_val_eq]

/-- The chaining value as the spec's words. -/
def hOf (h : Std.Array U32 5#usize) : List UInt32 := h.val.map uint32Of

/-- `round_mix`: f(t; B, C, D) + K(t) (RFC 6234 5.1). -/
theorem round_mix_spec (t : Usize) (b c d : U32) :
    fictionet_kdf.sha1.round_mix t b c d ⦃ r =>
      uint32Of r = Sha1.f t.val (uint32Of b) (uint32Of c) (uint32Of d) + Sha1.k t.val ⦄ := by
  unfold fictionet_kdf.sha1.round_mix
  by_cases h20 : t.val < 20
  · have : t < 20#usize := (UScalar.lt_equiv _ _).mpr h20
    simp only [this, ↓reduceIte, lift, bind_ok, WP.spec_ok]
    simp [Sha1.f, Sha1.k, h20, uint32Of_wrapping_add, uint32Of_and, uint32Of_xor, uint32Of_not]
    rfl
  · have n20 : ¬ t < 20#usize := fun x => h20 ((UScalar.lt_equiv _ _).mp x)
    by_cases h40 : t.val < 40
    · have : t < 40#usize := (UScalar.lt_equiv _ _).mpr h40
      simp only [n20, this, ↓reduceIte, lift, bind_ok, WP.spec_ok]
      simp [Sha1.f, Sha1.k, h20, h40, uint32Of_wrapping_add, uint32Of_xor]
      rfl
    · have n40 : ¬ t < 40#usize := fun x => h40 ((UScalar.lt_equiv _ _).mp x)
      by_cases h60 : t.val < 60
      · have : t < 60#usize := (UScalar.lt_equiv _ _).mpr h60
        simp only [n20, n40, this, ↓reduceIte, lift, bind_ok, WP.spec_ok]
        simp [Sha1.f, Sha1.k, h20, h40, h60, uint32Of_wrapping_add, uint32Of_and, uint32Of_xor]
        rfl
      · have n60 : ¬ t < 60#usize := fun x => h60 ((UScalar.lt_equiv _ _).mp x)
        simp only [n20, n40, n60, ↓reduceIte, lift, bind_ok, WP.spec_ok]
        simp [Sha1.f, Sha1.k, h20, h40, h60, uint32Of_wrapping_add, uint32Of_xor]
        rfl

attribute [step] round_mix_spec

/-! ## The message schedule -/

/-- Word `j` of a block, big-endian (RFC 6234 6.1 step 1). -/
def blockWord (block : Wire.Bytes) (j : Nat) : UInt32 := word32 ((block.drop (4 * j)).take 4)

/-- The schedule after `n` of its 64 computed words. -/
def schedPart (block : Wire.Bytes) (n : Nat) : _root_.Array UInt32 :=
  (List.range n).foldl (fun (w : _root_.Array UInt32) i =>
    let t := i + 16
    w.push (Sha1.rotl (w.getD (t - 3) 0 ^^^ w.getD (t - 8) 0 ^^^ w.getD (t - 14) 0 ^^^
      w.getD (t - 16) 0) 1)) ((List.range 16).map (blockWord block)).toArray

theorem schedule_eq (block : Wire.Bytes) : Sha1.schedule block = schedPart block 64 := rfl

theorem schedPart_size (block : Wire.Bytes) (n : Nat) : (schedPart block n).size = 16 + n := by
  induction n with
  | zero => simp [schedPart]
  | succ n ih =>
    simp only [schedPart, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Array.size_push] at ih ⊢
    omega

theorem schedPart_succ (block : Wire.Bytes) (n : Nat) :
    (schedPart block (n + 1)).toList = (schedPart block n).toList ++
      [Sha1.rotl ((schedPart block n).getD (n + 13) 0 ^^^ (schedPart block n).getD (n + 8) 0 ^^^
        (schedPart block n).getD (n + 2) 0 ^^^ (schedPart block n).getD n 0) 1] := by
  simp [schedPart, List.range_succ, List.foldl_append]

/-- A word of a block, from its four octets. -/
theorem word_val (b0 b1 b2 b3 : U8) :
    (b0.val * 16777216 + b1.val * 65536 + b2.val * 256 + b3.val) < 2 ^ 32 ∧
      UInt32.ofNat (b0.val * 16777216 + b1.val * 65536 + b2.val * 256 + b3.val) =
        word32 [b0, b1, b2, b3] := by
  have h0 := Wire.val_lt b0
  have h1 := Wire.val_lt b1
  have h2 := Wire.val_lt b2
  have h3 := Wire.val_lt b3
  refine ⟨by omega, ?_⟩
  have hb : Wire.beNat [b0, b1, b2, b3] = b0.val * 16777216 + b1.val * 65536 + b2.val * 256 + b3.val := by
    simp only [Wire.beNat, List.foldl_cons, List.foldl_nil]
    omega
  rw [show word32 [b0, b1, b2, b3] = (Wire.beNat [b0, b1, b2, b3]).toUInt32 from rfl, hb]

theorem arr_getD {α : Type} [Inhabited α] (a : _root_.Array α) (i : Nat) (d : α) (h : d = default) :
    a.toList.getD i default = a.getD i d := by
  subst h
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

theorem take_succ_set {α β : Type} (l : List α) (f : α → β) (t : Nat) (x : α) (ht : t < l.length) :
    ((l.set t x).take (t + 1)).map f = (l.take t).map f ++ [f x] := by
  rw [List.take_succ_eq_append_getElem (by simpa using ht)]
  simp [List.take_set_of_le (Nat.le_refl t)]

theorem getElem_of_take_map {α β : Type} [Inhabited β] (l : List α) (f : α → β) (t j : Nat)
    (L : List β) (h : (l.take t).map f = L) (hj : j < t) (hl : t ≤ l.length) :
    f (l[j]'(by omega)) = L.getD j default := by
  rw [← h]
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  simp

/-- `compress`'s first loop: words 0 to 15 from the block. -/
theorem compress_loop0_spec (block : Std.Array U8 64#usize) (w : Std.Array U32 80#usize)
    (t : Usize) (ht : t.val ≤ 16)
    (hw : (w.val.take t.val).map uint32Of = (List.range t.val).map (blockWord block.val)) :
    fictionet_kdf.sha1.compress_loop0 block w t ⦃ r =>
      r.2.val = 16 ∧ (r.1.val.take 16).map uint32Of = (List.range 16).map (blockWord block.val) ⦄ := by
  unfold fictionet_kdf.sha1.compress_loop0
  apply loop.spec_decr_nat (fun p => 16 - p.2.val)
    (fun p => p.2.val ≤ 16 ∧
      (p.1.val.take p.2.val).map uint32Of = (List.range p.2.val).map (blockWord block.val))
  · rintro ⟨w, t⟩ ⟨ht, hw⟩
    dsimp only at ht hw
    simp only [fictionet_kdf.sha1.compress_loop0.body, EntropyProofs.from_u8]
    split
    · rename_i hlt
      have hlt' : t.val < 16 := (UScalar.lt_equiv _ _).mp hlt
      have hb := Wire.val_lt
      step* by scalar_tac
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      have hv : uint32Of i16 = blockWord block.val t.val := by
        obtain ⟨hlt32, heq⟩ := word_val (block.val[4 * t.val]'(by simp; omega))
          (block.val[4 * t.val + 1]'(by simp; omega)) (block.val[4 * t.val + 2]'(by simp; omega))
          (block.val[4 * t.val + 3]'(by simp; omega))
        rw [uint32Of_eq_ofNat, blockWord, EntropyProofs.take_four_drop _ _ (by simp; omega), ← heq]
        congr 1
        simp_all
      rw [t1_post, a_post, Array.set_val_eq, take_succ_set _ _ _ _ (by simp; omega), hw, hv,
        List.range_succ, List.map_append]
      rfl
    · have : t.val = 16 := by have := (UScalar.lt_equiv t 16#usize).not.mp ‹_›; simp at this; omega
      simp only [WP.spec_ok]
      exact ⟨this, by rw [← this]; exact hw⟩
  · exact ⟨ht, hw⟩

/-- `compress`'s second loop: words 16 to 79 (RFC 6234 6.1 step 1). -/
theorem compress_loop1_spec (block : Std.Array U8 64#usize) (w : Std.Array U32 80#usize)
    (t : Usize) (ht : 16 ≤ t.val ∧ t.val ≤ 80)
    (hw : (w.val.take t.val).map uint32Of = (schedPart block.val (t.val - 16)).toList) :
    fictionet_kdf.sha1.compress_loop1 w t ⦃ r => r.val.map uint32Of = (Sha1.schedule block.val).toList ⦄ := by
  unfold fictionet_kdf.sha1.compress_loop1
  apply loop.spec_decr_nat (fun p => 80 - p.2.val)
    (fun p => (16 ≤ p.2.val ∧ p.2.val ≤ 80) ∧
      (p.1.val.take p.2.val).map uint32Of = (schedPart block.val (p.2.val - 16)).toList)
  · rintro ⟨w, t⟩ ⟨⟨ht0, ht⟩, hw⟩
    dsimp only at ht0 ht hw
    simp only [fictionet_kdf.sha1.compress_loop1.body]
    have hwl : w.val.length = 80 := by simp
    split
    · rename_i hlt
      have hlt' : t.val < 80 := (UScalar.lt_equiv _ _).mp hlt
      have hg := fun j (hj : j < t.val) => getElem_of_take_map w.val uint32Of t.val j _ hw hj (by omega)
      step* by scalar_tac
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      rw [t1_post, a_post, Array.set_val_eq, take_succ_set _ _ _ _ (by omega), hw,
        show t.val + 1 - 16 = t.val - 16 + 1 by omega, schedPart_succ]
      congr 2
      have e10 : uint32Of i11 = Sha1.rotl (uint32Of i1 ^^^ uint32Of i3 ^^^ uint32Of i6 ^^^
          uint32Of i9) 1 := by
        rw [i11_post, uint32Of_rotate_left i10 1#u32 (by decide) (by decide)]
        have : uint32Of i10 = uint32Of i1 ^^^ uint32Of i3 ^^^ uint32Of i6 ^^^ uint32Of i9 := by
          simp only [uint32Of, i10_post1, i7_post1, i4_post1]; rfl
        rw [this]; rfl
      rw [e10, i1_post, i3_post, i6_post, i9_post, hg _ (by scalar_tac), hg _ (by scalar_tac),
        hg _ (by scalar_tac), hg _ (by scalar_tac), i_post, i2_post, i5_post, i8_post,
        arr_getD _ _ (0 : UInt32) rfl, arr_getD _ _ (0 : UInt32) rfl, arr_getD _ _ (0 : UInt32) rfl,
        arr_getD _ _ (0 : UInt32) rfl,
        show t.val - 16 + 13 = t.val - 3 by omega, show t.val - 16 + 8 = t.val - 8 by omega,
        show t.val - 16 + 2 = t.val - 14 by omega, show t.val - 16 = t.val - 16 from rfl]
    · have : t.val = 80 := by have := (UScalar.lt_equiv t 80#usize).not.mp ‹_›; simp at this; omega
      simp only [WP.spec_ok]
      rw [this, List.take_of_length_le (by simp)] at hw
      rw [hw, schedule_eq]
  · exact ⟨ht, hw⟩

/-! ## The rounds -/

/-- One round of RFC 6234 6.1 step 3, as `CryptoSpec.Sha1.compress` writes it. -/
def roundStep (w : _root_.Array UInt32) (s : UInt32 × UInt32 × UInt32 × UInt32 × UInt32)
    (t : Nat) : UInt32 × UInt32 × UInt32 × UInt32 × UInt32 :=
  let (a, b, c, d, e) := s
  (Sha1.rotl a 5 + Sha1.f t b c d + e + w.getD t 0 + Sha1.k t, a, Sha1.rotl b 30, c, d)

theorem compress_eq (h : List UInt32) (block : Wire.Bytes) :
    Sha1.compress h block =
      let r := (List.range 80).foldl (roundStep (Sha1.schedule block))
        (h.getD 0 0, h.getD 1 0, h.getD 2 0, h.getD 3 0, h.getD 4 0)
      List.zipWith (· + ·) h [r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2] := rfl

def tupleOf (a b c d e : U32) : UInt32 × UInt32 × UInt32 × UInt32 × UInt32 :=
  (uint32Of a, uint32Of b, uint32Of c, uint32Of d, uint32Of e)

/-- `compress`'s third loop: rounds `t` to 79 (RFC 6234 6.1 steps 2 and 3). -/
theorem compress_loop2_spec (block : Wire.Bytes) (w : Std.Array U32 80#usize)
    (hw : w.val.map uint32Of = (Sha1.schedule block).toList)
    (init : UInt32 × UInt32 × UInt32 × UInt32 × UInt32)
    (a b c d e : U32) (t : Usize) (ht : t.val ≤ 80)
    (hs : tupleOf a b c d e = (List.range t.val).foldl (roundStep (Sha1.schedule block)) init) :
    fictionet_kdf.sha1.compress_loop2 w a b c d e t ⦃ r =>
      tupleOf r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 =
        (List.range 80).foldl (roundStep (Sha1.schedule block)) init ⦄ := by
  unfold fictionet_kdf.sha1.compress_loop2
  apply loop.spec_decr_nat (fun p => 80 - p.2.2.2.2.2.val)
    (fun p => p.2.2.2.2.2.val ≤ 80 ∧ tupleOf p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 =
      (List.range p.2.2.2.2.2.val).foldl (roundStep (Sha1.schedule block)) init)
  · rintro ⟨a, b, c, d, e, t⟩ ⟨ht, hs⟩
    dsimp only at ht hs
    simp only [fictionet_kdf.sha1.compress_loop2.body]
    split
    · rename_i hlt
      have hlt' : t.val < 80 := (UScalar.lt_equiv _ _).mp hlt
      have hwt : uint32Of (w.val[t.val]'(by simp; omega)) = (Sha1.schedule block).getD t.val 0 := by
        rw [← arr_getD _ _ (0 : UInt32) rfl, ← hw]
        rw [List.getD_eq_getElem _ _ (by simp; omega)]
        simp
      step* by scalar_tac
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [t1_post, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hs]
      simp only [tupleOf, roundStep, temp_post, i3_post, i2_post, i_post, i1_post, i4_post, c1_post,
        uint32Of_wrapping_add, uint32Of_rotate_left a 5#u32 (by decide) (by decide),
        uint32Of_rotate_left b 30#u32 (by decide) (by decide), hwt, Prod.mk.injEq, and_true]
      simp only [Sha1.rotl]
      have : ∀ x y z u v : UInt32, x + (y + v) + z + u = x + y + z + u + v := by
        intro x y z u v; ac_rfl
      have h5 : uint32Of 5#u32 = 5 := by decide
      have h30 : uint32Of 30#u32 = 30 := by decide
      rw [h5, h30]
      exact ⟨this _ _ _ _ _, trivial, rfl⟩
    · have : t.val = 80 := by have := (UScalar.lt_equiv t 80#usize).not.mp ‹_›; simp at this; omega
      simp only [WP.spec_ok]
      rw [← this]
      exact hs
  · exact ⟨ht, hs⟩

/-- `compress`: H(i) from H(i-1) and a block (RFC 6234 6.1 steps 1 to 4). -/
theorem compress_spec (h : Std.Array U32 5#usize) (block : Std.Array U8 64#usize) :
    fictionet_kdf.sha1.compress h block ⦃ h' => hOf h' = Sha1.compress (hOf h) block.val ⦄ := by
  unfold fictionet_kdf.sha1.compress
  apply WP.spec_bind (compress_loop0_spec block (Array.repeat 80#usize 0#u32) 0#usize (by simp)
    (by simp))
  rintro ⟨w1, t⟩ ⟨ht, hw1⟩
  dsimp only at ht hw1
  apply WP.spec_bind (compress_loop1_spec block w1 t (by omega)
    (by rw [ht]; simpa [schedPart] using hw1))
  intro w2 hw2
  have hl : h.val.length = 5 := by simp
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  step as ⟨e, he⟩
  apply WP.spec_bind (compress_loop2_spec block.val w2 hw2 (tupleOf a b c d e) a b c d e 0#usize
    (by simp) (by simp))
  rintro ⟨a1, b1, c1, d1, e1⟩ hr
  dsimp only at hr
  step* by scalar_tac
  have hv : ∃ x0 x1 x2 x3 x4, h.val = [x0, x1, x2, x3, x4] := by
    have hl : h.val.length = 5 := by simp
    match h.val, hl with
    | [x0, x1, x2, x3, x4], _ => exact ⟨x0, x1, x2, x3, x4, rfl⟩
  obtain ⟨x0, x1, x2, x3, x4, hx⟩ := hv
  clear hw1 hw2 ht
  have ea : a = x0 := by rw [ha]; simp [hx]
  have eb : b = x1 := by rw [hb]; simp [hx]
  have ec : c = x2 := by rw [hc]; simp [hx]
  have ed : d = x3 := by rw [hd]; simp [hx]
  have ee : e = x4 := by rw [he]; simp [hx]
  have e0 : i = x0 := by rw [i_post]; simp [hx]
  have v1 : h1.val = [i1, x1, x2, x3, x4] := by rw [h1_post, Array.set_val_eq, hx]; rfl
  have e2 : i2 = x1 := by rw [i2_post]; simp [v1]
  have v2 : h2.val = [i1, i3, x2, x3, x4] := by rw [h2_post, Array.set_val_eq, v1]; rfl
  have e4 : i4 = x2 := by rw [i4_post]; simp [v2]
  have v3 : h3.val = [i1, i3, i5, x3, x4] := by rw [h3_post, Array.set_val_eq, v2]; rfl
  have e6 : i6 = x3 := by rw [i6_post]; simp [v3]
  have v4 : h4.val = [i1, i3, i5, i7, x4] := by rw [h4_post, Array.set_val_eq, v3]; rfl
  have e8 : i8 = x4 := by rw [i8_post]; simp [v4]
  have v5 : h'.val = [i1, i3, i5, i7, i9] := by rw [h'_post, Array.set_val_eq, v4]; rfl
  rw [compress_eq]
  simp only [hOf, hx, v5, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
  rw [ea, eb, ec, ed, ee] at hr
  rw [← show tupleOf x0 x1 x2 x3 x4 = (uint32Of x0, uint32Of x1, uint32Of x2, uint32Of x3,
    uint32Of x4) from rfl, ← hr]
  simp [tupleOf, i1_post, i3_post, i5_post, i7_post, i9_post, e0, e2, e4, e6, e8,
    uint32Of_wrapping_add]

attribute [step] compress_spec

/-! ## Blocks of a message -/

theorem chunks_fuel {n : Nat} (hn : 0 < n) :
    ∀ (fuel : Nat) (l : Wire.Bytes), l.length ≤ fuel → chunks n fuel l = chunks n l.length l := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
  intro l hl
  match fuel, l with
  | f, [] => cases f <;> simp [chunks]
  | 0, _ :: _ => simp at hl
  | f + 1, x :: xs =>
    simp only [chunks, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons]
    congr 1
    have hd : ((x :: xs).drop n).length ≤ xs.length := by simp; omega
    rw [ih f (by omega) _ (by simp at hl; omega), ih xs.length (by simp at hl; omega) _ hd]

/-- A block followed by the rest: the block, then the rest's blocks. -/
theorem chunks_block {n : Nat} (hn : 0 < n) (a b : Wire.Bytes) (ha : a.length = n) :
    chunks n (a ++ b).length (a ++ b) = a :: chunks n b.length b := by
  obtain ⟨c, hc⟩ : ∃ c, (a ++ b).length = c + 1 := ⟨(a ++ b).length - 1, by simp; omega⟩
  have hne : (a ++ b).isEmpty = false := by
    cases a with
    | nil => simp at ha; omega
    | cons x xs => simp
  rw [hc]
  simp only [chunks, hne, Bool.false_eq_true, ↓reduceIte, List.take_left' ha, List.drop_left' ha]
  rw [chunks_fuel hn _ _ (by simp at hc; omega)]

theorem chunks_append_full {n : Nat} (hn : 0 < n) :
    ∀ (k : Nat) (a b : Wire.Bytes), a.length = n * k →
      chunks n (a ++ b).length (a ++ b) = chunks n a.length a ++ chunks n b.length b := by
  intro k
  induction k with
  | zero => intro a b ha; simp at ha; subst ha; simp [chunks_nil]
  | succ k ih =>
    intro a b ha
    rw [Nat.mul_succ] at ha
    have h1 : (a.take n).length = n := by simp; omega
    have h2 : (a.drop n).length = n * k := by simp; omega
    have ea : a = a.take n ++ a.drop n := (List.take_append_drop n a).symm
    calc chunks n (a ++ b).length (a ++ b)
        = chunks n (a.take n ++ (a.drop n ++ b)).length (a.take n ++ (a.drop n ++ b)) := by
          rw [← List.append_assoc, ← ea]
      _ = a.take n :: chunks n (a.drop n ++ b).length (a.drop n ++ b) := chunks_block hn _ _ h1
      _ = a.take n :: (chunks n (a.drop n).length (a.drop n) ++ chunks n b.length b) := by
          rw [ih _ _ h2]
      _ = chunks n a.length a ++ chunks n b.length b := by
          have := chunks_block hn (a.take n) (a.drop n) h1
          rw [← ea] at this
          rw [this]; rfl

/-! ## Absorbing a message -/

/-- The octets of `m` in its full blocks. -/
def fullLen (m : Wire.Bytes) : Nat := 64 * (m.length / 64)

/-- The full 64-octet blocks of `m`, in order. -/
def fullBlocks (m : Wire.Bytes) : List Wire.Bytes :=
  chunks 64 (m.take (fullLen m)).length (m.take (fullLen m))

/-- A state's parts stand for the message `m`: the chaining value has
compressed `m`'s full blocks, the buffer holds the rest, and `used` counts
it. -/
def AbsorbsParts (m : Wire.Bytes) (h : Std.Array U32 5#usize) (block : Std.Array U8 64#usize)
    (used : Usize) : Prop :=
  hOf h = (fullBlocks m).foldl Sha1.compress Sha1.h0 ∧ used.val = m.length % 64 ∧
    block.val.take used.val = m.drop (fullLen m)

/-- A state stands for the message `m`, with its length modulo 2^64. -/
def Absorbs (m : Wire.Bytes) (s : fictionet_kdf.sha1.Sha1State) : Prop :=
  AbsorbsParts m s.h s.block s.used ∧ s.length.val = m.length % 2 ^ 64

theorem fullLen_le (m : Wire.Bytes) : fullLen m ≤ m.length := by
  simp only [fullLen]; omega

theorem length_snoc (m : Wire.Bytes) (x : U8) : (m ++ [x]).length = m.length + 1 := by simp

/-- One more octet that does not fill the block. -/
theorem absorbs_push (m : Wire.Bytes) (x : U8) (h : Std.Array U32 5#usize)
    (block : Std.Array U8 64#usize) (used : Usize) (ha : AbsorbsParts m h block used)
    (hu : used.val + 1 < 64) (u1 : Usize) (hu1 : u1.val = used.val + 1) :
    AbsorbsParts (m ++ [x]) h (block.set used x) u1 := by
  obtain ⟨hh, hused, hb⟩ := ha
  have hf : fullLen (m ++ [x]) = fullLen m := by simp only [fullLen, length_snoc]; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hh, fullBlocks, fullBlocks, hf, List.take_append_of_le_length (fullLen_le m)]
  · rw [hu1, length_snoc]; omega
  · rw [Array.set_val_eq, hu1, hf, List.drop_append_of_le_length (fullLen_le m), ← hb]
    have hl : block.val.length = 64 := by simp
    rw [List.take_succ_eq_append_getElem (by simp; omega), List.take_set_of_le (Nat.le_refl _)]
    simp

/-- One more octet that fills the block, which is then compressed. -/
theorem absorbs_full (m : Wire.Bytes) (x : U8) (h : Std.Array U32 5#usize)
    (block : Std.Array U8 64#usize) (used : Usize) (ha : AbsorbsParts m h block used)
    (hu : used.val + 1 = 64) (h' : Std.Array U32 5#usize)
    (hh' : hOf h' = Sha1.compress (hOf h) (block.set used x).val) :
    AbsorbsParts (m ++ [x]) h' (block.set used x) 0#usize := by
  obtain ⟨hh, hused, hb⟩ := ha
  have hlm : m.length % 64 = 63 := by omega
  have hf : fullLen (m ++ [x]) = fullLen m + 64 := by simp only [fullLen, length_snoc]; omega
  have hfl : fullLen m + 63 = m.length := by simp only [fullLen]; omega
  have hl : block.val.length = 64 := by simp
  have hbv : (block.set used x).val = m.drop (fullLen m) ++ [x] := by
    rw [Array.set_val_eq, ← hb]
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      simp only [List.length_set] at h1
      by_cases hi : i = used.val
      · subst hi; simp
      · rw [List.getElem_set_ne (Ne.symm hi), List.getElem_append_left (by simp; omega)]
        simp
  refine ⟨?_, ?_, ?_⟩
  · have htake : (m ++ [x]).take (fullLen (m ++ [x])) =
        m.take (fullLen m) ++ (m.drop (fullLen m) ++ [x]) := by
      rw [List.take_of_length_le (by rw [hf, length_snoc]; omega)]
      rw [← List.append_assoc, List.take_append_drop]
    have hrest : (m.drop (fullLen m) ++ [x]).length = 64 := by simp; omega
    rw [hh', hh, fullBlocks, fullBlocks, htake,
      chunks_append_full (by decide) (m.length / 64) _ _ (by simp [fullLen]; omega),
      ← List.append_nil (m.drop (fullLen m) ++ [x]),
      chunks_block (by decide) _ _ hrest]
    simp [chunks_nil, List.foldl_append, hbv]
  · rw [length_snoc]; simp; omega
  · simp only [show (0#usize : Usize).val = 0 from rfl, List.take_zero]
    rw [List.drop_of_length_le (by rw [hf, length_snoc]; omega)]

set_option maxRecDepth 8000 in
/-- `update`'s loop: the octets of `data` from `j` on, one at a time,
compressing each block as it fills. -/
theorem sha1_update_loop_spec (m : Wire.Bytes) (data : Slice U8) (h : Std.Array U32 5#usize)
    (block : Std.Array U8 64#usize) (used j : Usize) (hj : j.val ≤ data.val.length)
    (ha : AbsorbsParts (m ++ data.val.take j.val) h block used) :
    fictionet_kdf.sha1.Sha1.Insts.Fictionet_kdfIncrementalHashSha1State.update_loop h block used
      data j ⦃ r => AbsorbsParts (m ++ data.val) r.1 r.2.1 r.2.2 ⦄ := by
  unfold fictionet_kdf.sha1.Sha1.Insts.Fictionet_kdfIncrementalHashSha1State.update_loop
  apply loop.spec_decr_nat (fun p => data.val.length - p.2.2.2.val)
    (fun p => p.2.2.2.val ≤ data.val.length ∧
      AbsorbsParts (m ++ data.val.take p.2.2.2.val) p.1 p.2.1 p.2.2.1)
  · rintro ⟨h, block, used, j⟩ ⟨hj, ha⟩
    dsimp only at hj ha
    have hu : used.val < 64 := by rw [ha.2.1]; omega
    simp only [fictionet_kdf.sha1.Sha1.Insts.Fictionet_kdfIncrementalHashSha1State.update_loop.body]
    split
    · rename_i hlt
      have hlt' : j.val < data.val.length := by scalar_tac
      have htake : m ++ data.val.take (j.val + 1) = (m ++ data.val.take j.val) ++ [data.val[j.val]] := by
        rw [List.take_succ_eq_append_getElem hlt', List.append_assoc]
      step as ⟨x, hx⟩
      subst hx
      step with Array.index_mut_usize_spec block used (by simpa using hu) as ⟨y, back, hy, hback⟩
      step as ⟨u, hu1⟩
      split
      · rename_i h64
        have h64' : used.val + 1 = 64 := by rw [← hu1, h64]; rfl
        step with compress_spec h _ as ⟨h', hh'⟩
        step as ⟨j1, hj1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hj1, htake]
        rw [hback] at hh' ⊢
        exact absorbs_full _ _ h block used ha h64' h' hh'
      · rename_i h64
        have h64' : used.val + 1 ≠ 64 := by
          intro e; apply h64; apply UScalar.eq_of_val_eq; rw [hu1]; exact e
        step as ⟨j1, hj1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hj1, htake, hback]
        exact absorbs_push _ _ h block used ha (by omega) u hu1
    · have : j.val = data.val.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [this, List.take_of_length_le (Nat.le_refl _)] at ha
      exact ha
  · exact ⟨hj, ha⟩

/-- `update`: the state now stands for the message followed by `data`. -/
theorem sha1_update_spec (m : Wire.Bytes) (s : fictionet_kdf.sha1.Sha1State) (hs : Absorbs m s)
    (data : Slice U8) :
    fictionet_kdf.sha1.Sha1.Insts.Fictionet_kdfIncrementalHashSha1State.update s data ⦃ s' =>
      Absorbs (m ++ data.val) s' ⦄ := by
  unfold fictionet_kdf.sha1.Sha1.Insts.Fictionet_kdfIncrementalHashSha1State.update
  step as ⟨n, hn⟩
  step as ⟨len, hlen⟩
  apply WP.spec_bind (sha1_update_loop_spec m data s.h s.block s.used 0#usize (by simp)
    (by simpa using hs.1))
  rintro ⟨h, block, used⟩ ha
  change (ok ({ h := h, block := block, used := used, length := len } : fictionet_kdf.sha1.Sha1State)) ⦃ s' => Absorbs (m ++ data.val) s' ⦄
  rw [WP.spec_ok]
  refine ⟨ha, ?_⟩
  simp only [List.length_append]
  rw [hlen, core.num.U64.wrapping_add_val_eq, hs.2, hn]
  simp only [UScalar.cast_val_eq]
  simp only [UScalar.size, UScalarTy.U64_numBits_eq]
  simp only [Slice.len_val, Slice.length]
  omega

/-! ## Finishing -/

theorem beBytes_getElem (w n i : Nat) (h : i < w) :
    (Wire.beBytes w n)[i]'(by simp [h]) = Wire.byte (n / 256 ^ (w - 1 - i)) := by
  have := Wire.beBytes_getElem? w n i h
  rw [List.getElem?_eq_getElem (by simp [h])] at this
  exact Option.some.inj this

theorem beBytes_mod (w n : Nat) : Wire.beBytes w (n % 256 ^ w) = Wire.beBytes w n := by
  have e := fun (x : Nat) => Wire.beBytes_beNat (Wire.beBytes w x)
  simp only [Wire.length_beBytes, Wire.beNat_beBytes] at e
  rw [← e n, ← e (n % 256 ^ w), Nat.mod_mod]

/-- `finish`'s first loop: zeros from `i` to the end of the block. -/
theorem sha1_finish_loop0_spec (blk : Std.Array U8 64#usize) (i : Usize) (hi : i.val ≤ 64) :
    fictionet_kdf.sha1.Sha1.Insts.Fictionet_kdfIncrementalHashSha1State.finish_loop0 blk i ⦃ r =>
      r.val = blk.val.take i.val ++ List.replicate (64 - i.val) 0#u8 ⦄ := by
  unfold fictionet_kdf.sha1.Sha1.Insts.Fictionet_kdfIncrementalHashSha1State.finish_loop0
  apply loop.spec_decr_nat (fun p => 64 - p.2.val)
    (fun p => i.val ≤ p.2.val ∧ p.2.val ≤ 64 ∧
      p.1.val = blk.val.take i.val ++ List.replicate (p.2.val - i.val) 0#u8 ++ blk.val.drop p.2.val)
  · rintro ⟨b, j⟩ ⟨hij, hj, hb⟩
    dsimp only at hij hj hb
    simp only [fictionet_kdf.sha1.Sha1.Insts.Fictionet_kdfIncrementalHashSha1State.finish_loop0.body]
    have hl : blk.val.length = 64 := by simp
    split
    · rename_i hlt
      have hlt' : j.val < 64 := (UScalar.lt_equiv _ _).mp hlt
      step* by scalar_tac
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      rw [a_post, Array.set_val_eq, hb, i1_post]
      have := set_put_step blk.val (List.replicate (j.val + 1 - i.val) 0#u8) i.val (j.val - i.val)
        (by simp; omega) (by simp; omega)
      simp only [List.take_replicate, List.getElem_replicate,
        show i.val + (j.val - i.val) = j.val by omega, show min (j.val - i.val) (j.val + 1 - i.val) = j.val - i.val by omega,
        show i.val + (j.val - i.val + 1) = j.val + 1 by omega,
        show min (j.val - i.val + 1) (j.val + 1 - i.val) = j.val + 1 - i.val by omega] at this
      exact this
    · have : j.val = 64 := by have := (UScalar.lt_equiv j 64#usize).not.mp ‹_›; simp at this; omega
      simp only [WP.spec_ok]
      rw [hb, this, List.drop_of_length_le (by omega), List.append_nil]
  · exact ⟨Nat.le_refl _, hi, by simp⟩

theorem shiftRight_eq_div (x k : Nat) : x >>> k = x / 2 ^ k := Nat.shiftRight_eq_div_pow x k

/-- `finish`'s second loop: the length in bits, big-endian, in the last
eight octets. -/
theorem sha1_finish_loop1_spec (blk : Std.Array U8 64#usize) (bits : U64) :
    fictionet_kdf.sha1.Sha1.Insts.Fictionet_kdfIncrementalHashSha1State.finish_loop1 blk bits 0#usize
      ⦃ r => r.val = blk.val.take 56 ++ Wire.beBytes 8 bits.val ⦄ := by
  unfold fictionet_kdf.sha1.Sha1.Insts.Fictionet_kdfIncrementalHashSha1State.finish_loop1
  apply loop.spec_decr_nat (fun p => 8 - p.2.val)
    (fun p => p.2.val ≤ 8 ∧
      p.1.val = blk.val.take 56 ++ (Wire.beBytes 8 bits.val).take p.2.val ++ blk.val.drop (56 + p.2.val))
  · rintro ⟨b, j⟩ ⟨hj, hb⟩
    dsimp only at hj hb
    simp only [fictionet_kdf.sha1.Sha1.Insts.Fictionet_kdfIncrementalHashSha1State.finish_loop1.body]
    have hl : blk.val.length = 64 := by simp
    split
    · rename_i hlt
      have hlt' : j.val < 8 := (UScalar.lt_equiv _ _).mp hlt
      step* by scalar_tac
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      have hv : i5 = (Wire.beBytes 8 bits.val)[j.val]'(by simp; omega) := by
        rw [beBytes_getElem _ _ _ hlt', i5_post, cast_u8_of, i3_post, i2_post, i1_post, shiftRight_eq_div]
        congr 1
        rw [show 56 - 8 * j.val = 8 * (8 - 1 - j.val) by omega, Nat.pow_mul]
      rw [a_post, Array.set_val_eq, hb, i4_post, i6_post, hv]
      exact set_put_step blk.val _ 56 j.val (by simp; omega) (by simp)
    · have : j.val = 8 := by have := (UScalar.lt_equiv j 8#usize).not.mp ‹_›; simp at this; omega
      simp only [WP.spec_ok]
      rw [hb, this, List.take_of_length_le (l := Wire.beBytes 8 bits.val) (by simp),
        List.drop_of_length_le (by omega),
        List.append_nil]
  · exact ⟨by simp, by simp⟩

theorem wordsOut32_succ (i : Nat) (l : List UInt32) :
    wordsOut32 (i + 1) l = wordsOut32 i l ++ Wire.beBytes 4 (l.getD i 0).toNat := by
  simp [wordsOut32, List.range_succ]

theorem hOf_getD (h : Std.Array U32 5#usize) (i : Nat) (hi : i < 5) :
    ((hOf h).getD i 0).toNat = (h.val[i]'(by simp; omega)).val := by
  simp only [hOf]
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  simp [EntropyProofs.toNat_uint32Of]

theorem cast_shift32 (x : U32) (k : Nat) (y : U32) (hy : y.val = x.val >>> (8 * k)) :
    UScalar.cast .U8 y = Wire.byte (x.val / 256 ^ k) := by
  rw [cast_u8_of, hy, shiftRight_eq_div, Nat.pow_mul]

/-- `finish`'s last loop: the chaining value's words, big-endian, into
`out`. -/
theorem sha1_finish_loop2_spec (h : Std.Array U32 5#usize) (out0 : List U8) (hl : out0.length = 20)
    (out : Slice U8) (i : Usize) (hi : i.val ≤ 5)
    (ho : out.val = wordsOut32 i.val (hOf h) ++ out0.drop (4 * i.val)) :
    fictionet_kdf.sha1.Sha1.Insts.Fictionet_kdfIncrementalHashSha1State.finish_loop2 out h i
      ⦃ r => r.val = wordsOut32 5 (hOf h) ⦄ := by
  unfold fictionet_kdf.sha1.Sha1.Insts.Fictionet_kdfIncrementalHashSha1State.finish_loop2
  apply loop.spec_decr_nat (fun p => 5 - p.2.val)
    (fun p => p.2.val ≤ 5 ∧ p.1.val = wordsOut32 p.2.val (hOf h) ++ out0.drop (4 * p.2.val))
  · rintro ⟨o, j⟩ ⟨hj, ho⟩
    dsimp only at hj ho
    have hwl : ∀ n, (wordsOut32 n (hOf h)).length = 4 * n := fun n => length_wordsOut32 n _
    have hol : o.val.length = 20 := by rw [ho, List.length_append, hwl]; simp; omega
    simp only [fictionet_kdf.sha1.Sha1.Insts.Fictionet_kdfIncrementalHashSha1State.finish_loop2.body]
    split
    · rename_i hlt
      have hlt' : j.val < 5 := (UScalar.lt_equiv _ _).mp hlt
      step* by scalar_tac
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      set src := Wire.beBytes 4 (h.val[j.val]'(by simp; omega)).val with hsrc
      set base := wordsOut32 j.val (hOf h) ++ out0.drop (4 * j.val) with hbase
      have hbt : base.take (4 * j.val) = wordsOut32 j.val (hOf h) := List.take_left' (hwl _)
      have hbd : base.drop (4 * j.val) = out0.drop (4 * j.val) := List.drop_left' (hwl _)
      have hfit : 4 * j.val + src.length ≤ base.length := by
        simp [hsrc, hbase, hwl]; omega
      have hx : ∀ k (hk : k < 4) (y : U32),
          y.val = (h.val[j.val]'(by simp; omega)).val >>> (8 * (3 - k)) →
          UScalar.cast .U8 y = src[k]'(by simp [hsrc]; omega) := by
        intro k hk y hy
        simp only [hsrc]
        rw [beBytes_getElem _ _ _ hk, cast_shift32 _ (3 - k) y hy]
      have s0 : o.val = base.take (4 * j.val) ++ src.take 0 ++ base.drop (4 * j.val) := by
        rw [ho, hbt, List.take_zero, List.append_nil, hbd]
      have v0 : i3 = src[0]'(by simp [hsrc]) := by
        rw [i3_post]; exact hx 0 (by decide) i2 (by rw [i2_post, i1_post])
      have v1 : i6 = src[1]'(by simp [hsrc]) := by
        rw [i6_post]; exact hx 1 (by decide) i4 (by rw [i4_post, i1_post])
      have v2 : i9 = src[2]'(by simp [hsrc]) := by
        rw [i9_post]; exact hx 2 (by decide) i7 (by rw [i7_post, i1_post])
      have v3 : i11 = src[3]'(by simp [hsrc]) := by
        rw [i11_post]; exact hx 3 (by decide) i1 (by rw [i1_post]; simp)
      have w0 := set_put_step base src (4 * j.val) 0 (by simp [hsrc]) hfit
      have w1 := set_put_step base src (4 * j.val) 1 (by simp [hsrc]) hfit
      have w2 := set_put_step base src (4 * j.val) 2 (by simp [hsrc]) hfit
      have w3 := set_put_step base src (4 * j.val) 3 (by simp [hsrc]) hfit
      simp only [Nat.add_zero] at w0
      rw [s_post, Slice.set_val_eq, out3_post, Slice.set_val_eq, out2_post, Slice.set_val_eq,
        out1_post, Slice.set_val_eq, s0, at_post, v0, w0, i5_post, at_post, v1, w1, i8_post,
        at_post, v2, w2, i10_post, at_post, v3, w3]
      rw [hbt, List.take_of_length_le (by simp [hsrc]), hbase,
        show 4 * j.val + (3 + 1) = (wordsOut32 j.val (hOf h)).length + 4 by rw [hwl], drop_after,
        List.drop_drop, i12_post, wordsOut32_succ, hOf_getD h j.val hlt',
        show 4 * j.val + 4 = 4 * (j.val + 1) by omega]
    · have : j.val = 5 := by have := (UScalar.lt_equiv j 5#usize).not.mp ‹_›; simp at this; omega
      simp only [WP.spec_ok]
      rw [ho, this, List.drop_of_length_le (by omega), List.append_nil]
  · exact ⟨hi, ho⟩

/-! ## The padded message (RFC 6234 4.1) -/

theorem byte_80 : Wire.byte 0x80 = 128#u8 := by decide

/-- The padded message is the full blocks followed by the padded rest. -/
theorem chunks_mdPad (m : Wire.Bytes) :
    let p := mdPad 64 8 m
    chunks 64 p.length p = fullBlocks m ++
      chunks 64 (m.drop (fullLen m) ++ [128#u8] ++
        List.replicate ((119 - m.length % 64) % 64) 0#u8 ++ Wire.beBytes 8 (8 * m.length)).length
        (m.drop (fullLen m) ++ [128#u8] ++
          List.replicate ((119 - m.length % 64) % 64) 0#u8 ++ Wire.beBytes 8 (8 * m.length)) := by
  intro p
  have hp : p = m.take (fullLen m) ++ (m.drop (fullLen m) ++ [128#u8] ++
      List.replicate ((119 - m.length % 64) % 64) 0#u8 ++ Wire.beBytes 8 (8 * m.length)) := by
    simp only [p, mdPad, byte_80, zeros_eq, List.append_assoc]
    rw [← List.append_assoc (m.take _), List.take_append_drop]
  rw [hp, chunks_append_full (by decide) (m.length / 64) _ _ (by simp [fullLen]; omega)]
  rfl

/-- A rest shorter than 56 octets pads to one block. -/
theorem chunks_tail_one (r : Wire.Bytes) (n : Nat) (hr : r.length < 56) :
    chunks 64 (r ++ [128#u8] ++ List.replicate ((119 - r.length) % 64) 0#u8 ++ Wire.beBytes 8 n).length
      (r ++ [128#u8] ++ List.replicate ((119 - r.length) % 64) 0#u8 ++ Wire.beBytes 8 n) =
      [r ++ [128#u8] ++ List.replicate (55 - r.length) 0#u8 ++ Wire.beBytes 8 n] := by
  rw [show (119 - r.length) % 64 = 55 - r.length by omega]
  have := chunks_block (n := 64) (by decide)
    (r ++ [128#u8] ++ List.replicate (55 - r.length) 0#u8 ++ Wire.beBytes 8 n) [] (by simp; omega)
  simpa [chunks_nil] using this

/-- A rest of 56 octets or more pads to two blocks. -/
theorem chunks_tail_two (r : Wire.Bytes) (n : Nat) (hr : 56 ≤ r.length) (hr' : r.length < 64) :
    chunks 64 (r ++ [128#u8] ++ List.replicate ((119 - r.length) % 64) 0#u8 ++ Wire.beBytes 8 n).length
      (r ++ [128#u8] ++ List.replicate ((119 - r.length) % 64) 0#u8 ++ Wire.beBytes 8 n) =
      [r ++ [128#u8] ++ List.replicate (63 - r.length) 0#u8,
        List.replicate 56 0#u8 ++ Wire.beBytes 8 n] := by
  rw [show (119 - r.length) % 64 = (63 - r.length) + 56 by omega, ← List.replicate_append_replicate]
  have e : r ++ [128#u8] ++ (List.replicate (63 - r.length) 0#u8 ++ List.replicate 56 0#u8) ++
      Wire.beBytes 8 n = (r ++ [128#u8] ++ List.replicate (63 - r.length) 0#u8) ++
        (List.replicate 56 0#u8 ++ Wire.beBytes 8 n) := by simp
  rw [e, chunks_block (by decide) _ _ (by simp; omega)]
  have := chunks_block (n := 64) (by decide) (List.replicate 56 0#u8 ++ Wire.beBytes 8 n) []
    (by simp)
  simpa [chunks_nil] using this

theorem fold_compress_append (l1 l2 : List Wire.Bytes) :
    (l1 ++ l2).foldl Sha1.compress Sha1.h0 = l2.foldl Sha1.compress (l1.foldl Sha1.compress Sha1.h0) :=
  List.foldl_append

/-- `finish`: the SHA-1 digest of the message the state stands for. -/
theorem sha1_finish_spec (m : Wire.Bytes) (s : fictionet_kdf.sha1.Sha1State) (hs : Absorbs m s)
    (out : Slice U8) (hout : out.val.length = 20) :
    fictionet_kdf.sha1.Sha1.Insts.Fictionet_kdfIncrementalHashSha1State.finish s out ⦃ r =>
      r.val = sha1Digest m ⦄ := by
  obtain ⟨⟨hh, hused, hb⟩, hlen⟩ := hs
  have hu : s.used.val < 64 := by rw [hused]; omega
  have hR : (m.drop (fullLen m)).length = s.used.val := by simp [fullLen]; omega
  have hbl : s.block.val.length = 64 := by simp
  unfold fictionet_kdf.sha1.Sha1.Insts.Fictionet_kdfIncrementalHashSha1State.finish
  step as ⟨a, ha⟩
  step as ⟨i, hi⟩
  apply WP.spec_bind (sha1_finish_loop0_spec a i (by omega))
  intro blk hblk
  have hblk' : blk.val = m.drop (fullLen m) ++ [128#u8] ++ List.replicate (63 - s.used.val) 0#u8 := by
    rw [hblk, ha, Array.set_val_eq, hi, ← hb, List.take_succ_eq_append_getElem (by simp; omega),
      List.take_set_of_le (Nat.le_refl _)]
    simp only [List.getElem_set_self, List.append_assoc, List.singleton_append]
    congr 2
    congr 1
    omega
  have hsd : sha1Digest m = wordsOut32 5 ((chunks 64 (mdPad 64 8 m).length (mdPad 64 8 m)).foldl
      Sha1.compress Sha1.h0) := rfl
  have hbits : ∀ bits : U64, bits = core.num.U64.wrapping_mul s.length 8#u64 →
      Wire.beBytes 8 bits.val = Wire.beBytes 8 (8 * m.length) := by
    intro bits hbits
    rw [hbits, core.num.U64.wrapping_mul_val_eq, hlen, ← beBytes_mod 8 (8 * m.length)]
    congr 1
    simp only [UScalar.size, UScalarTy.U64_numBits_eq, show (8#u64 : U64).val = 8 from rfl]
    omega
  split
  · rename_i hge
    have hge' : 56 ≤ s.used.val := by scalar_tac
    step with compress_spec s.h blk as ⟨h1, hh1⟩
    step as ⟨bits, hbits'⟩
    apply WP.spec_bind (sha1_finish_loop1_spec (Array.repeat 64#usize 0#u8) bits)
    intro blk2 hblk2
    step with compress_spec h1 blk2 as ⟨h2, hh2⟩
    apply WP.spec_mono (sha1_finish_loop2_spec h2 out.val hout out 0#usize (by simp) (by simp [wordsOut32]))
    intro r hr
    rw [hr, hsd, chunks_mdPad,
      ← show (m.drop (fullLen m)).length = m.length % 64 by rw [hR, hused],
      chunks_tail_two _ _ (by rw [hR]; exact hge') (by rw [hR]; exact hu), fold_compress_append,
      ← hh, hh2, hh1, hblk2, hblk', hbits bits hbits', hR]
    simp [Array.repeat_val]
  · rename_i hlt
    have hlt' : s.used.val < 56 := by scalar_tac
    step as ⟨bits, hbits'⟩
    apply WP.spec_bind (sha1_finish_loop1_spec blk bits)
    intro blk2 hblk2
    step with compress_spec s.h blk2 as ⟨h2, hh2⟩
    apply WP.spec_mono (sha1_finish_loop2_spec h2 out.val hout out 0#usize (by simp) (by simp [wordsOut32]))
    intro r hr
    rw [hr, hsd, chunks_mdPad,
      ← show (m.drop (fullLen m)).length = m.length % 64 by rw [hR, hused],
      chunks_tail_one _ _ (by rw [hR]; exact hlt'), fold_compress_append, ← hh, hh2, hblk2, hblk',
      hbits bits hbits', hR]
    simp only [List.foldl_cons, List.foldl_nil]
    congr 2
    rw [show m.drop (fullLen m) ++ [128#u8] ++ List.replicate (63 - s.used.val) 0#u8 =
        (m.drop (fullLen m) ++ [128#u8] ++ List.replicate (55 - s.used.val) 0#u8) ++
          List.replicate 8 0#u8 by
        rw [List.append_assoc _ _ (List.replicate 8 _), List.replicate_append_replicate]
        congr 2; omega,
      List.take_left' (by simp [hR]; omega)]

/-! ## The translated SHA-1 computes SHA-1 -/

/-- The state `start` returns. -/
def sha1Start : fictionet_kdf.sha1.Sha1State :=
  { h := fictionet_kdf.sha1.H0, block := Array.repeat 64#usize 0#u8, used := 0#usize, length := 0#u64 }

/-- `start`: the empty message (RFC 6234 6.1, H(0)). -/
theorem sha1_start_spec :
    fictionet_kdf.sha1.Sha1.Insts.Fictionet_kdfIncrementalHashSha1State.start ⦃ s =>
      s = sha1Start ∧ Absorbs [] s ⦄ := by
  simp only [fictionet_kdf.sha1.Sha1.Insts.Fictionet_kdfIncrementalHashSha1State.start,
    WP.spec_ok]
  refine ⟨rfl, ⟨?_, by simp, by simp⟩, by simp⟩
  have : hOf fictionet_kdf.sha1.H0 = Sha1.h0 := by
    simp only [hOf, fictionet_kdf.sha1.H0, Array.make_val]
    decide
  simp [this, fullBlocks, fullLen, chunks_nil]

/-- The translated SHA-1 as a Lean incremental hash: `update` and `finish`
are the translation's, on octet strings that fit in a slice. -/
def sha1Hash : CryptoSpec.IncrementalHash fictionet_kdf.sha1.Sha1State where
  outLen := 20
  blockLen := 64
  init := sha1Start
  update s d :=
    if h : d.length ≤ Usize.max then
      match EntropyProofs.toOption
          (fictionet_kdf.sha1.Sha1.Insts.Fictionet_kdfIncrementalHashSha1State.update s
            (Slice.from d h)) with
      | some s' => s'
      | none => s
    else s
  finish s :=
    match EntropyProofs.toOption
        (fictionet_kdf.sha1.Sha1.Insts.Fictionet_kdfIncrementalHashSha1State.finish s
          (Slice.from (zeros 20) (by simp; scalar_tac))) with
    | some r => r.val
    | none => []

theorem sha1Hash_update (m : Wire.Bytes) (s : fictionet_kdf.sha1.Sha1State) (hs : Absorbs m s)
    (d : Wire.Bytes) (hd : d.length ≤ sliceMax) : Absorbs (m ++ d) (sha1Hash.update s d) := by
  have hd' : d.length ≤ Usize.max := le_trans hd sliceMax_le
  obtain ⟨s', h1, h2⟩ := TableProofs.ok_of_spec (sha1_update_spec m s hs (Slice.from d hd'))
  simp only [sha1Hash, hd', ↓reduceDIte, h1, EntropyProofs.toOption_ok]
  simpa [Slice.from_val] using h2

theorem sha1Hash_fold (parts : List Wire.Bytes) (hp : Fits parts) :
    ∀ (m : Wire.Bytes) (s : fictionet_kdf.sha1.Sha1State), Absorbs m s →
      Absorbs (m ++ parts.flatten) (parts.foldl sha1Hash.update s) := by
  induction parts with
  | nil => intro m s hs; simpa using hs
  | cons p ps ih =>
    intro m s hs
    have hps : Fits ps := fun q hq => hp q (List.mem_cons_of_mem _ hq)
    have := ih hps (m ++ p) (sha1Hash.update s p) (sha1Hash_update m s hs p (hp p (by simp)))
    simpa [List.append_assoc] using this

/-- `CryptoImpl.Obligations.sha1_computes` for the translated SHA-1: absorbing
any parts that fit in slices and finishing gives FIPS 180-4's SHA-1 of their
concatenation. -/
theorem sha1_computes : sha1Hash.Computes CryptoSpec.sha1 := by
  refine ⟨rfl, rfl, fun parts hp => ?_⟩
  have hstart : Absorbs [] sha1Start := by
    obtain ⟨s, _, he, ha⟩ := TableProofs.ok_of_spec sha1_start_spec
    simpa only [he] using ha
  have hs := sha1Hash_fold parts hp [] sha1Start hstart
  simp only [List.nil_append] at hs
  obtain ⟨r, h1, h2⟩ := TableProofs.ok_of_spec (sha1_finish_spec _ _ hs
    (Slice.from (zeros 20) (by simp; scalar_tac)) (by simp [Slice.from_val]))
  dsimp only [sha1Hash] at h1 ⊢
  rw [h1, EntropyProofs.toOption_ok]
  exact h2

#print axioms sha1_computes

/-! ## The RFC 6234 examples, through the translation -/

set_option maxRecDepth 100000 in
/-- RFC 6234 8.5, TEST1 ("abc") and TEST2_1, absorbed in two parts that split
the second message across its first block. -/
theorem sha1_rfc6234 :
    sha1Hash.finish (sha1Hash.update sha1Start (ascii "abc")) =
      hex "a9993e364706816aba3e25717850c26c9cd0d89d" ∧
    sha1Hash.finish (sha1Hash.update (sha1Hash.update sha1Start
        (ascii "abcdbcdecdefdefgefghfghighijhijkijk"))
        (ascii "ljklmklmnlmnomnopnopq")) =
      hex "84983e441c3bd26ebaae4aa1f95129e5e54670f1" := by
  constructor
  · have := sha1_computes.2.2 [ascii "abc"]
      (fits_singleton (by exact le_trans (by decide +kernel) sliceMax_ge))
    simp only [List.foldl_cons, List.foldl_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil] at this
    exact this.trans (by decide +kernel)
  · have := sha1_computes.2.2 [ascii "abcdbcdecdefdefgefghfghighijhijkijk",
      ascii "ljklmklmnlmnomnopnopq"]
      (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with hp | hp <;> rw [hp] <;>
          exact le_trans (by decide +kernel) sliceMax_ge)
    simp only [List.foldl_cons, List.foldl_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil] at this
    exact this.trans (by decide +kernel)

end CryptoProofs
