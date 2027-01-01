import KdfProofs.Lemmas.Hash

/-! # SHA-256, over the translation

Theorems about the Aeneas translation of `crates/base/crypto/kdf/src/sha256.rs`,
one per translated function, for every input. `compress_spec` proves the
compression function matches `CryptoSpec.Sha256.compress` (RFC 6234 6.2).
`sha256_computes` proves `CryptoImpl.Obligations.sha256_computes`: absorbing
any sequence of slices and finishing gives FIPS 180-4's SHA-256 of their
concatenation.
-/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace CryptoProofs

open CryptoSpec CryptoProofs.Hash
open EntropyProofs (uint32Of uint32Of_wrapping_add uint32Of_xor uint32Of_eq_ofNat)

namespace Sha256Proof

/-- The chaining value as the spec's 8 words. -/
def hOf (h : Std.Array U32 8#usize) : List UInt32 := h.val.map uint32Of

/-- Word `j` of a 64-octet block, big-endian (RFC 6234 6.2 step 1). -/
def blockWord (block : Wire.Bytes) (j : Nat) : UInt32 := word32 ((block.drop (4 * j)).take 4)

/-- The schedule after `n` of its 48 computed words. -/
def schedPart (block : Wire.Bytes) (n : Nat) : _root_.Array UInt32 :=
  (List.range n).foldl (fun (w : _root_.Array UInt32) i =>
    let t := i + 16
    let x := w.getD (t - 15) 0
    let y := w.getD (t - 2) 0
    let s0 := Sha256.rotr x 7 ^^^ Sha256.rotr x 18 ^^^ (x >>> 3)
    let s1 := Sha256.rotr y 17 ^^^ Sha256.rotr y 19 ^^^ (y >>> 10)
    w.push (s1 + w.getD (t - 7) 0 + s0 + w.getD (t - 16) 0))
    ((List.range 16).map (blockWord block)).toArray

theorem schedule_eq (block : Wire.Bytes) : Sha256.schedule block = schedPart block 48 := rfl

theorem schedPart_succ (block : Wire.Bytes) (n : Nat) :
    (schedPart block (n + 1)).toList = (schedPart block n).toList ++
      [let t := n + 16
       let w := schedPart block n
       let x := w.getD (t - 15) 0
       let y := w.getD (t - 2) 0
       let s0 := Sha256.rotr x 7 ^^^ Sha256.rotr x 18 ^^^ (x >>> 3)
       let s1 := Sha256.rotr y 17 ^^^ Sha256.rotr y 19 ^^^ (y >>> 10)
       s1 + w.getD (t - 7) 0 + s0 + w.getD (t - 16) 0] := by
  simp [schedPart, List.range_succ, List.foldl_append]

theorem k_eq : fictionet_kdf.sha256.K.val.map uint32Of = Sha256.k.toList := by
  simp only [fictionet_kdf.sha256.K, Array.make_val]
  decide

theorem k_getElem (t : Nat) (ht : t < 64) :
    uint32Of (fictionet_kdf.sha256.K.val[t]'(by simp; omega)) = Sha256.k.getD t 0 := by
  rw [← arr_getD _ _ (0 : UInt32) rfl, ← k_eq, List.getD_eq_getElem _ _ (by simp; omega)]
  simp

/-! ## Message schedule -/

theorem schedule_loop0_spec (block : Std.Array U8 64#usize) (w : Std.Array U32 64#usize)
    (t : Usize) (ht : t.val ≤ 16)
    (hw : (w.val.take t.val).map uint32Of = (List.range t.val).map (blockWord block.val)) :
    fictionet_kdf.sha256.schedule_loop0 block w t ⦃ r =>
      r.2.val = 16 ∧ (r.1.val.take 16).map uint32Of = (List.range 16).map (blockWord block.val) ⦄ := by
  unfold fictionet_kdf.sha256.schedule_loop0
  apply loop.spec_decr_nat (fun p => 16 - p.2.val)
    (fun p => p.2.val ≤ 16 ∧
      (p.1.val.take p.2.val).map uint32Of = (List.range p.2.val).map (blockWord block.val))
  · rintro ⟨w, t⟩ ⟨ht, hw⟩
    dsimp only at ht hw
    simp only [fictionet_kdf.sha256.schedule_loop0.body, EntropyProofs.from_u8]
    split
    · rename_i hlt
      have hlt' : t.val < 16 := (UScalar.lt_equiv _ _).mp hlt
      have hb := Wire.val_lt
      step* by scalar_tac
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      have hv : uint32Of i16 = blockWord block.val t.val := by
        obtain ⟨_, heq⟩ := word32_val (block.val[4 * t.val]'(by simp; omega))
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

theorem schedule_loop1_spec (block : Wire.Bytes) (w : Std.Array U32 64#usize)
    (t : Usize) (ht : 16 ≤ t.val ∧ t.val ≤ 64)
    (hw : (w.val.take t.val).map uint32Of = (schedPart block (t.val - 16)).toList) :
    fictionet_kdf.sha256.schedule_loop1 w t ⦃ r =>
      r.val.map uint32Of = (Sha256.schedule block).toList ⦄ := by
  unfold fictionet_kdf.sha256.schedule_loop1
  apply loop.spec_decr_nat (fun p => 64 - p.2.val)
    (fun p => (16 ≤ p.2.val ∧ p.2.val ≤ 64) ∧
      (p.1.val.take p.2.val).map uint32Of = (schedPart block (p.2.val - 16)).toList)
  · rintro ⟨w, t⟩ ⟨⟨ht0, ht⟩, hw⟩
    dsimp only at ht0 ht hw
    simp only [fictionet_kdf.sha256.schedule_loop1.body]
    have hwl : w.val.length = 64 := by simp
    split
    · rename_i hlt
      have hlt' : t.val < 64 := (UScalar.lt_equiv _ _).mp hlt
      have hg := fun j (hj : j < t.val) =>
        getElem_of_take_map w.val uint32Of t.val j _ hw hj (by omega)
      step* by scalar_tac
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      rw [t1_post, a_post, Array.set_val_eq, take_succ_set _ _ _ _ (by omega), hw,
        show t.val + 1 - 16 = t.val - 16 + 1 by omega, schedPart_succ]
      congr 2
      have hs0 : uint32Of s0 = Sha256.rotr (uint32Of x) 7 ^^^ Sha256.rotr (uint32Of x) 18 ^^^
          (uint32Of x >>> 3) := by
        have hbv : uint32Of s0 = uint32Of i2 ^^^ uint32Of i3 ^^^ uint32Of i5 := by
          simp only [uint32Of, s0_post1, i4_post1]; rfl
        rw [hbv, i2_post, uint32Of_rotate_right x 7#u32 (by decide) (by decide),
          i3_post, uint32Of_rotate_right x 18#u32 (by decide) (by decide),
          uint32Of_shr x i5 3 (by decide) (by simpa using i5_post)]
        rfl
      have hs1 : uint32Of s1 = Sha256.rotr (uint32Of y) 17 ^^^ Sha256.rotr (uint32Of y) 19 ^^^
          (uint32Of y >>> 10) := by
        have hbv : uint32Of s1 = uint32Of i6 ^^^ uint32Of i7 ^^^ uint32Of i9 := by
          simp only [uint32Of, s1_post1, i8_post1]; rfl
        rw [hbv, i6_post, uint32Of_rotate_right y 17#u32 (by decide) (by decide),
          i7_post, uint32Of_rotate_right y 19#u32 (by decide) (by decide),
          uint32Of_shr y i9 10 (by decide) (by simpa using i9_post)]
        rfl
      rw [i16_post, uint32Of_wrapping_add, i13_post, uint32Of_wrapping_add, i12_post,
        uint32Of_wrapping_add, hs0, hs1,
        x_post, y_post, i11_post, i15_post,
        hg _ (by scalar_tac), hg _ (by scalar_tac), hg _ (by scalar_tac), hg _ (by scalar_tac),
        i_post, i1_post, i10_post, i14_post,
        arr_getD _ _ (0 : UInt32) rfl, arr_getD _ _ (0 : UInt32) rfl,
        arr_getD _ _ (0 : UInt32) rfl, arr_getD _ _ (0 : UInt32) rfl]
      simp [show t.val - 16 + 16 = t.val by omega]
    · have : t.val = 64 := by have := (UScalar.lt_equiv t 64#usize).not.mp ‹_›; simp at this; omega
      simp only [WP.spec_ok]
      rw [this, List.take_of_length_le (by simp)] at hw
      rw [hw, schedule_eq]
  · exact ⟨ht, hw⟩

theorem schedule_spec (block : Std.Array U8 64#usize) :
    fictionet_kdf.sha256.schedule block ⦃ w =>
      w.val.map uint32Of = (Sha256.schedule block.val).toList ⦄ := by
  unfold fictionet_kdf.sha256.schedule
  apply WP.spec_bind (schedule_loop0_spec block (Array.repeat 64#usize 0#u32) 0#usize (by simp)
    (by simp))
  rintro ⟨w1, t⟩ ⟨ht, hw1⟩
  dsimp only at ht hw1
  exact schedule_loop1_spec block.val w1 t (by omega)
    (by rw [ht]; simpa [schedPart] using hw1)

/-! ## Compression -/

/-- One round of RFC 6234 6.2 step 3, as `CryptoSpec.Sha256.compress` writes it. -/
def roundStep (w : _root_.Array UInt32) (s : List UInt32) (t : Nat) : List UInt32 :=
  let a := s.getD 0 0; let b := s.getD 1 0; let c := s.getD 2 0; let d := s.getD 3 0
  let e := s.getD 4 0; let f := s.getD 5 0; let g := s.getD 6 0; let hh := s.getD 7 0
  let t1 := hh + (Sha256.rotr e 6 ^^^ Sha256.rotr e 11 ^^^ Sha256.rotr e 25) +
    ((e &&& f) ^^^ ((~~~ e) &&& g)) + Sha256.k.getD t 0 + w.getD t 0
  let t2 := (Sha256.rotr a 2 ^^^ Sha256.rotr a 13 ^^^ Sha256.rotr a 22) +
    ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
  [t1 + t2, a, b, c, d + t1, e, f, g]

theorem compress_eq (h : List UInt32) (block : Wire.Bytes) :
    Sha256.compress h block =
      List.zipWith (· + ·) h ((List.range 64).foldl (roundStep (Sha256.schedule block)) h) := rfl

def stateList (a b c d e f g hh : U32) : List UInt32 :=
  [uint32Of a, uint32Of b, uint32Of c, uint32Of d, uint32Of e, uint32Of f, uint32Of g, uint32Of hh]

theorem compress_loop_spec (block : Wire.Bytes) (w : Std.Array U32 64#usize)
    (hw : w.val.map uint32Of = (Sha256.schedule block).toList) (init : List UInt32)
    (a b c d e f g hh : U32) (t : Usize) (ht : t.val ≤ 64)
    (hs : stateList a b c d e f g hh = (List.range t.val).foldl (roundStep (Sha256.schedule block)) init) :
    fictionet_kdf.sha256.compress_loop w a b c d e f g hh t ⦃ r =>
      stateList r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2.1 r.2.2.2.2.2.2.1
        r.2.2.2.2.2.2.2 = (List.range 64).foldl (roundStep (Sha256.schedule block)) init ⦄ := by
  unfold fictionet_kdf.sha256.compress_loop
  apply loop.spec_decr_nat (fun p => 64 - p.2.2.2.2.2.2.2.2.val)
    (fun p => p.2.2.2.2.2.2.2.2.val ≤ 64 ∧
      stateList p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.1 =
      (List.range p.2.2.2.2.2.2.2.2.val).foldl (roundStep (Sha256.schedule block)) init)
  · rintro ⟨a, b, c, d, e, f, g, hh, t⟩ ⟨ht, hs⟩
    dsimp only at ht hs
    simp only [fictionet_kdf.sha256.compress_loop.body]
    split
    · rename_i hlt
      have hlt' : t.val < 64 := (UScalar.lt_equiv _ _).mp hlt
      have hwt : uint32Of (w.val[t.val]'(by simp; omega)) = (Sha256.schedule block).getD t.val 0 := by
        rw [← arr_getD _ _ (0 : UInt32) rfl, ← hw, List.getD_eq_getElem _ _ (by simp; omega)]
        simp
      have hkt : uint32Of (fictionet_kdf.sha256.K.val[t.val]'(by simp; omega)) =
          Sha256.k.getD t.val 0 := k_getElem t.val hlt'
      step* by scalar_tac
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [t3_post, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hs]
      have hs1 : uint32Of s1 = Sha256.rotr (uint32Of e) 6 ^^^ Sha256.rotr (uint32Of e) 11 ^^^
          Sha256.rotr (uint32Of e) 25 := by
        have hbv : uint32Of s1 = uint32Of i ^^^ uint32Of i1 ^^^ uint32Of i3 := by
          simp only [uint32Of, s1_post1, i2_post1]; rfl
        rw [hbv, i_post, uint32Of_rotate_right e 6#u32 (by decide) (by decide),
          i1_post, uint32Of_rotate_right e 11#u32 (by decide) (by decide),
          i3_post, uint32Of_rotate_right e 25#u32 (by decide) (by decide)]
        rfl
      have hch : uint32Of ch = (uint32Of e &&& uint32Of f) ^^^ ((~~~ uint32Of e) &&& uint32Of g) := by
        simp only [uint32Of, ch_post1, i4_post1, i6_post1, i5_post]; rfl
      have hs0 : uint32Of s0 = Sha256.rotr (uint32Of a) 2 ^^^ Sha256.rotr (uint32Of a) 13 ^^^
          Sha256.rotr (uint32Of a) 22 := by
        have hbv : uint32Of s0 = uint32Of i12 ^^^ uint32Of i13 ^^^ uint32Of i15 := by
          simp only [uint32Of, s0_post1, i14_post1]; rfl
        rw [hbv, i12_post, uint32Of_rotate_right a 2#u32 (by decide) (by decide),
          i13_post, uint32Of_rotate_right a 13#u32 (by decide) (by decide),
          i15_post, uint32Of_rotate_right a 22#u32 (by decide) (by decide)]
        rfl
      have hmaj : uint32Of maj = (uint32Of a &&& uint32Of b) ^^^ (uint32Of a &&& uint32Of c) ^^^
          (uint32Of b &&& uint32Of c) := by
        simp only [uint32Of, maj_post1, i18_post1, i16_post1, i17_post1, i19_post1]; rfl
      have ht1 : uint32Of t1 = uint32Of hh + uint32Of s1 + uint32Of ch +
          Sha256.k.getD t.val 0 + (Sha256.schedule block).getD t.val 0 := by
        rw [t1_post, uint32Of_wrapping_add, i10_post, uint32Of_wrapping_add,
          i8_post, uint32Of_wrapping_add, i7_post, uint32Of_wrapping_add,
          i9_post, i11_post, hkt, hwt]
      have ht2 : uint32Of t2 = uint32Of s0 + uint32Of maj := by
        rw [t2_post, uint32Of_wrapping_add]
      simp only [stateList, roundStep, List.getD_cons_zero, List.getD_cons_succ,
        a1_post, e1_post, uint32Of_wrapping_add, ht1, ht2, hs1, hch, hs0, hmaj]
    · have : t.val = 64 := by have := (UScalar.lt_equiv t 64#usize).not.mp ‹_›; simp at this; omega
      simp only [WP.spec_ok]
      rw [← this]
      exact hs
  · exact ⟨ht, hs⟩

theorem compress_spec (h : Std.Array U32 8#usize) (block : Std.Array U8 64#usize) :
    fictionet_kdf.sha256.compress h block ⦃ h' => hOf h' = Sha256.compress (hOf h) block.val ⦄ := by
  unfold fictionet_kdf.sha256.compress
  apply WP.spec_bind (schedule_spec block)
  intro w hw
  have hl : h.val.length = 8 := by simp
  step as ⟨a, ha⟩; step as ⟨b, hb⟩; step as ⟨c, hc⟩; step as ⟨d, hd⟩
  step as ⟨e, he⟩; step as ⟨f, hf⟩; step as ⟨g, hg⟩; step as ⟨hh, hhh⟩
  apply WP.spec_bind (compress_loop_spec block.val w hw (stateList a b c d e f g hh)
    a b c d e f g hh 0#usize (by simp) (by simp))
  rintro ⟨a1, b1, c1, d1, e1, f1, g1, hh1⟩ hr
  dsimp only at hr
  step* by scalar_tac
  have hv : ∃ x0 x1 x2 x3 x4 x5 x6 x7, h.val = [x0, x1, x2, x3, x4, x5, x6, x7] := by
    match h.val, hl with
    | [x0, x1, x2, x3, x4, x5, x6, x7], _ => exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, rfl⟩
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, hx⟩ := hv
  have ea : a = x0 := by rw [ha]; simp [hx]
  have eb : b = x1 := by rw [hb]; simp [hx]
  have ec : c = x2 := by rw [hc]; simp [hx]
  have ed : d = x3 := by rw [hd]; simp [hx]
  have ee : e = x4 := by rw [he]; simp [hx]
  have ef : f = x5 := by rw [hf]; simp [hx]
  have eg : g = x6 := by rw [hg]; simp [hx]
  have ehh : hh = x7 := by rw [hhh]; simp [hx]
  have e0 : i = x0 := by rw [i_post]; simp [hx]
  have v1 : h1.val = [i1, x1, x2, x3, x4, x5, x6, x7] := by rw [h1_post, Array.set_val_eq, hx]; rfl
  have e2 : i2 = x1 := by rw [i2_post]; simp [v1]
  have v2 : h2.val = [i1, i3, x2, x3, x4, x5, x6, x7] := by rw [h2_post, Array.set_val_eq, v1]; rfl
  have e4 : i4 = x2 := by rw [i4_post]; simp [v2]
  have v3 : h3.val = [i1, i3, i5, x3, x4, x5, x6, x7] := by rw [h3_post, Array.set_val_eq, v2]; rfl
  have e6 : i6 = x3 := by rw [i6_post]; simp [v3]
  have v4 : h4.val = [i1, i3, i5, i7, x4, x5, x6, x7] := by rw [h4_post, Array.set_val_eq, v3]; rfl
  have e8 : i8 = x4 := by rw [i8_post]; simp [v4]
  have v5 : h5.val = [i1, i3, i5, i7, i9, x5, x6, x7] := by rw [h5_post, Array.set_val_eq, v4]; rfl
  have e10 : i10 = x5 := by rw [i10_post]; simp [v5]
  have v6 : h6.val = [i1, i3, i5, i7, i9, i11, x6, x7] := by rw [h6_post, Array.set_val_eq, v5]; rfl
  have e12 : i12 = x6 := by rw [i12_post]; simp [v6]
  have v7 : h7.val = [i1, i3, i5, i7, i9, i11, i13, x7] := by rw [h7_post, Array.set_val_eq, v6]; rfl
  have e14 : i14 = x7 := by rw [i14_post]; simp [v7]
  have v8 : h'.val = [i1, i3, i5, i7, i9, i11, i13, i15] := by rw [h'_post, Array.set_val_eq, v7]; rfl
  rw [compress_eq]
  rw [ea, eb, ec, ed, ee, ef, eg, ehh] at hr
  have hinit : stateList x0 x1 x2 x3 x4 x5 x6 x7 = hOf h := by simp [stateList, hOf, hx]
  rw [hinit] at hr
  rw [← hr]
  simp [hOf, stateList, hx, v8, i1_post, i3_post, i5_post, i7_post, i9_post, i11_post, i13_post,
    i15_post, e0, e2, e4, e6, e8, e10, e12, e14, uint32Of_wrapping_add]

/-! ## Absorbing a message -/

def fullLen (m : Wire.Bytes) : Nat := 64 * (m.length / 64)

def fullBlocks (m : Wire.Bytes) : List Wire.Bytes :=
  chunks 64 (m.take (fullLen m)).length (m.take (fullLen m))

def AbsorbsParts (m : Wire.Bytes) (h : Std.Array U32 8#usize) (block : Std.Array U8 64#usize)
    (used : Usize) : Prop :=
  hOf h = (fullBlocks m).foldl Sha256.compress Sha256.h0 ∧ used.val = m.length % 64 ∧
    block.val.take used.val = m.drop (fullLen m)

def Absorbs (m : Wire.Bytes) (s : fictionet_kdf.sha256.Sha256State) : Prop :=
  AbsorbsParts m s.h s.block s.used ∧ s.length.val = m.length % 2 ^ 64

theorem fullLen_le (m : Wire.Bytes) : fullLen m ≤ m.length := by simp only [fullLen]; omega

theorem absorbs_push (m : Wire.Bytes) (x : U8) (h : Std.Array U32 8#usize)
    (block : Std.Array U8 64#usize) (used : Usize) (ha : AbsorbsParts m h block used)
    (hu : used.val + 1 < 64) (u1 : Usize) (hu1 : u1.val = used.val + 1) :
    AbsorbsParts (m ++ [x]) h (block.set used x) u1 := by
  obtain ⟨hh, hused, hb⟩ := ha
  have hf : fullLen (m ++ [x]) = fullLen m := by simp only [fullLen, List.length_append, List.length_singleton]; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hh, fullBlocks, fullBlocks, hf, List.take_append_of_le_length (fullLen_le m)]
  · rw [hu1, List.length_append, List.length_singleton]; omega
  · rw [Array.set_val_eq, hu1, hf, List.drop_append_of_le_length (fullLen_le m), ← hb]
    rw [List.take_succ_eq_append_getElem (by simp; omega), List.take_set_of_le (Nat.le_refl _)]
    simp

theorem absorbs_full (m : Wire.Bytes) (x : U8) (h : Std.Array U32 8#usize)
    (block : Std.Array U8 64#usize) (used : Usize) (ha : AbsorbsParts m h block used)
    (hu : used.val + 1 = 64) (h' : Std.Array U32 8#usize)
    (hh' : hOf h' = Sha256.compress (hOf h) (block.set used x).val) :
    AbsorbsParts (m ++ [x]) h' (block.set used x) 0#usize := by
  obtain ⟨hh, hused, hb⟩ := ha
  have hlm : m.length % 64 = 63 := by omega
  have hf : fullLen (m ++ [x]) = fullLen m + 64 := by
    simp only [fullLen, List.length_append, List.length_singleton]; omega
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
      rw [List.take_of_length_le (by rw [hf, List.length_append, List.length_singleton]; omega)]
      rw [← List.append_assoc, List.take_append_drop]
    have hrest : (m.drop (fullLen m) ++ [x]).length = 64 := by simp; omega
    rw [hh', hh, fullBlocks, fullBlocks, htake,
      chunks_append_full (by decide) (m.length / 64) _ _ (by simp [fullLen]; omega),
      ← List.append_nil (m.drop (fullLen m) ++ [x]),
      chunks_block (by decide) _ _ hrest]
    simp [chunks_nil, List.foldl_append, hbv]
  · rw [List.length_append, List.length_singleton]; simp; omega
  · simp only [show (0#usize : Usize).val = 0 from rfl, List.take_zero]
    rw [List.drop_of_length_le (by rw [hf, List.length_append, List.length_singleton]; omega)]

theorem update_loop_spec (m : Wire.Bytes) (data : Slice U8) (h : Std.Array U32 8#usize)
    (block : Std.Array U8 64#usize) (used j : Usize) (hj : j.val ≤ data.val.length)
    (ha : AbsorbsParts (m ++ data.val.take j.val) h block used) :
    fictionet_kdf.sha256.Sha256.Insts.Fictionet_kdfIncrementalHashSha256State.update_loop
      h block used data j ⦃ r => AbsorbsParts (m ++ data.val) r.1 r.2.1 r.2.2 ⦄ := by
  unfold fictionet_kdf.sha256.Sha256.Insts.Fictionet_kdfIncrementalHashSha256State.update_loop
  apply loop.spec_decr_nat (fun p => data.val.length - p.2.2.2.val)
    (fun p => p.2.2.2.val ≤ data.val.length ∧
      AbsorbsParts (m ++ data.val.take p.2.2.2.val) p.1 p.2.1 p.2.2.1)
  · rintro ⟨h, block, used, j⟩ ⟨hj, ha⟩
    dsimp only at hj ha
    have hu : used.val < 64 := by rw [ha.2.1]; omega
    simp only [fictionet_kdf.sha256.Sha256.Insts.Fictionet_kdfIncrementalHashSha256State.update_loop.body]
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

theorem update_spec (m : Wire.Bytes) (s : fictionet_kdf.sha256.Sha256State) (hs : Absorbs m s)
    (data : Slice U8) :
    fictionet_kdf.sha256.Sha256.Insts.Fictionet_kdfIncrementalHashSha256State.update s data ⦃ s' =>
      Absorbs (m ++ data.val) s' ⦄ := by
  unfold fictionet_kdf.sha256.Sha256.Insts.Fictionet_kdfIncrementalHashSha256State.update
  step as ⟨n, hn⟩
  step as ⟨len, hlen⟩
  apply WP.spec_bind (update_loop_spec m data s.h s.block s.used 0#usize (by simp)
    (by simpa using hs.1))
  rintro ⟨h, block, used⟩ ha
  change (ok ({ h := h, block := block, used := used, length := len } :
    fictionet_kdf.sha256.Sha256State)) ⦃ s' => Absorbs (m ++ data.val) s' ⦄
  rw [WP.spec_ok]
  refine ⟨ha, ?_⟩
  simp only [List.length_append]
  rw [hlen, core.num.U64.wrapping_add_val_eq, hs.2, hn]
  simp only [UScalar.cast_val_eq, UScalar.size, UScalarTy.U64_numBits_eq, Slice.len_val, Slice.length]
  omega

/-! ## Finishing -/

theorem finish_loop0_spec (blk : Std.Array U8 64#usize) (i : Usize) (hi : i.val ≤ 64) :
    fictionet_kdf.sha256.Sha256.Insts.Fictionet_kdfIncrementalHashSha256State.finish_loop0 blk i
      ⦃ r => r.val = blk.val.take i.val ++ List.replicate (64 - i.val) 0#u8 ⦄ := by
  unfold fictionet_kdf.sha256.Sha256.Insts.Fictionet_kdfIncrementalHashSha256State.finish_loop0
  apply loop.spec_decr_nat (fun p => 64 - p.2.val)
    (fun p => i.val ≤ p.2.val ∧ p.2.val ≤ 64 ∧
      p.1.val = blk.val.take i.val ++ List.replicate (p.2.val - i.val) 0#u8 ++ blk.val.drop p.2.val)
  · rintro ⟨b, j⟩ ⟨hij, hj, hb⟩
    dsimp only at hij hj hb
    simp only [fictionet_kdf.sha256.Sha256.Insts.Fictionet_kdfIncrementalHashSha256State.finish_loop0.body]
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
        show i.val + (j.val - i.val) = j.val by omega,
        show min (j.val - i.val) (j.val + 1 - i.val) = j.val - i.val by omega,
        show i.val + (j.val - i.val + 1) = j.val + 1 by omega,
        show min (j.val - i.val + 1) (j.val + 1 - i.val) = j.val + 1 - i.val by omega] at this
      exact this
    · have : j.val = 64 := by have := (UScalar.lt_equiv j 64#usize).not.mp ‹_›; simp at this; omega
      simp only [WP.spec_ok]
      rw [hb, this, List.drop_of_length_le (by omega), List.append_nil]
  · exact ⟨Nat.le_refl _, hi, by simp⟩

theorem finish_loop1_spec (blk : Std.Array U8 64#usize) (bits : U64) :
    fictionet_kdf.sha256.Sha256.Insts.Fictionet_kdfIncrementalHashSha256State.finish_loop1
      blk bits 0#usize ⦃ r => r.val = blk.val.take 56 ++ Wire.beBytes 8 bits.val ⦄ := by
  unfold fictionet_kdf.sha256.Sha256.Insts.Fictionet_kdfIncrementalHashSha256State.finish_loop1
  apply loop.spec_decr_nat (fun p => 8 - p.2.val)
    (fun p => p.2.val ≤ 8 ∧
      p.1.val = blk.val.take 56 ++ (Wire.beBytes 8 bits.val).take p.2.val ++ blk.val.drop (56 + p.2.val))
  · rintro ⟨b, j⟩ ⟨hj, hb⟩
    dsimp only at hj hb
    simp only [fictionet_kdf.sha256.Sha256.Insts.Fictionet_kdfIncrementalHashSha256State.finish_loop1.body]
    have hl : blk.val.length = 64 := by simp
    split
    · rename_i hlt
      have hlt' : j.val < 8 := (UScalar.lt_equiv _ _).mp hlt
      step* by scalar_tac
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      have hv : i5 = (Wire.beBytes 8 bits.val)[j.val]'(by simp; omega) := by
        rw [beBytes_getElem _ _ _ hlt', i5_post, cast_u8_of, i3_post, i2_post, i1_post,
          shiftRight_eq_div]
        congr 1
        rw [show 56 - 8 * j.val = 8 * (8 - 1 - j.val) by omega, Nat.pow_mul]
      rw [a_post, Array.set_val_eq, hb, i4_post, i6_post, hv]
      exact set_put_step blk.val _ 56 j.val (by simp; omega) (by simp)
    · have : j.val = 8 := by have := (UScalar.lt_equiv j 8#usize).not.mp ‹_›; simp at this; omega
      simp only [WP.spec_ok]
      rw [hb, this, List.take_of_length_le (l := Wire.beBytes 8 bits.val) (by simp),
        List.drop_of_length_le (by omega), List.append_nil]
  · exact ⟨by simp, by simp⟩

theorem hOf_getD (h : Std.Array U32 8#usize) (i : Nat) (hi : i < 8) :
    ((hOf h).getD i 0).toNat = (h.val[i]'(by simp; omega)).val := by
  simp only [hOf]
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  simp [EntropyProofs.toNat_uint32Of]

theorem finish_loop2_spec (h : Std.Array U32 8#usize) (out0 : List U8) (hl : out0.length = 32)
    (out : Slice U8) (i : Usize) (hi : i.val ≤ 8)
    (ho : out.val = wordsOut32 i.val (hOf h) ++ out0.drop (4 * i.val)) :
    fictionet_kdf.sha256.Sha256.Insts.Fictionet_kdfIncrementalHashSha256State.finish_loop2 out h i
      ⦃ r => r.val = wordsOut32 8 (hOf h) ⦄ := by
  unfold fictionet_kdf.sha256.Sha256.Insts.Fictionet_kdfIncrementalHashSha256State.finish_loop2
  apply loop.spec_decr_nat (fun p => 8 - p.2.val)
    (fun p => p.2.val ≤ 8 ∧ p.1.val = wordsOut32 p.2.val (hOf h) ++ out0.drop (4 * p.2.val))
  · rintro ⟨o, j⟩ ⟨hj, ho⟩
    dsimp only at hj ho
    have hwl : ∀ n, (wordsOut32 n (hOf h)).length = 4 * n := fun n => length_wordsOut32 n _
    have hol : o.val.length = 32 := by rw [ho, List.length_append, hwl]; simp; omega
    simp only [fictionet_kdf.sha256.Sha256.Insts.Fictionet_kdfIncrementalHashSha256State.finish_loop2.body]
    split
    · rename_i hlt
      have hlt' : j.val < 8 := (UScalar.lt_equiv _ _).mp hlt
      step* by scalar_tac
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      set src := Wire.beBytes 4 (h.val[j.val]'(by simp; omega)).val with hsrc
      set base := wordsOut32 j.val (hOf h) ++ out0.drop (4 * j.val) with hbase
      have hbt : base.take (4 * j.val) = wordsOut32 j.val (hOf h) := List.take_left' (hwl _)
      have hbd : base.drop (4 * j.val) = out0.drop (4 * j.val) := List.drop_left' (hwl _)
      have hfit : 4 * j.val + src.length ≤ base.length := by simp [hsrc, hbase, hwl]; omega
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
    · have : j.val = 8 := by have := (UScalar.lt_equiv j 8#usize).not.mp ‹_›; simp at this; omega
      simp only [WP.spec_ok]
      rw [ho, this, List.drop_of_length_le (by omega), List.append_nil]
  · exact ⟨hi, ho⟩

theorem finish_spec (m : Wire.Bytes) (s : fictionet_kdf.sha256.Sha256State) (hs : Absorbs m s)
    (out : Slice U8) (hout : out.val.length = 32) :
    fictionet_kdf.sha256.Sha256.Insts.Fictionet_kdfIncrementalHashSha256State.finish s out ⦃ r =>
      r.val = sha256Digest m ⦄ := by
  obtain ⟨⟨hh, hused, hb⟩, hlen⟩ := hs
  have hu : s.used.val < 64 := by rw [hused]; omega
  have hR : (m.drop (fullLen m)).length = s.used.val := by simp [fullLen]; omega
  unfold fictionet_kdf.sha256.Sha256.Insts.Fictionet_kdfIncrementalHashSha256State.finish
  step as ⟨a, ha⟩
  step as ⟨i, hi⟩
  apply WP.spec_bind (finish_loop0_spec a i (by omega))
  intro blk hblk
  have hblk' : blk.val = m.drop (fullLen m) ++ [128#u8] ++ List.replicate (63 - s.used.val) 0#u8 := by
    rw [hblk, ha, Array.set_val_eq, hi, ← hb, List.take_succ_eq_append_getElem (by simp; omega),
      List.take_set_of_le (Nat.le_refl _)]
    simp only [List.getElem_set_self, List.append_assoc, List.singleton_append]
    congr 2; congr 1; omega
  have hsd : sha256Digest m = wordsOut32 8
      ((chunks 64 (mdPad 64 8 m).length (mdPad 64 8 m)).foldl Sha256.compress Sha256.h0) := rfl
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
    apply WP.spec_bind (finish_loop1_spec (Array.repeat 64#usize 0#u8) bits)
    intro blk2 hblk2
    step with compress_spec h1 blk2 as ⟨h2, hh2⟩
    apply WP.spec_mono (finish_loop2_spec h2 out.val hout out 0#usize (by simp) (by simp [wordsOut32]))
    intro r hr
    dsimp only [fullBlocks, fullLen] at hh hblk' hR
    rw [hr, hsd, chunks_mdPad_gen 64 8 (by decide) m,
      ← show (m.drop (64 * (m.length / 64))).length = m.length % 64 by rw [hR, hused],
      chunks_tail_two_gen 64 8 (by decide) (m.drop (64 * (m.length / 64))) (8 * m.length)
        (by rw [hR]; omega) (by rw [hR]; exact hu),
      List.foldl_append, ← hh, hh2, hh1, hblk2, hblk', hbits bits hbits']
    simp [Array.repeat_val, hR]
  · rename_i hlt
    have hlt' : s.used.val < 56 := by scalar_tac
    step as ⟨bits, hbits'⟩
    apply WP.spec_bind (finish_loop1_spec blk bits)
    intro blk2 hblk2
    step with compress_spec s.h blk2 as ⟨h2, hh2⟩
    apply WP.spec_mono (finish_loop2_spec h2 out.val hout out 0#usize (by simp) (by simp [wordsOut32]))
    intro r hr
    dsimp only [fullBlocks, fullLen] at hh hblk' hR
    rw [hr, hsd, chunks_mdPad_gen 64 8 (by decide) m,
      ← show (m.drop (64 * (m.length / 64))).length = m.length % 64 by rw [hR, hused],
      chunks_tail_one_gen 64 8 (by decide) (m.drop (64 * (m.length / 64))) (8 * m.length)
        (by rw [hR]; omega),
      List.foldl_append, ← hh, hh2, hblk2, hblk', hbits bits hbits']
    simp only [List.foldl_cons, List.foldl_nil]
    congr 2
    rw [show m.drop (64 * (m.length / 64)) ++ [128#u8] ++ List.replicate (63 - s.used.val) 0#u8 =
        (m.drop (64 * (m.length / 64)) ++ [128#u8] ++ List.replicate (55 - s.used.val) 0#u8) ++
          List.replicate 8 0#u8 by
        rw [List.append_assoc _ _ (List.replicate 8 _), List.replicate_append_replicate]
        congr 2; omega,
      List.take_left' (by simp [hR]; omega), hR]

end Sha256Proof

/-! ## The translated SHA-256 computes SHA-256 -/

/-- The state `Sha256::start` returns. -/
def sha256Start : fictionet_kdf.sha256.Sha256State :=
  { h := fictionet_kdf.sha256.H0, block := Array.repeat 64#usize 0#u8, used := 0#usize, length := 0#u64 }

theorem sha256_start_spec :
    fictionet_kdf.sha256.Sha256.Insts.Fictionet_kdfIncrementalHashSha256State.start ⦃ s =>
      s = sha256Start ∧ Sha256Proof.Absorbs [] s ⦄ := by
  simp only [fictionet_kdf.sha256.Sha256.Insts.Fictionet_kdfIncrementalHashSha256State.start,
    WP.spec_ok]
  refine ⟨rfl, ⟨?_, by simp, by simp⟩, by simp⟩
  have : Sha256Proof.hOf fictionet_kdf.sha256.H0 = Sha256.h0 := by
    simp only [Sha256Proof.hOf, fictionet_kdf.sha256.H0, Array.make_val]
    decide
  simp [this, Sha256Proof.fullBlocks, Sha256Proof.fullLen, chunks_nil]

/-- The translated SHA-256 as a Lean incremental hash. -/
def sha256Hash : CryptoSpec.IncrementalHash fictionet_kdf.sha256.Sha256State where
  outLen := 32
  blockLen := 64
  init := sha256Start
  update s d :=
    if h : d.length ≤ Usize.max then
      match EntropyProofs.toOption
          (fictionet_kdf.sha256.Sha256.Insts.Fictionet_kdfIncrementalHashSha256State.update s
            (Slice.from d h)) with
      | some s' => s'
      | none => s
    else s
  finish s :=
    match EntropyProofs.toOption
        (fictionet_kdf.sha256.Sha256.Insts.Fictionet_kdfIncrementalHashSha256State.finish s
          (Slice.from (zeros 32) (by simp; scalar_tac))) with
    | some r => r.val
    | none => []

theorem sha256Hash_update (m : Wire.Bytes) (s : fictionet_kdf.sha256.Sha256State)
    (hs : Sha256Proof.Absorbs m s) (d : Wire.Bytes) (hd : d.length ≤ sliceMax) :
    Sha256Proof.Absorbs (m ++ d) (sha256Hash.update s d) := by
  have hd' : d.length ≤ Usize.max := le_trans hd sliceMax_le
  obtain ⟨s', h1, h2⟩ := TableProofs.ok_of_spec (Sha256Proof.update_spec m s hs (Slice.from d hd'))
  simp only [sha256Hash, hd', ↓reduceDIte, h1, EntropyProofs.toOption_ok]
  simpa [Slice.from_val] using h2

theorem sha256Hash_fold (parts : List Wire.Bytes) (hp : Fits parts) :
    ∀ (m : Wire.Bytes) (s : fictionet_kdf.sha256.Sha256State), Sha256Proof.Absorbs m s →
      Sha256Proof.Absorbs (m ++ parts.flatten) (parts.foldl sha256Hash.update s) := by
  induction parts with
  | nil => intro m s hs; simpa using hs
  | cons p ps ih =>
    intro m s hs
    have hps : Fits ps := fun q hq => hp q (List.mem_cons_of_mem _ hq)
    have := ih hps (m ++ p) (sha256Hash.update s p) (sha256Hash_update m s hs p (hp p (by simp)))
    simpa [List.append_assoc] using this

/-- `CryptoImpl.Obligations.sha256_computes` for the translated SHA-256:
absorbing any parts that fit in slices and finishing gives FIPS 180-4's
SHA-256 of their concatenation. -/
theorem sha256_computes : sha256Hash.Computes CryptoSpec.sha256 := by
  refine ⟨rfl, rfl, fun parts hp => ?_⟩
  have hstart : Sha256Proof.Absorbs [] sha256Start := by
    obtain ⟨s, _, he, ha⟩ := TableProofs.ok_of_spec sha256_start_spec
    simpa only [he] using ha
  have hs := sha256Hash_fold parts hp [] sha256Start hstart
  simp only [List.nil_append] at hs
  obtain ⟨r, h1, h2⟩ := TableProofs.ok_of_spec (Sha256Proof.finish_spec _ _ hs
    (Slice.from (zeros 32) (by simp; scalar_tac)) (by simp [Slice.from_val]))
  dsimp only [sha256Hash] at h1 ⊢
  rw [h1, EntropyProofs.toOption_ok]
  exact h2

/-- RFC 6234 8.5, TEST1 ("abc") and TEST2_1 split across two parts, through
the translation. -/
theorem sha256_rfc6234 :
    sha256Hash.finish (sha256Hash.update sha256Start (ascii "abc")) =
      hex "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" ∧
    sha256Hash.finish (sha256Hash.update (sha256Hash.update sha256Start
        (ascii "abcdbcdecdefdefgefghfghighijhijkijk"))
        (ascii "ljklmklmnlmnomnopnopq")) =
      hex "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1" := by
  constructor
  · have := sha256_computes.2.2 [ascii "abc"]
      (fits_singleton (by exact le_trans (by decide +kernel) sliceMax_ge))
    simp only [List.foldl_cons, List.foldl_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil] at this
    exact this.trans (by decide +kernel)
  · have := sha256_computes.2.2 [ascii "abcdbcdecdefdefgefghfghighijhijkijk",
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
