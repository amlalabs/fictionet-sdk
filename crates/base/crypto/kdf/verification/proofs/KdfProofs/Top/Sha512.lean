import KdfProofs.Lemmas.Hash

/-! # SHA-384 and SHA-512, over the translation

Theorems about the Aeneas translation of `crates/base/crypto/kdf/src/sha512.rs`,
one per translated function, for every input. Both hashes share `compress`,
`update_state`, and `finish_words`; `sha384_computes` and `sha512_computes`
discharge `CryptoImpl.Obligations.sha384_computes` and `sha512_computes`.
-/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace CryptoProofs

open CryptoSpec CryptoProofs.Hash

namespace Sha512Proof

/-- The chaining value as the spec's 8 words. -/
def hOf (h : Std.Array U64 8#usize) : List UInt64 := h.val.map uint64Of

/-- Word `j` of a 128-octet block, big-endian (RFC 6234 6.4 step 1). -/
def blockWord (block : Wire.Bytes) (j : Nat) : UInt64 := word64 ((block.drop (8 * j)).take 8)

/-- The schedule after `n` of its 64 computed words. -/
def schedPart (block : Wire.Bytes) (n : Nat) : _root_.Array UInt64 :=
  (List.range n).foldl (fun (w : _root_.Array UInt64) i =>
    let t := i + 16
    let x := w.getD (t - 15) 0
    let y := w.getD (t - 2) 0
    let s0 := Sha512.rotr x 1 ^^^ Sha512.rotr x 8 ^^^ (x >>> 7)
    let s1 := Sha512.rotr y 19 ^^^ Sha512.rotr y 61 ^^^ (y >>> 6)
    w.push (s1 + w.getD (t - 7) 0 + s0 + w.getD (t - 16) 0))
    ((List.range 16).map (blockWord block)).toArray

theorem schedule_eq (block : Wire.Bytes) : Sha512.schedule block = schedPart block 64 := rfl

theorem schedPart_succ (block : Wire.Bytes) (n : Nat) :
    (schedPart block (n + 1)).toList = (schedPart block n).toList ++
      [let t := n + 16
       let w := schedPart block n
       let x := w.getD (t - 15) 0
       let y := w.getD (t - 2) 0
       let s0 := Sha512.rotr x 1 ^^^ Sha512.rotr x 8 ^^^ (x >>> 7)
       let s1 := Sha512.rotr y 19 ^^^ Sha512.rotr y 61 ^^^ (y >>> 6)
       s1 + w.getD (t - 7) 0 + s0 + w.getD (t - 16) 0] := by
  simp [schedPart, List.range_succ, List.foldl_append]

theorem k_eq : fictionet_kdf.sha512.K.val.map uint64Of = Sha512.k.toList := by
  simp only [fictionet_kdf.sha512.K, Array.make_val]
  decide

theorem k_getElem (t : Nat) (ht : t < 80) :
    uint64Of (fictionet_kdf.sha512.K.val[t]'(by simp; omega)) = Sha512.k.getD t 0 := by
  rw [← arr_getD _ _ (0 : UInt64) rfl, ← k_eq, List.getD_eq_getElem _ _ (by simp; omega)]
  simp

/-! ## Word loading and message schedule -/

theorem word64_spec (block : Std.Array U8 128#usize) (at_ : Usize) (hat : at_.val + 7 < 128) :
    fictionet_kdf.sha512.word64 block at_ ⦃ r =>
      uint64Of r = word64 ((block.val.drop at_.val).take 8) ⦄ := by
  unfold fictionet_kdf.sha512.word64
  simp only [from_u8_u64]
  have hb := Wire.val_lt
  step* by scalar_tac
  obtain ⟨_, heq⟩ := word64_val
    (block.val[at_.val]'(by simp; omega)) (block.val[at_.val + 1]'(by simp; omega))
    (block.val[at_.val + 2]'(by simp; omega)) (block.val[at_.val + 3]'(by simp; omega))
    (block.val[at_.val + 4]'(by simp; omega)) (block.val[at_.val + 5]'(by simp; omega))
    (block.val[at_.val + 6]'(by simp; omega)) (block.val[at_.val + 7]'(by simp; omega))
  rw [uint64Of_eq_ofNat, take_eight_drop _ _ (by simp; omega), ← heq]
  congr 1
  simp_all

theorem schedule_loop0_spec (block : Std.Array U8 128#usize) (w : Std.Array U64 80#usize)
    (t : Usize) (ht : t.val ≤ 16)
    (hw : (w.val.take t.val).map uint64Of = (List.range t.val).map (blockWord block.val)) :
    fictionet_kdf.sha512.schedule_loop0 block w t ⦃ r =>
      r.2.val = 16 ∧ (r.1.val.take 16).map uint64Of = (List.range 16).map (blockWord block.val) ⦄ := by
  unfold fictionet_kdf.sha512.schedule_loop0
  apply loop.spec_decr_nat (fun p => 16 - p.2.val)
    (fun p => p.2.val ≤ 16 ∧
      (p.1.val.take p.2.val).map uint64Of = (List.range p.2.val).map (blockWord block.val))
  · rintro ⟨w, t⟩ ⟨ht, hw⟩
    dsimp only at ht hw
    simp only [fictionet_kdf.sha512.schedule_loop0.body]
    split
    · rename_i hlt
      have hlt' : t.val < 16 := (UScalar.lt_equiv _ _).mp hlt
      step as ⟨i, hi⟩
      step with word64_spec block i (by omega) as ⟨i1, hi1⟩
      step as ⟨a, ha⟩
      step as ⟨t1, ht1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [ht1, ha, Array.set_val_eq, take_succ_set _ _ _ _ (by simp; omega), hw, hi1, hi,
        List.range_succ, List.map_append]
      rfl
    · have : t.val = 16 := by have := (UScalar.lt_equiv t 16#usize).not.mp ‹_›; simp at this; omega
      simp only [WP.spec_ok]
      exact ⟨this, by rw [← this]; exact hw⟩
  · exact ⟨ht, hw⟩

theorem schedule_loop1_spec (block : Wire.Bytes) (w : Std.Array U64 80#usize)
    (t : Usize) (ht : 16 ≤ t.val ∧ t.val ≤ 80)
    (hw : (w.val.take t.val).map uint64Of = (schedPart block (t.val - 16)).toList) :
    fictionet_kdf.sha512.schedule_loop1 w t ⦃ r =>
      r.val.map uint64Of = (Sha512.schedule block).toList ⦄ := by
  unfold fictionet_kdf.sha512.schedule_loop1
  apply loop.spec_decr_nat (fun p => 80 - p.2.val)
    (fun p => (16 ≤ p.2.val ∧ p.2.val ≤ 80) ∧
      (p.1.val.take p.2.val).map uint64Of = (schedPart block (p.2.val - 16)).toList)
  · rintro ⟨w, t⟩ ⟨⟨ht0, ht⟩, hw⟩
    dsimp only at ht0 ht hw
    simp only [fictionet_kdf.sha512.schedule_loop1.body]
    have hwl : w.val.length = 80 := by simp
    split
    · rename_i hlt
      have hlt' : t.val < 80 := (UScalar.lt_equiv _ _).mp hlt
      have hg := fun j (hj : j < t.val) =>
        getElem_of_take_map w.val uint64Of t.val j _ hw hj (by omega)
      step* by scalar_tac
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      rw [t1_post, a_post, Array.set_val_eq, take_succ_set _ _ _ _ (by omega), hw,
        show t.val + 1 - 16 = t.val - 16 + 1 by omega, schedPart_succ]
      congr 2
      have hs0 : uint64Of s0 = Sha512.rotr (uint64Of x) 1 ^^^ Sha512.rotr (uint64Of x) 8 ^^^
          (uint64Of x >>> 7) := by
        have hbv : uint64Of s0 = uint64Of i2 ^^^ uint64Of i3 ^^^ uint64Of i5 := by
          simp only [uint64Of, s0_post1, i4_post1]; rfl
        rw [hbv, i2_post, uint64Of_rotate_right x 1#u32 (by decide) (by decide),
          i3_post, uint64Of_rotate_right x 8#u32 (by decide) (by decide),
          uint64Of_shr x i5 7 (by decide) (by simpa using i5_post)]
        rfl
      have hs1 : uint64Of s1 = Sha512.rotr (uint64Of y) 19 ^^^ Sha512.rotr (uint64Of y) 61 ^^^
          (uint64Of y >>> 6) := by
        have hbv : uint64Of s1 = uint64Of i6 ^^^ uint64Of i7 ^^^ uint64Of i9 := by
          simp only [uint64Of, s1_post1, i8_post1]; rfl
        rw [hbv, i6_post, uint64Of_rotate_right y 19#u32 (by decide) (by decide),
          i7_post, uint64Of_rotate_right y 61#u32 (by decide) (by decide),
          uint64Of_shr y i9 6 (by decide) (by simpa using i9_post)]
        rfl
      rw [i16_post, uint64Of_wrapping_add, i13_post, uint64Of_wrapping_add, i12_post,
        uint64Of_wrapping_add, hs0, hs1,
        x_post, y_post, i11_post, i15_post,
        hg _ (by scalar_tac), hg _ (by scalar_tac), hg _ (by scalar_tac), hg _ (by scalar_tac),
        i_post, i1_post, i10_post, i14_post,
        arr_getD _ _ (0 : UInt64) rfl, arr_getD _ _ (0 : UInt64) rfl,
        arr_getD _ _ (0 : UInt64) rfl, arr_getD _ _ (0 : UInt64) rfl]
      simp [show t.val - 16 + 16 = t.val by omega]
    · have : t.val = 80 := by have := (UScalar.lt_equiv t 80#usize).not.mp ‹_›; simp at this; omega
      simp only [WP.spec_ok]
      rw [this, List.take_of_length_le (by simp)] at hw
      rw [hw, schedule_eq]
  · exact ⟨ht, hw⟩

theorem schedule_spec (block : Std.Array U8 128#usize) :
    fictionet_kdf.sha512.schedule block ⦃ w =>
      w.val.map uint64Of = (Sha512.schedule block.val).toList ⦄ := by
  unfold fictionet_kdf.sha512.schedule
  apply WP.spec_bind (schedule_loop0_spec block (Array.repeat 80#usize 0#u64) 0#usize (by simp)
    (by simp))
  rintro ⟨w1, t⟩ ⟨ht, hw1⟩
  dsimp only at ht hw1
  exact schedule_loop1_spec block.val w1 t (by omega)
    (by rw [ht]; simpa [schedPart] using hw1)

/-! ## Compression -/

def roundStep (w : _root_.Array UInt64) (s : List UInt64) (t : Nat) : List UInt64 :=
  let a := s.getD 0 0; let b := s.getD 1 0; let c := s.getD 2 0; let d := s.getD 3 0
  let e := s.getD 4 0; let f := s.getD 5 0; let g := s.getD 6 0; let hh := s.getD 7 0
  let t1 := hh + (Sha512.rotr e 14 ^^^ Sha512.rotr e 18 ^^^ Sha512.rotr e 41) +
    ((e &&& f) ^^^ ((~~~ e) &&& g)) + Sha512.k.getD t 0 + w.getD t 0
  let t2 := (Sha512.rotr a 28 ^^^ Sha512.rotr a 34 ^^^ Sha512.rotr a 39) +
    ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
  [t1 + t2, a, b, c, d + t1, e, f, g]

theorem compress_eq (h : List UInt64) (block : Wire.Bytes) :
    Sha512.compress h block =
      List.zipWith (· + ·) h ((List.range 80).foldl (roundStep (Sha512.schedule block)) h) := rfl

def stateList (a b c d e f g hh : U64) : List UInt64 :=
  [uint64Of a, uint64Of b, uint64Of c, uint64Of d, uint64Of e, uint64Of f, uint64Of g, uint64Of hh]

theorem compress_loop_spec (block : Wire.Bytes) (w : Std.Array U64 80#usize)
    (hw : w.val.map uint64Of = (Sha512.schedule block).toList) (init : List UInt64)
    (a b c d e f g hh : U64) (t : Usize) (ht : t.val ≤ 80)
    (hs : stateList a b c d e f g hh = (List.range t.val).foldl (roundStep (Sha512.schedule block)) init) :
    fictionet_kdf.sha512.compress_loop w a b c d e f g hh t ⦃ r =>
      stateList r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2.1 r.2.2.2.2.2.2.1
        r.2.2.2.2.2.2.2 = (List.range 80).foldl (roundStep (Sha512.schedule block)) init ⦄ := by
  unfold fictionet_kdf.sha512.compress_loop
  apply loop.spec_decr_nat (fun p => 80 - p.2.2.2.2.2.2.2.2.val)
    (fun p => p.2.2.2.2.2.2.2.2.val ≤ 80 ∧
      stateList p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.1 =
      (List.range p.2.2.2.2.2.2.2.2.val).foldl (roundStep (Sha512.schedule block)) init)
  · rintro ⟨a, b, c, d, e, f, g, hh, t⟩ ⟨ht, hs⟩
    dsimp only at ht hs
    simp only [fictionet_kdf.sha512.compress_loop.body]
    split
    · rename_i hlt
      have hlt' : t.val < 80 := (UScalar.lt_equiv _ _).mp hlt
      have hwt : uint64Of (w.val[t.val]'(by simp; omega)) = (Sha512.schedule block).getD t.val 0 := by
        rw [← arr_getD _ _ (0 : UInt64) rfl, ← hw, List.getD_eq_getElem _ _ (by simp; omega)]
        simp
      have hkt : uint64Of (fictionet_kdf.sha512.K.val[t.val]'(by simp; omega)) =
          Sha512.k.getD t.val 0 := k_getElem t.val hlt'
      step* by scalar_tac
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [t3_post, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hs]
      have hs1 : uint64Of s1 = Sha512.rotr (uint64Of e) 14 ^^^ Sha512.rotr (uint64Of e) 18 ^^^
          Sha512.rotr (uint64Of e) 41 := by
        have hbv : uint64Of s1 = uint64Of i ^^^ uint64Of i1 ^^^ uint64Of i3 := by
          simp only [uint64Of, s1_post1, i2_post1]; rfl
        rw [hbv, i_post, uint64Of_rotate_right e 14#u32 (by decide) (by decide),
          i1_post, uint64Of_rotate_right e 18#u32 (by decide) (by decide),
          i3_post, uint64Of_rotate_right e 41#u32 (by decide) (by decide)]
        rfl
      have hch : uint64Of ch = (uint64Of e &&& uint64Of f) ^^^ ((~~~ uint64Of e) &&& uint64Of g) := by
        simp only [uint64Of, ch_post1, i4_post1, i6_post1, i5_post]; rfl
      have hs0 : uint64Of s0 = Sha512.rotr (uint64Of a) 28 ^^^ Sha512.rotr (uint64Of a) 34 ^^^
          Sha512.rotr (uint64Of a) 39 := by
        have hbv : uint64Of s0 = uint64Of i12 ^^^ uint64Of i13 ^^^ uint64Of i15 := by
          simp only [uint64Of, s0_post1, i14_post1]; rfl
        rw [hbv, i12_post, uint64Of_rotate_right a 28#u32 (by decide) (by decide),
          i13_post, uint64Of_rotate_right a 34#u32 (by decide) (by decide),
          i15_post, uint64Of_rotate_right a 39#u32 (by decide) (by decide)]
        rfl
      have hmaj : uint64Of maj = (uint64Of a &&& uint64Of b) ^^^ (uint64Of a &&& uint64Of c) ^^^
          (uint64Of b &&& uint64Of c) := by
        simp only [uint64Of, maj_post1, i18_post1, i16_post1, i17_post1, i19_post1]; rfl
      have ht1 : uint64Of t1 = uint64Of hh + uint64Of s1 + uint64Of ch +
          Sha512.k.getD t.val 0 + (Sha512.schedule block).getD t.val 0 := by
        rw [t1_post, uint64Of_wrapping_add, i10_post, uint64Of_wrapping_add,
          i8_post, uint64Of_wrapping_add, i7_post, uint64Of_wrapping_add,
          i9_post, i11_post, hkt, hwt]
      have ht2 : uint64Of t2 = uint64Of s0 + uint64Of maj := by
        rw [t2_post, uint64Of_wrapping_add]
      simp only [stateList, roundStep, List.getD_cons_zero, List.getD_cons_succ,
        a1_post, e1_post, uint64Of_wrapping_add, ht1, ht2, hs1, hch, hs0, hmaj]
    · have : t.val = 80 := by have := (UScalar.lt_equiv t 80#usize).not.mp ‹_›; simp at this; omega
      simp only [WP.spec_ok]
      rw [← this]
      exact hs
  · exact ⟨ht, hs⟩

theorem compress_spec (h : Std.Array U64 8#usize) (block : Std.Array U8 128#usize) :
    fictionet_kdf.sha512.compress h block ⦃ h' => hOf h' = Sha512.compress (hOf h) block.val ⦄ := by
  unfold fictionet_kdf.sha512.compress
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
    i15_post, e0, e2, e4, e6, e8, e10, e12, e14, uint64Of_wrapping_add]

/-! ## Absorbing a message (parameterized by initial value `h0`) -/

def fullLen (m : Wire.Bytes) : Nat := 128 * (m.length / 128)

def fullBlocks (m : Wire.Bytes) : List Wire.Bytes :=
  chunks 128 (m.take (fullLen m)).length (m.take (fullLen m))

def AbsorbsParts (h0 : List UInt64) (m : Wire.Bytes) (h : Std.Array U64 8#usize)
    (block : Std.Array U8 128#usize) (used : Usize) : Prop :=
  hOf h = (fullBlocks m).foldl Sha512.compress h0 ∧ used.val = m.length % 128 ∧
    block.val.take used.val = m.drop (fullLen m)

def Absorbs (h0 : List UInt64) (m : Wire.Bytes) (s : fictionet_kdf.sha512.Sha512State) : Prop :=
  AbsorbsParts h0 m s.h s.block s.used ∧ s.length.val = m.length % 2 ^ 128

theorem fullLen_le (m : Wire.Bytes) : fullLen m ≤ m.length := by simp only [fullLen]; omega

theorem absorbs_push (h0 : List UInt64) (m : Wire.Bytes) (x : U8) (h : Std.Array U64 8#usize)
    (block : Std.Array U8 128#usize) (used : Usize) (ha : AbsorbsParts h0 m h block used)
    (hu : used.val + 1 < 128) (u1 : Usize) (hu1 : u1.val = used.val + 1) :
    AbsorbsParts h0 (m ++ [x]) h (block.set used x) u1 := by
  obtain ⟨hh, hused, hb⟩ := ha
  have hf : fullLen (m ++ [x]) = fullLen m := by
    simp only [fullLen, List.length_append, List.length_singleton]; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hh, fullBlocks, fullBlocks, hf, List.take_append_of_le_length (fullLen_le m)]
  · rw [hu1, List.length_append, List.length_singleton]; omega
  · rw [Array.set_val_eq, hu1, hf, List.drop_append_of_le_length (fullLen_le m), ← hb]
    rw [List.take_succ_eq_append_getElem (by simp; omega), List.take_set_of_le (Nat.le_refl _)]
    simp

theorem absorbs_full (h0 : List UInt64) (m : Wire.Bytes) (x : U8) (h : Std.Array U64 8#usize)
    (block : Std.Array U8 128#usize) (used : Usize) (ha : AbsorbsParts h0 m h block used)
    (hu : used.val + 1 = 128) (h' : Std.Array U64 8#usize)
    (hh' : hOf h' = Sha512.compress (hOf h) (block.set used x).val) :
    AbsorbsParts h0 (m ++ [x]) h' (block.set used x) 0#usize := by
  obtain ⟨hh, hused, hb⟩ := ha
  have hlm : m.length % 128 = 127 := by omega
  have hf : fullLen (m ++ [x]) = fullLen m + 128 := by
    simp only [fullLen, List.length_append, List.length_singleton]; omega
  have hfl : fullLen m + 127 = m.length := by simp only [fullLen]; omega
  have hl : block.val.length = 128 := by simp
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
    have hrest : (m.drop (fullLen m) ++ [x]).length = 128 := by simp; omega
    rw [hh', hh, fullBlocks, fullBlocks, htake,
      chunks_append_full (by decide) (m.length / 128) _ _ (by simp [fullLen]; omega),
      ← List.append_nil (m.drop (fullLen m) ++ [x]),
      chunks_block (by decide) _ _ hrest]
    simp [chunks_nil, List.foldl_append, hbv]
  · rw [List.length_append, List.length_singleton]; simp; omega
  · simp only [show (0#usize : Usize).val = 0 from rfl, List.take_zero]
    rw [List.drop_of_length_le (by rw [hf, List.length_append, List.length_singleton]; omega)]

theorem update_state_loop_spec (h0 : List UInt64) (m : Wire.Bytes) (data : Slice U8)
    (h : Std.Array U64 8#usize) (block : Std.Array U8 128#usize) (used j : Usize)
    (hj : j.val ≤ data.val.length)
    (ha : AbsorbsParts h0 (m ++ data.val.take j.val) h block used) :
    fictionet_kdf.sha512.update_state_loop h block used data j ⦃ r =>
      AbsorbsParts h0 (m ++ data.val) r.1 r.2.1 r.2.2 ⦄ := by
  unfold fictionet_kdf.sha512.update_state_loop
  apply loop.spec_decr_nat (fun p => data.val.length - p.2.2.2.val)
    (fun p => p.2.2.2.val ≤ data.val.length ∧
      AbsorbsParts h0 (m ++ data.val.take p.2.2.2.val) p.1 p.2.1 p.2.2.1)
  · rintro ⟨h, block, used, j⟩ ⟨hj, ha⟩
    dsimp only at hj ha
    have hu : used.val < 128 := by rw [ha.2.1]; omega
    simp only [fictionet_kdf.sha512.update_state_loop.body]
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
      · rename_i h128
        have h128' : used.val + 1 = 128 := by rw [← hu1, h128]; rfl
        step with compress_spec h _ as ⟨h', hh'⟩
        step as ⟨j1, hj1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hj1, htake]
        rw [hback] at hh' ⊢
        exact absorbs_full h0 _ _ h block used ha h128' h' hh'
      · rename_i h128
        have h128' : used.val + 1 ≠ 128 := by
          intro e; apply h128; apply UScalar.eq_of_val_eq; rw [hu1]; exact e
        step as ⟨j1, hj1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hj1, htake, hback]
        exact absorbs_push h0 _ _ h block used ha (by omega) u hu1
    · have : j.val = data.val.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [this, List.take_of_length_le (Nat.le_refl _)] at ha
      exact ha
  · exact ⟨hj, ha⟩

theorem update_state_spec (h0 : List UInt64) (m : Wire.Bytes) (s : fictionet_kdf.sha512.Sha512State)
    (hs : Absorbs h0 m s) (data : Slice U8) :
    fictionet_kdf.sha512.update_state s data ⦃ s' => Absorbs h0 (m ++ data.val) s' ⦄ := by
  unfold fictionet_kdf.sha512.update_state
  step as ⟨n, hn⟩
  step as ⟨len, hlen⟩
  apply WP.spec_bind (update_state_loop_spec h0 m data s.h s.block s.used 0#usize (by simp)
    (by simpa using hs.1))
  rintro ⟨h, block, used⟩ ha
  change (ok ({ h := h, block := block, used := used, length := len } :
    fictionet_kdf.sha512.Sha512State)) ⦃ s' => Absorbs h0 (m ++ data.val) s' ⦄
  rw [WP.spec_ok]
  refine ⟨ha, ?_⟩
  simp only [List.length_append]
  rw [hlen, core.num.U128.wrapping_add_val_eq, hs.2, hn]
  simp only [UScalar.cast_val_eq, UScalar.size, UScalarTy.U128_numBits_eq, Slice.len_val, Slice.length]
  omega

/-! ## Finishing -/

theorem finish_loop0_spec (blk : Std.Array U8 128#usize) (i : Usize) (hi : i.val ≤ 128) :
    fictionet_kdf.sha512.finish_words_loop0 blk i ⦃ r =>
      r.val = blk.val.take i.val ++ List.replicate (128 - i.val) 0#u8 ⦄ := by
  unfold fictionet_kdf.sha512.finish_words_loop0
  apply loop.spec_decr_nat (fun p => 128 - p.2.val)
    (fun p => i.val ≤ p.2.val ∧ p.2.val ≤ 128 ∧
      p.1.val = blk.val.take i.val ++ List.replicate (p.2.val - i.val) 0#u8 ++ blk.val.drop p.2.val)
  · rintro ⟨b, j⟩ ⟨hij, hj, hb⟩
    dsimp only at hij hj hb
    simp only [fictionet_kdf.sha512.finish_words_loop0.body]
    have hl : blk.val.length = 128 := by simp
    split
    · rename_i hlt
      have hlt' : j.val < 128 := (UScalar.lt_equiv _ _).mp hlt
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
    · have : j.val = 128 := by have := (UScalar.lt_equiv j 128#usize).not.mp ‹_›; simp at this; omega
      simp only [WP.spec_ok]
      rw [hb, this, List.drop_of_length_le (by omega), List.append_nil]
  · exact ⟨Nat.le_refl _, hi, by simp⟩

theorem finish_loop1_spec (blk : Std.Array U8 128#usize) (bits : U128) :
    fictionet_kdf.sha512.finish_words_loop1 blk bits 0#usize ⦃ r =>
      r.val = blk.val.take 112 ++ Wire.beBytes 16 bits.val ⦄ := by
  unfold fictionet_kdf.sha512.finish_words_loop1
  apply loop.spec_decr_nat (fun p => 16 - p.2.val)
    (fun p => p.2.val ≤ 16 ∧
      p.1.val = blk.val.take 112 ++ (Wire.beBytes 16 bits.val).take p.2.val ++ blk.val.drop (112 + p.2.val))
  · rintro ⟨b, j⟩ ⟨hj, hb⟩
    dsimp only at hj hb
    simp only [fictionet_kdf.sha512.finish_words_loop1.body]
    have hl : blk.val.length = 128 := by simp
    split
    · rename_i hlt
      have hlt' : j.val < 16 := (UScalar.lt_equiv _ _).mp hlt
      step* by scalar_tac
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      have hv : i5 = (Wire.beBytes 16 bits.val)[j.val]'(by simp; omega) := by
        rw [beBytes_getElem _ _ _ hlt', i5_post, cast_u8_of, i3_post, i2_post, i1_post,
          shiftRight_eq_div]
        congr 1
        rw [show 120 - 8 * j.val = 8 * (16 - 1 - j.val) by omega, Nat.pow_mul]
      rw [a_post, Array.set_val_eq, hb, i4_post, i6_post, hv]
      exact set_put_step blk.val _ 112 j.val (by simp; omega) (by simp)
    · have : j.val = 16 := by have := (UScalar.lt_equiv j 16#usize).not.mp ‹_›; simp at this; omega
      simp only [WP.spec_ok]
      rw [hb, this, List.take_of_length_le (l := Wire.beBytes 16 bits.val) (by simp),
        List.drop_of_length_le (by omega), List.append_nil]
  · exact ⟨by simp, by simp⟩

theorem hOf_getD (h : Std.Array U64 8#usize) (i : Nat) (hi : i < 8) :
    ((hOf h).getD i 0).toNat = (h.val[i]'(by simp; omega)).val := by
  simp only [hOf]
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  simp [toNat_uint64Of]

theorem finish_loop2_spec (words : Usize) (hw : words.val ≤ 8) (h : Std.Array U64 8#usize)
    (out0 : List U8) (hl : out0.length = 8 * words.val) (out : Slice U8) (i : Usize)
    (hi : i.val ≤ words.val)
    (ho : out.val = wordsOut64 i.val (hOf h) ++ out0.drop (8 * i.val)) :
    fictionet_kdf.sha512.finish_words_loop2 words out h i ⦃ r =>
      r.val = wordsOut64 words.val (hOf h) ⦄ := by
  unfold fictionet_kdf.sha512.finish_words_loop2
  apply loop.spec_decr_nat (fun p => words.val - p.2.val)
    (fun p => p.2.val ≤ words.val ∧ p.1.val = wordsOut64 p.2.val (hOf h) ++ out0.drop (8 * p.2.val))
  · rintro ⟨o, j⟩ ⟨hj, ho⟩
    dsimp only at hj ho
    have hwl : ∀ n, (wordsOut64 n (hOf h)).length = 8 * n := fun n => length_wordsOut64 n _
    have hol : o.val.length = 8 * words.val := by rw [ho, List.length_append, hwl]; simp; omega
    simp only [fictionet_kdf.sha512.finish_words_loop2.body]
    split
    · rename_i hlt
      have hlt' : j.val < words.val := (UScalar.lt_equiv _ _).mp hlt
      step* by scalar_tac
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      set src := Wire.beBytes 8 (h.val[j.val]'(by simp; omega)).val with hsrc
      set base := wordsOut64 j.val (hOf h) ++ out0.drop (8 * j.val) with hbase
      have hbt : base.take (8 * j.val) = wordsOut64 j.val (hOf h) := List.take_left' (hwl _)
      have hbd : base.drop (8 * j.val) = out0.drop (8 * j.val) := List.drop_left' (hwl _)
      have hfit : 8 * j.val + src.length ≤ base.length := by simp [hsrc, hbase, hwl]; omega
      have hx : ∀ k (hk : k < 8) (y : U64),
          y.val = (h.val[j.val]'(by simp; omega)).val >>> (8 * (7 - k)) →
          UScalar.cast .U8 y = src[k]'(by simp [hsrc]; omega) := by
        intro k hk y hy
        simp only [hsrc]
        rw [beBytes_getElem _ _ _ hk, cast_shift64 _ (7 - k) y hy]
      have s0 : o.val = base.take (8 * j.val) ++ src.take 0 ++ base.drop (8 * j.val) := by
        rw [ho, hbt, List.take_zero, List.append_nil, hbd]
      have v0 : i2 = src[0]'(by simp [hsrc]) := by
        rw [i2_post]; exact hx 0 (by decide) i1 (by rw [i1_post, word_post])
      have v1 : i5 = src[1]'(by simp [hsrc]) := by
        rw [i5_post]; exact hx 1 (by decide) i3 (by rw [i3_post, word_post])
      have v2 : i8 = src[2]'(by simp [hsrc]) := by
        rw [i8_post]; exact hx 2 (by decide) i6 (by rw [i6_post, word_post])
      have v3 : i11 = src[3]'(by simp [hsrc]) := by
        rw [i11_post]; exact hx 3 (by decide) i9 (by rw [i9_post, word_post])
      have v4 : i14 = src[4]'(by simp [hsrc]) := by
        rw [i14_post]; exact hx 4 (by decide) i12 (by rw [i12_post, word_post])
      have v5 : i17 = src[5]'(by simp [hsrc]) := by
        rw [i17_post]; exact hx 5 (by decide) i15 (by rw [i15_post, word_post])
      have v6 : i20 = src[6]'(by simp [hsrc]) := by
        rw [i20_post]; exact hx 6 (by decide) i18 (by rw [i18_post, word_post])
      have v7 : i22 = src[7]'(by simp [hsrc]) := by
        rw [i22_post]; exact hx 7 (by decide) word (by rw [word_post]; simp)
      have w0 := set_put_step base src (8 * j.val) 0 (by simp [hsrc]) hfit
      have w1 := set_put_step base src (8 * j.val) 1 (by simp [hsrc]) hfit
      have w2 := set_put_step base src (8 * j.val) 2 (by simp [hsrc]) hfit
      have w3 := set_put_step base src (8 * j.val) 3 (by simp [hsrc]) hfit
      have w4 := set_put_step base src (8 * j.val) 4 (by simp [hsrc]) hfit
      have w5 := set_put_step base src (8 * j.val) 5 (by simp [hsrc]) hfit
      have w6 := set_put_step base src (8 * j.val) 6 (by simp [hsrc]) hfit
      have w7 := set_put_step base src (8 * j.val) 7 (by simp [hsrc]) hfit
      simp only [Nat.add_zero] at w0
      rw [s_post, Slice.set_val_eq, out7_post, Slice.set_val_eq, out6_post, Slice.set_val_eq,
        out5_post, Slice.set_val_eq, out4_post, Slice.set_val_eq, out3_post, Slice.set_val_eq,
        out2_post, Slice.set_val_eq, out1_post, Slice.set_val_eq, s0, at_post,
        v0, w0, i4_post, at_post, v1, w1, i7_post, at_post, v2, w2, i10_post, at_post, v3, w3,
        i13_post, at_post, v4, w4, i16_post, at_post, v5, w5, i19_post, at_post, v6, w6,
        i21_post, at_post, v7, w7]
      rw [hbt, List.take_of_length_le (by simp [hsrc]), hbase,
        show 8 * j.val + (7 + 1) = (wordsOut64 j.val (hOf h)).length + 8 by rw [hwl], drop_after,
        List.drop_drop, i23_post, wordsOut64_succ, hOf_getD h j.val (by omega),
        show 8 * j.val + 8 = 8 * (j.val + 1) by omega]
    · have : j.val = words.val := by
        have := (UScalar.lt_equiv j words).not.mp ‹_›; omega
      simp only [WP.spec_ok]
      rw [ho, this, List.drop_of_length_le (by omega), List.append_nil]
  · exact ⟨hi, ho⟩

theorem finish_words_spec (h0 : List UInt64) (m : Wire.Bytes)
    (s : fictionet_kdf.sha512.Sha512State) (hs : Absorbs h0 m s)
    (words : Usize) (hw : words.val ≤ 8) (out : Slice U8) (hout : out.val.length = 8 * words.val) :
    fictionet_kdf.sha512.finish_words s words out ⦃ r =>
      r.val = wordsOut64 words.val
        ((chunks 128 (mdPad 128 16 m).length (mdPad 128 16 m)).foldl Sha512.compress h0) ⦄ := by
  obtain ⟨⟨hh, hused, hb⟩, hlen⟩ := hs
  have hu : s.used.val < 128 := by rw [hused]; omega
  have hR : (m.drop (fullLen m)).length = s.used.val := by simp [fullLen]; omega
  unfold fictionet_kdf.sha512.finish_words
  step as ⟨a, ha⟩
  step as ⟨i, hi⟩
  apply WP.spec_bind (finish_loop0_spec a i (by omega))
  intro blk hblk
  have hblk' : blk.val = m.drop (fullLen m) ++ [128#u8] ++ List.replicate (127 - s.used.val) 0#u8 := by
    rw [hblk, ha, Array.set_val_eq, hi, ← hb, List.take_succ_eq_append_getElem (by simp; omega),
      List.take_set_of_le (Nat.le_refl _)]
    simp only [List.getElem_set_self, List.append_assoc, List.singleton_append]
    congr 2; congr 1; omega
  have hbits : ∀ bits : U128, bits = core.num.U128.wrapping_mul s.length 8#u128 →
      Wire.beBytes 16 bits.val = Wire.beBytes 16 (8 * m.length) := by
    intro bits hbits
    rw [hbits, core.num.U128.wrapping_mul_val_eq, hlen, ← beBytes_mod 16 (8 * m.length)]
    congr 1
    simp only [UScalar.size, UScalarTy.U128_numBits_eq, show (8#u128 : U128).val = 8 from rfl]
    omega
  split
  · rename_i hge
    have hge' : 112 ≤ s.used.val := by scalar_tac
    step with compress_spec s.h blk as ⟨h1, hh1⟩
    step as ⟨bits, hbits'⟩
    apply WP.spec_bind (finish_loop1_spec (Array.repeat 128#usize 0#u8) bits)
    intro blk2 hblk2
    step with compress_spec h1 blk2 as ⟨h2, hh2⟩
    apply WP.spec_mono (finish_loop2_spec words hw h2 out.val hout out 0#usize (by simp)
      (by simp [wordsOut64]))
    intro r hr
    dsimp only [fullBlocks, fullLen] at hh hblk' hR
    rw [hr, chunks_mdPad_gen 128 16 (by decide) m,
      ← show (m.drop (128 * (m.length / 128))).length = m.length % 128 by rw [hR, hused],
      chunks_tail_two_gen 128 16 (by decide) (m.drop (128 * (m.length / 128))) (8 * m.length)
        (by rw [hR]; omega) (by rw [hR]; exact hu),
      List.foldl_append, ← hh, hh2, hh1, hblk2, hblk', hbits bits hbits']
    simp [Array.repeat_val, hR]
  · rename_i hlt
    have hlt' : s.used.val < 112 := by scalar_tac
    step as ⟨bits, hbits'⟩
    apply WP.spec_bind (finish_loop1_spec blk bits)
    intro blk2 hblk2
    step with compress_spec s.h blk2 as ⟨h2, hh2⟩
    apply WP.spec_mono (finish_loop2_spec words hw h2 out.val hout out 0#usize (by simp)
      (by simp [wordsOut64]))
    intro r hr
    dsimp only [fullBlocks, fullLen] at hh hblk' hR
    rw [hr, chunks_mdPad_gen 128 16 (by decide) m,
      ← show (m.drop (128 * (m.length / 128))).length = m.length % 128 by rw [hR, hused],
      chunks_tail_one_gen 128 16 (by decide) (m.drop (128 * (m.length / 128))) (8 * m.length)
        (by rw [hR]; omega),
      List.foldl_append, ← hh, hh2, hblk2, hblk', hbits bits hbits']
    simp only [List.foldl_cons, List.foldl_nil]
    congr 2
    rw [show m.drop (128 * (m.length / 128)) ++ [128#u8] ++ List.replicate (127 - s.used.val) 0#u8 =
        (m.drop (128 * (m.length / 128)) ++ [128#u8] ++ List.replicate (111 - s.used.val) 0#u8) ++
          List.replicate 16 0#u8 by
        rw [List.append_assoc _ _ (List.replicate 16 _), List.replicate_append_replicate]
        congr 2; omega,
      List.take_left' (by simp [hR]; omega), hR]

end Sha512Proof

/-! ## The translated SHA-384 and SHA-512 compute SHA-384 and SHA-512 -/

/-- The state `Sha384::start` returns. -/
def sha384Start : fictionet_kdf.sha512.Sha512State :=
  { h := fictionet_kdf.sha512.H0_384, block := Array.repeat 128#usize 0#u8, used := 0#usize,
    length := 0#u128 }

/-- The state `Sha512::start` returns. -/
def sha512Start : fictionet_kdf.sha512.Sha512State :=
  { h := fictionet_kdf.sha512.H0_512, block := Array.repeat 128#usize 0#u8, used := 0#usize,
    length := 0#u128 }

theorem sha384_start_spec :
    fictionet_kdf.sha512.Sha384.Insts.Fictionet_kdfIncrementalHashSha512State.start ⦃ s =>
      s = sha384Start ∧ Sha512Proof.Absorbs Sha512.h0_384 [] s ⦄ := by
  simp only [fictionet_kdf.sha512.Sha384.Insts.Fictionet_kdfIncrementalHashSha512State.start,
    WP.spec_ok]
  refine ⟨rfl, ⟨?_, by simp, by simp⟩, by simp⟩
  have : Sha512Proof.hOf fictionet_kdf.sha512.H0_384 = Sha512.h0_384 := by
    simp only [Sha512Proof.hOf, fictionet_kdf.sha512.H0_384, Array.make_val]
    decide
  simp [this, Sha512Proof.fullBlocks, Sha512Proof.fullLen, chunks_nil]

theorem sha512_start_spec :
    fictionet_kdf.sha512.Sha512.Insts.Fictionet_kdfIncrementalHashSha512State.start ⦃ s =>
      s = sha512Start ∧ Sha512Proof.Absorbs Sha512.h0_512 [] s ⦄ := by
  simp only [fictionet_kdf.sha512.Sha512.Insts.Fictionet_kdfIncrementalHashSha512State.start,
    WP.spec_ok]
  refine ⟨rfl, ⟨?_, by simp, by simp⟩, by simp⟩
  have : Sha512Proof.hOf fictionet_kdf.sha512.H0_512 = Sha512.h0_512 := by
    simp only [Sha512Proof.hOf, fictionet_kdf.sha512.H0_512, Array.make_val]
    decide
  simp [this, Sha512Proof.fullBlocks, Sha512Proof.fullLen, chunks_nil]

/-- The translated SHA-384 as a Lean incremental hash. -/
def sha384Hash : CryptoSpec.IncrementalHash fictionet_kdf.sha512.Sha512State where
  outLen := 48
  blockLen := 128
  init := sha384Start
  update s d :=
    if h : d.length ≤ Usize.max then
      match EntropyProofs.toOption
          (fictionet_kdf.sha512.Sha384.Insts.Fictionet_kdfIncrementalHashSha512State.update s
            (Slice.from d h)) with
      | some s' => s'
      | none => s
    else s
  finish s :=
    match EntropyProofs.toOption
        (fictionet_kdf.sha512.Sha384.Insts.Fictionet_kdfIncrementalHashSha512State.finish s
          (Slice.from (zeros 48) (by simp; scalar_tac))) with
    | some r => r.val
    | none => []

/-- The translated SHA-512 as a Lean incremental hash. -/
def sha512Hash : CryptoSpec.IncrementalHash fictionet_kdf.sha512.Sha512State where
  outLen := 64
  blockLen := 128
  init := sha512Start
  update s d :=
    if h : d.length ≤ Usize.max then
      match EntropyProofs.toOption
          (fictionet_kdf.sha512.Sha512.Insts.Fictionet_kdfIncrementalHashSha512State.update s
            (Slice.from d h)) with
      | some s' => s'
      | none => s
    else s
  finish s :=
    match EntropyProofs.toOption
        (fictionet_kdf.sha512.Sha512.Insts.Fictionet_kdfIncrementalHashSha512State.finish s
          (Slice.from (zeros 64) (by simp; scalar_tac))) with
    | some r => r.val
    | none => []

theorem sha384Hash_update (m : Wire.Bytes) (s : fictionet_kdf.sha512.Sha512State)
    (hs : Sha512Proof.Absorbs Sha512.h0_384 m s) (d : Wire.Bytes) (hd : d.length ≤ sliceMax) :
    Sha512Proof.Absorbs Sha512.h0_384 (m ++ d) (sha384Hash.update s d) := by
  have hd' : d.length ≤ Usize.max := le_trans hd sliceMax_le
  obtain ⟨s', h1, h2⟩ := TableProofs.ok_of_spec
    (Sha512Proof.update_state_spec Sha512.h0_384 m s hs (Slice.from d hd'))
  simp only [sha384Hash, fictionet_kdf.sha512.Sha384.Insts.Fictionet_kdfIncrementalHashSha512State.update,
    hd', ↓reduceDIte, h1, EntropyProofs.toOption_ok]
  simpa [Slice.from_val] using h2

theorem sha512Hash_update (m : Wire.Bytes) (s : fictionet_kdf.sha512.Sha512State)
    (hs : Sha512Proof.Absorbs Sha512.h0_512 m s) (d : Wire.Bytes) (hd : d.length ≤ sliceMax) :
    Sha512Proof.Absorbs Sha512.h0_512 (m ++ d) (sha512Hash.update s d) := by
  have hd' : d.length ≤ Usize.max := le_trans hd sliceMax_le
  obtain ⟨s', h1, h2⟩ := TableProofs.ok_of_spec
    (Sha512Proof.update_state_spec Sha512.h0_512 m s hs (Slice.from d hd'))
  simp only [sha512Hash, fictionet_kdf.sha512.Sha512.Insts.Fictionet_kdfIncrementalHashSha512State.update,
    hd', ↓reduceDIte, h1, EntropyProofs.toOption_ok]
  simpa [Slice.from_val] using h2

theorem sha384Hash_fold (parts : List Wire.Bytes) (hp : Fits parts) :
    ∀ (m : Wire.Bytes) (s : fictionet_kdf.sha512.Sha512State),
      Sha512Proof.Absorbs Sha512.h0_384 m s →
      Sha512Proof.Absorbs Sha512.h0_384 (m ++ parts.flatten) (parts.foldl sha384Hash.update s) := by
  induction parts with
  | nil => intro m s hs; simpa using hs
  | cons p ps ih =>
    intro m s hs
    have hps : Fits ps := fun q hq => hp q (List.mem_cons_of_mem _ hq)
    have := ih hps (m ++ p) (sha384Hash.update s p) (sha384Hash_update m s hs p (hp p (by simp)))
    simpa [List.append_assoc] using this

theorem sha512Hash_fold (parts : List Wire.Bytes) (hp : Fits parts) :
    ∀ (m : Wire.Bytes) (s : fictionet_kdf.sha512.Sha512State),
      Sha512Proof.Absorbs Sha512.h0_512 m s →
      Sha512Proof.Absorbs Sha512.h0_512 (m ++ parts.flatten) (parts.foldl sha512Hash.update s) := by
  induction parts with
  | nil => intro m s hs; simpa using hs
  | cons p ps ih =>
    intro m s hs
    have hps : Fits ps := fun q hq => hp q (List.mem_cons_of_mem _ hq)
    have := ih hps (m ++ p) (sha512Hash.update s p) (sha512Hash_update m s hs p (hp p (by simp)))
    simpa [List.append_assoc] using this

/-- `CryptoImpl.Obligations.sha384_computes` for the translated SHA-384. -/
theorem sha384_computes : sha384Hash.Computes CryptoSpec.sha384 := by
  refine ⟨rfl, rfl, fun parts hp => ?_⟩
  have hstart : Sha512Proof.Absorbs Sha512.h0_384 [] sha384Start := by
    obtain ⟨s, _, he, ha⟩ := TableProofs.ok_of_spec sha384_start_spec
    simpa only [he] using ha
  have hs := sha384Hash_fold parts hp [] sha384Start hstart
  simp only [List.nil_append] at hs
  obtain ⟨r, h1, h2⟩ := TableProofs.ok_of_spec (Sha512Proof.finish_words_spec Sha512.h0_384 _ _ hs
    6#usize (by decide) (Slice.from (zeros 48) (by simp; scalar_tac)) (by simp [Slice.from_val]))
  dsimp only [sha384Hash, fictionet_kdf.sha512.Sha384.Insts.Fictionet_kdfIncrementalHashSha512State.finish] at h1 ⊢
  rw [h1, EntropyProofs.toOption_ok]
  exact h2

/-- `CryptoImpl.Obligations.sha512_computes` for the translated SHA-512. -/
theorem sha512_computes : sha512Hash.Computes CryptoSpec.sha512 := by
  refine ⟨rfl, rfl, fun parts hp => ?_⟩
  have hstart : Sha512Proof.Absorbs Sha512.h0_512 [] sha512Start := by
    obtain ⟨s, _, he, ha⟩ := TableProofs.ok_of_spec sha512_start_spec
    simpa only [he] using ha
  have hs := sha512Hash_fold parts hp [] sha512Start hstart
  simp only [List.nil_append] at hs
  obtain ⟨r, h1, h2⟩ := TableProofs.ok_of_spec (Sha512Proof.finish_words_spec Sha512.h0_512 _ _ hs
    8#usize (by decide) (Slice.from (zeros 64) (by simp; scalar_tac)) (by simp [Slice.from_val]))
  dsimp only [sha512Hash, fictionet_kdf.sha512.Sha512.Insts.Fictionet_kdfIncrementalHashSha512State.finish] at h1 ⊢
  rw [h1, EntropyProofs.toOption_ok]
  exact h2

/-- RFC 6234 8.5, TEST1 ("abc") and TEST2_2 split across two parts, for SHA-384
through the translation. -/
theorem sha384_rfc6234 :
    sha384Hash.finish (sha384Hash.update sha384Start (ascii "abc")) =
      hex ("cb00753f45a35e8bb5a03d699ac65007272c32ab0eded163" ++
        "1a8b605a43ff5bed8086072ba1e7cc2358baeca134c825a7") ∧
    sha384Hash.finish (sha384Hash.update (sha384Hash.update sha384Start
        (ascii "abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklm"))
        (ascii "noijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu")) =
      hex ("09330c33f71147e83d192fc782cd1b4753111b173b3b05d2" ++
        "2fa08086e3b0f712fcc7c71a557e2db966c3e9fa91746039") := by
  constructor
  · have := sha384_computes.2.2 [ascii "abc"]
      (fits_singleton (by exact le_trans (by decide +kernel) sliceMax_ge))
    simp only [List.foldl_cons, List.foldl_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil] at this
    exact this.trans (by decide +kernel)
  · have := sha384_computes.2.2
      [ascii "abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklm",
       ascii "noijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu"]
      (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with hp | hp <;> rw [hp] <;>
          exact le_trans (by decide +kernel) sliceMax_ge)
    simp only [List.foldl_cons, List.foldl_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil] at this
    exact this.trans (by decide +kernel)

/-- RFC 6234 8.5, TEST1 ("abc") and TEST2_2 split across two parts, for SHA-512
through the translation. -/
theorem sha512_rfc6234 :
    sha512Hash.finish (sha512Hash.update sha512Start (ascii "abc")) =
      hex ("ddaf35a193617abacc417349ae20413112e6fa4e89a97ea2" ++
        "0a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f") ∧
    sha512Hash.finish (sha512Hash.update (sha512Hash.update sha512Start
        (ascii "abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklm"))
        (ascii "noijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu")) =
      hex ("8e959b75dae313da8cf4f72814fc143f8f7779c6eb9f7fa1" ++
        "7299aeadb6889018501d289e4900f7e4331b99dec4b5433ac7d329eeb6dd26545e96e55b874be909") := by
  constructor
  · have := sha512_computes.2.2 [ascii "abc"]
      (fits_singleton (by exact le_trans (by decide +kernel) sliceMax_ge))
    simp only [List.foldl_cons, List.foldl_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil] at this
    exact this.trans (by decide +kernel)
  · have := sha512_computes.2.2
      [ascii "abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklm",
       ascii "noijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu"]
      (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with hp | hp <;> rw [hp] <;>
          exact le_trans (by decide +kernel) sliceMax_ge)
    simp only [List.foldl_cons, List.foldl_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil] at this
    exact this.trans (by decide +kernel)

end CryptoProofs
