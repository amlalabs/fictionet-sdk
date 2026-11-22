import LinkEthEncode
import LinkWire
import CodecMeaning.Checksum

/-! # Ethernet FCS (IEEE 802.3 clause 3.2.9)

Proves that the reflected bitwise CRC-32 in `protocols/link/src/ethernet.rs`
(`ethernet.fcs_update`, `ethernet.fcs`, `ethernet.decode_with_fcs`, and
`ethernet.encode_with_fcs`) refines the IEEE 802.3 clause 3.2.9 polynomial-division
specification in `LinkProtoSpec` (`Link.Eth.crcBits`, `Link.Eth.fcsOctets`,
`Link.Eth.decodeWithFcs`, `Link.Eth.ReceivesWithFcs`, and
`Link.Eth.EncodesWithFcs`). -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_link Wire CodecMeaning LinkPz LinkEthDecode LinkEthEncode

namespace LinkEthFcs

/-! ## Pure GF(2) bit-list model of CRC-32 -/

/-- 32 bits of a `U32`, LSB first (bit 0 at index 0, bit 31 at index 31). -/
def bits32 (c : U32) : List Bool :=
  (List.range 32).map fun i => c.val.testBit i

/-- Bitwise XOR of two bit lists. -/
def xorL (a b : List Bool) : List Bool :=
  List.zipWith (· != ·) a b

/-- The 32 zero bits. -/
abbrev z32 : List Bool := List.replicate 32 false

/-- One reflected CRC-32 bit step on a 32-bit state `r` with input bit `m`. -/
def stepBit (r : List Bool) (m : Bool) : List Bool :=
  let shifted := r.tail ++ [false]
  if (r.headD false != m) then xorL shifted Link.Eth.generatorLow else shifted

@[simp] theorem bits32_length (c : U32) : (bits32 c).length = 32 := by
  simp [bits32]

@[simp] theorem generatorLow_length : Link.Eth.generatorLow.length = 32 := by
  simp [Link.Eth.generatorLow]

theorem xorL_length {a b : List Bool} (ha : a.length = 32) (hb : b.length = 32) :
    (xorL a b).length = 32 := by
  simp [xorL, ha, hb]

theorem stepBit_length {r : List Bool} (hr : r.length = 32) (m : Bool) :
    (stepBit r m).length = 32 := by
  unfold stepBit
  split_ifs
  · exact xorL_length (by simp [hr]) generatorLow_length
  · simp [hr]

theorem divStep_length {r : List Bool} (hr : r.length = 32) (m : Bool) :
    (Link.Eth.divStep r m).length = 32 := by
  unfold Link.Eth.divStep
  split_ifs
  · exact xorL_length (by simp [hr]) generatorLow_length
  · simp [hr]

theorem foldl_stepBit_length {r : List Bool} (hr : r.length = 32) (ms : List Bool) :
    (ms.foldl stepBit r).length = 32 := by
  induction ms generalizing r with
  | nil => exact hr
  | cons m ms ih => exact ih (stepBit_length hr m)

theorem foldl_divStep_length {r : List Bool} (hr : r.length = 32) (ms : List Bool) :
    (ms.foldl Link.Eth.divStep r).length = 32 := by
  induction ms generalizing r with
  | nil => exact hr
  | cons m ms ih => exact ih (divStep_length hr m)

theorem polyRem_length (p : List Bool) : (Link.Eth.polyRem p).length = 32 :=
  foldl_divStep_length (by simp) p

theorem xorL_zero_left {a : List Bool} (ha : a.length = 32) : xorL z32 a = a := by
  apply List.ext_getElem
  · simp [xorL, z32, ha]
  · intro i hi _
    simp only [xorL, z32, List.getElem_zipWith, List.getElem_replicate, Bool.false_bne]

theorem xorL_zero_right {a : List Bool} (ha : a.length = 32) : xorL a z32 = a := by
  apply List.ext_getElem
  · simp [xorL, z32, ha]
  · intro i hi _
    simp only [xorL, z32, List.getElem_zipWith, List.getElem_replicate, Bool.bne_false]

theorem xorL_ones_right {a : List Bool} (ha : a.length = 32) :
    xorL a (List.replicate 32 true) = a.map (! ·) := by
  apply List.ext_getElem
  · simp [xorL, ha]
  · intro i hi _
    simp only [xorL, List.getElem_zipWith, List.getElem_replicate, List.getElem_map, Bool.bne_true]

private theorem list_tail_append_getElem {r : List Bool} (hr : r.length = 32) (x : Bool)
    (i : Nat) (hi : i < 32) :
    (r.tail ++ [x])[i]'(by simp [hr]; omega) =
      if h : i < 31 then r[i + 1]'(by omega) else x := by
  by_cases h : i < 31
  · rw [List.getElem_append_left (by simp [hr]; omega)]
    simp [h]
  · rw [List.getElem_append_right (by simp [hr]; omega)]
    have hi31 : i = 31 := by omega
    subst hi31
    simp [hr]

private theorem headD_eq_getElem0 {r : List Bool} (hr : r.length = 32) :
    r.headD false = r[0]'(by omega) := by
  cases r with
  | nil => simp at hr
  | cons a t => rfl

theorem stepBit_xor {r₁ r₂ : List Bool} (h₁ : r₁.length = 32) (h₂ : r₂.length = 32) (m₁ m₂ : Bool) :
    stepBit (xorL r₁ r₂) (m₁ != m₂) = xorL (stepBit r₁ m₁) (stepBit r₂ m₂) := by
  have hx : (xorL r₁ r₂).length = 32 := xorL_length h₁ h₂
  apply List.ext_getElem
  · rw [stepBit_length hx, xorL_length (stepBit_length h₁ _) (stepBit_length h₂ _)]
  · intro i hi hi2
    have hi32 : i < 32 := by rw [stepBit_length hx] at hi; exact hi
    have hhead : (xorL r₁ r₂).headD false = (r₁.headD false != r₂.headD false) := by
      rw [headD_eq_getElem0 hx, headD_eq_getElem0 h₁, headD_eq_getElem0 h₂]
      simp [xorL]
    have hsh : ∀ (r : List Bool) (hr : r.length = 32) (m : Bool),
        (stepBit r m)[i]'(by rw [stepBit_length hr]; exact hi32) =
          ((r.tail ++ [false])[i]'(by simp [hr]; exact hi32) !=
            if (r.headD false != m) then Link.Eth.generatorLow[i]'(by rw [generatorLow_length]; exact hi32) else false) := by
      intro r hr m
      unfold stepBit
      split_ifs <;> simp [xorL]
    have hxr : (xorL (stepBit r₁ m₁) (stepBit r₂ m₂))[i]'hi2 =
        ((stepBit r₁ m₁)[i]'(by rw [stepBit_length h₁]; exact hi32) !=
          (stepBit r₂ m₂)[i]'(by rw [stepBit_length h₂]; exact hi32)) := by
      simp [xorL]
    rw [hsh _ hx, hxr, hsh _ h₁, hsh _ h₂, hhead]
    have hshift :
        ((xorL r₁ r₂).tail ++ [false])[i]'(by simp [hx]; exact hi32) =
          (((r₁.tail ++ [false])[i]'(by simp [h₁]; exact hi32)) !=
            ((r₂.tail ++ [false])[i]'(by simp [h₂]; exact hi32))) := by
      rw [list_tail_append_getElem hx false i hi32, list_tail_append_getElem h₁ false i hi32,
        list_tail_append_getElem h₂ false i hi32]
      split_ifs <;> simp [xorL]
    rw [hshift]
    cases (r₁.tail ++ [false])[i]'(by simp [h₁]; exact hi32) <;>
      cases (r₂.tail ++ [false])[i]'(by simp [h₂]; exact hi32) <;>
      cases r₁.headD false <;> cases r₂.headD false <;> cases m₁ <;> cases m₂ <;>
      cases Link.Eth.generatorLow[i]'(by rw [generatorLow_length]; exact hi32) <;> rfl

theorem divStep_xor {r₁ r₂ : List Bool} (h₁ : r₁.length = 32) (h₂ : r₂.length = 32) (m₁ m₂ : Bool) :
    Link.Eth.divStep (xorL r₁ r₂) (m₁ != m₂) =
      xorL (Link.Eth.divStep r₁ m₁) (Link.Eth.divStep r₂ m₂) := by
  have hx : (xorL r₁ r₂).length = 32 := xorL_length h₁ h₂
  apply List.ext_getElem
  · rw [divStep_length hx, xorL_length (divStep_length h₁ _) (divStep_length h₂ _)]
  · intro i hi hi2
    have hi32 : i < 32 := by rw [divStep_length hx] at hi; exact hi
    have hhead : (xorL r₁ r₂).headD false = (r₁.headD false != r₂.headD false) := by
      rw [headD_eq_getElem0 hx, headD_eq_getElem0 h₁, headD_eq_getElem0 h₂]
      simp [xorL]
    have hsh : ∀ (r : List Bool) (hr : r.length = 32) (m : Bool),
        (Link.Eth.divStep r m)[i]'(by rw [divStep_length hr]; exact hi32) =
          ((r.tail ++ [m])[i]'(by simp [hr]; exact hi32) !=
            if r.headD false then Link.Eth.generatorLow[i]'(by rw [generatorLow_length]; exact hi32) else false) := by
      intro r hr m
      unfold Link.Eth.divStep
      split_ifs <;> simp
    have hxr : (xorL (Link.Eth.divStep r₁ m₁) (Link.Eth.divStep r₂ m₂))[i]'hi2 =
        ((Link.Eth.divStep r₁ m₁)[i]'(by rw [divStep_length h₁]; exact hi32) !=
          (Link.Eth.divStep r₂ m₂)[i]'(by rw [divStep_length h₂]; exact hi32)) := by
      simp [xorL]
    rw [hsh _ hx, hxr, hsh _ h₁, hsh _ h₂, hhead]
    have hshift :
        ((xorL r₁ r₂).tail ++ [m₁ != m₂])[i]'(by simp [hx]; exact hi32) =
          (((r₁.tail ++ [m₁])[i]'(by simp [h₁]; exact hi32)) !=
            ((r₂.tail ++ [m₂])[i]'(by simp [h₂]; exact hi32))) := by
      rw [list_tail_append_getElem hx (m₁ != m₂) i hi32, list_tail_append_getElem h₁ m₁ i hi32,
        list_tail_append_getElem h₂ m₂ i hi32]
      split_ifs <;> simp [xorL]
    rw [hshift]
    cases (r₁.tail ++ [m₁])[i]'(by simp [h₁]; exact hi32) <;>
      cases (r₂.tail ++ [m₂])[i]'(by simp [h₂]; exact hi32) <;>
      cases r₁.headD false <;> cases r₂.headD false <;>
      cases Link.Eth.generatorLow[i]'(by rw [generatorLow_length]; exact hi32) <;> rfl

theorem foldl_divStep_zero_xor (n : Nat) {r₁ r₂ : List Bool}
    (h₁ : r₁.length = 32) (h₂ : r₂.length = 32) :
    (List.replicate n false).foldl Link.Eth.divStep (xorL r₁ r₂) =
      xorL ((List.replicate n false).foldl Link.Eth.divStep r₁)
        ((List.replicate n false).foldl Link.Eth.divStep r₂) := by
  induction n generalizing r₁ r₂ with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.foldl_cons]
    have h := divStep_xor h₁ h₂ false false
    simp only [bne_self_eq_false] at h
    rw [h]
    exact ih (divStep_length h₁ false) (divStep_length h₂ false)

private theorem foldl_divStep_zero_unit (m : Bool) :
    (List.replicate 32 false).foldl Link.Eth.divStep (List.replicate 31 false ++ [m]) =
      if m then Link.Eth.generatorLow else z32 := by
  cases m <;> decide

private theorem divStep_split {r : List Bool} (hr : r.length = 32) (m : Bool) :
    Link.Eth.divStep r m = xorL (Link.Eth.divStep r false) (List.replicate 31 false ++ [m]) := by
  have hl : (List.replicate 31 false ++ [m]).length = 32 := by simp
  apply List.ext_getElem
  · rw [divStep_length hr, xorL_length (divStep_length hr _) hl]
  · intro i hi _
    have hi32 : i < 32 := by rw [divStep_length hr] at hi; exact hi
    have hunit : (List.replicate 31 false ++ [m])[i]'(by simp; exact hi32) =
        if i < 31 then false else m := by
      by_cases h31 : i < 31
      · rw [List.getElem_append_left (by simp; omega)]
        simp only [List.getElem_replicate, h31, ↓reduceIte]
      · rw [List.getElem_append_right (by simp; omega)]
        have hi31 : i = 31 := by omega
        subst hi31
        simp
    have hsh : ∀ x, (Link.Eth.divStep r x)[i]'(by rw [divStep_length hr]; exact hi32) =
        ((if h : i < 31 then r[i + 1]'(by omega) else x) !=
          if r.headD false then Link.Eth.generatorLow[i]'(by rw [generatorLow_length]; exact hi32) else false) := by
      intro x
      unfold Link.Eth.divStep
      split_ifs <;> simp [list_tail_append_getElem hr x i hi32]
    have hxr : (xorL (Link.Eth.divStep r false) (List.replicate 31 false ++ [m]))[i]'(by
        rw [xorL_length (divStep_length hr _) hl]; exact hi32) =
        ((Link.Eth.divStep r false)[i]'(by rw [divStep_length hr]; exact hi32) !=
          (List.replicate 31 false ++ [m])[i]'(by simp; exact hi32)) := by
      simp [xorL]
    rw [hsh m, hxr, hsh false, hunit]
    by_cases h31 : i < 31
    · simp [h31]
    · simp only [h31, ↓reduceDIte, ↓reduceIte]
      cases m <;> cases r.headD false <;>
        cases Link.Eth.generatorLow[i]'(by rw [generatorLow_length]; exact hi32) <;> rfl

private theorem divStep_zero_xor_gen {s : List Bool} (hs : s.length = 32) (m : Bool) :
    xorL (Link.Eth.divStep s false) (if m then Link.Eth.generatorLow else z32) = stepBit s m := by
  cases m with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, xorL_zero_right (divStep_length hs false)]
    unfold Link.Eth.divStep stepBit xorL
    simp
  | true =>
    simp only [↓reduceIte]
    apply List.ext_getElem
    · rw [xorL_length (divStep_length hs false) generatorLow_length, stepBit_length hs true]
    · intro i hi _
      have hi32 : i < 32 := by rw [xorL_length (divStep_length hs false) generatorLow_length] at hi; exact hi
      have h1 : (xorL (Link.Eth.divStep s false) Link.Eth.generatorLow)[i]'hi =
          ((Link.Eth.divStep s false)[i]'(by rw [divStep_length hs]; exact hi32) !=
            Link.Eth.generatorLow[i]'(by rw [generatorLow_length]; exact hi32)) := by
        simp [xorL]
      rw [h1]
      have hdiv : (Link.Eth.divStep s false)[i]'(by rw [divStep_length hs]; exact hi32) =
          ((s.tail ++ [false])[i]'(by simp [hs]; exact hi32) !=
            if s.headD false then Link.Eth.generatorLow[i]'(by rw [generatorLow_length]; exact hi32) else false) := by
        unfold Link.Eth.divStep
        split_ifs <;> simp
      have hst : (stepBit s true)[i]'(by rw [stepBit_length hs]; exact hi32) =
          ((s.tail ++ [false])[i]'(by simp [hs]; exact hi32) !=
            if (s.headD false != true) then Link.Eth.generatorLow[i]'(by rw [generatorLow_length]; exact hi32) else false) := by
        unfold stepBit
        split_ifs <;> simp [xorL]
      rw [hdiv, hst]
      cases (s.tail ++ [false])[i]'(by simp [hs]; exact hi32) <;>
        cases s.headD false <;>
        cases Link.Eth.generatorLow[i]'(by rw [generatorLow_length]; exact hi32) <;> rfl

private theorem replicate_cons_eq_append (n : Nat) (x : Bool) :
    x :: List.replicate n x = List.replicate n x ++ [x] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, ← ih]

theorem foldl_divStep_zero_step {r : List Bool} (hr : r.length = 32) (m : Bool) :
    (List.replicate 32 false).foldl Link.Eth.divStep (Link.Eth.divStep r m) =
      stepBit ((List.replicate 32 false).foldl Link.Eth.divStep r) m := by
  rw [divStep_split hr m, foldl_divStep_zero_xor 32 (divStep_length hr false) (by simp),
    foldl_divStep_zero_unit m]
  have hshift :
      (List.replicate 32 false).foldl Link.Eth.divStep (Link.Eth.divStep r false) =
        Link.Eth.divStep ((List.replicate 32 false).foldl Link.Eth.divStep r) false := by
    change (false :: List.replicate 32 false).foldl Link.Eth.divStep r = _
    rw [replicate_cons_eq_append, List.foldl_append]
    rfl
  rw [hshift]
  exact divStep_zero_xor_gen (foldl_divStep_length hr _) m

/-- Polynomial remainder of `p * x^32` equals folding the reflected `stepBit` from zero. -/
theorem polyRem_shift32 (p : List Bool) :
    Link.Eth.polyRem (p ++ z32) = p.foldl stepBit z32 := by
  induction p using List.reverseRecOn with
  | nil => decide
  | append_singleton p m ih =>
    simp only [Link.Eth.polyRem, List.append_assoc, List.foldl_append, List.foldl_cons,
      List.foldl_nil] at ih ⊢
    rw [foldl_divStep_zero_step (foldl_divStep_length (by simp) p) m, ih]

/-- Suffix mask used to prove the initial-complement (`0xFFFF_FFFF`) identity. -/
private def initMask (k : Nat) : List Bool :=
  List.replicate (32 - k) true ++ List.replicate k false

private theorem initMask_length {k : Nat} (hk : k ≤ 32) : (initMask k).length = 32 := by
  simp [initMask]; omega

private theorem stepBit_initMask {k : Nat} (hk : k < 32) :
    stepBit (initMask k) true = initMask (k + 1) := by
  have hpos : 32 - k = (31 - k) + 1 := by omega
  have hrep : List.replicate (32 - k) true = true :: List.replicate (31 - k) true := by
    rw [hpos, List.replicate_succ]
  have hhead : (initMask k).headD false = true := by
    simp [initMask, hrep]
  unfold stepBit
  rw [hhead]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, initMask, hrep,
    List.cons_append, List.tail_cons, show 32 - (k + 1) = 31 - k by omega,
    List.append_assoc]
  congr 1
  rw [List.replicate_succ, replicate_cons_eq_append]

private theorem foldl_stepBit_initMask (l : List Bool) (k : Nat) (r : List Bool)
    (hr : r.length = 32) (hk : k + l.length = 32) :
    l.foldl stepBit (xorL r (initMask k)) =
      xorL ((l.map (! ·)).foldl stepBit r) (initMask 32) := by
  induction l generalizing k r with
  | nil =>
    have hk32 : k = 32 := by simpa using hk
    subst hk32
    rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons]
    have hklt : k < 32 := by simp at hk; omega
    have hx : x = ((!x) != true) := by cases x <;> rfl
    conv_lhs => arg 2; rw [hx]
    rw [stepBit_xor hr (initMask_length (by omega)) (!x) true, stepBit_initMask hklt]
    exact ih (k + 1) (stepBit r (!x)) (stepBit_length hr (!x)) (by simp at hk; omega)

/-- Starting reflected CRC-32 from `1^32` on `bits` (with `32 ≤ bits.length`) equals
`polyRem (flip32 bits ++ z32)`. -/
theorem foldl_stepBit_ones (bits : List Bool) (h32 : 32 ≤ bits.length) :
    bits.foldl stepBit (List.replicate 32 true) =
      Link.Eth.polyRem (((bits.take 32).map (! ·) ++ bits.drop 32) ++ z32) := by
  rw [polyRem_shift32]
  have htake : (bits.take 32).length = 32 := by simp [h32]
  have hsplit : bits = bits.take 32 ++ bits.drop 32 := (List.take_append_drop 32 bits).symm
  conv_lhs => rw [hsplit, List.foldl_append]
  have hinit : List.replicate 32 true = xorL z32 (initMask 0) := by
    rw [xorL_zero_left (initMask_length (by omega))]
    simp [initMask]
  rw [hinit, foldl_stepBit_initMask (bits.take 32) 0 z32 (by simp) (by omega)]
  have h32z : initMask 32 = z32 := by simp [initMask, z32]
  rw [h32z, xorL_zero_right (foldl_stepBit_length (by simp) _), List.foldl_append]

/-! ## Connecting Rust `fcs_update` to `stepBit` -/

theorem bits32_xor (a b : U32) : bits32 (a ^^^ b) = xorL (bits32 a) (bits32 b) := by
  apply List.ext_getElem
  · simp [bits32, xorL]
  · intro i hi _
    simp [bits32, xorL, UScalar.val_xor, Nat.testBit_xor]

theorem bits32_poly : bits32 ethernet.CRC32_POLY = Link.Eth.generatorLow := by
  unfold ethernet.CRC32_POLY
  decide

theorem bits32_ones : bits32 4294967295#u32 = List.replicate 32 true := by
  decide

theorem bits32_shr1 (c : U32) :
    ∃ v : U32, c >>> 1#i32 = ok v ∧ bits32 v = (bits32 c).tail ++ [false] := by
  obtain ⟨v, hv, hval, -⟩ :=
    Library.ok_of_spec (U32.ShiftRight_IScalar_spec c 1#i32 (by decide) (by decide))
  have hval' : v.val = c.val >>> 1 := by simpa using hval
  refine ⟨v, hv, ?_⟩
  apply List.ext_getElem
  · simp [bits32]
  · intro i hi _
    have hi32 : i < 32 := by simp [bits32] at hi; exact hi
    rw [list_tail_append_getElem (bits32_length c) false i hi32]
    simp only [bits32, List.getElem_map, List.getElem_range, hval', Nat.testBit_shiftRight]
    split_ifs with h31
    · rw [Nat.add_comm]
    · have hi31 : i = 31 := by omega
      subst hi31
      have hc : c.val < 2 ^ 32 := by scalar_tac
      exact Nat.testBit_lt_two_pow hc

private theorem low_bit_iff (c : U32) :
    ((c &&& 1#u32) != 0#u32) = (bits32 c).headD false := by
  have hhead : (bits32 c).headD false = c.val.testBit 0 := rfl
  rw [hhead, Nat.testBit_zero]
  have hand : (c &&& 1#u32).val = c.val % 2 := by
    rw [UScalar.val_and, show (1#u32).val = 1 from rfl, Nat.and_one_is_mod]
  cases hmod : c.val % 2 with
  | zero =>
    have h0 : (c &&& 1#u32) = 0#u32 := UScalar.eq_of_val_eq (by rw [hand, hmod]; rfl)
    simp [h0]
  | succ k =>
    have hk : k = 0 := by omega
    subst hk
    have hne : (c &&& 1#u32) ≠ 0#u32 := fun he => by
      have := congrArg UScalar.val he
      rw [hand, hmod] at this
      exact absurd this (by decide)
    simp [bne_iff_ne.mpr hne]

/-- One iteration of `fcs_update_loop0_loop0` applies `stepBit _ false` to `bits32 crc`. -/
theorem fcs_inner_step (c : U32) :
    ∃ c' : U32,
      (do
        let low ← lift (c &&& 1#u32)
        let crc1 ← c >>> 1#i32
        if low != 0#u32 then ok (crc1 ^^^ ethernet.CRC32_POLY) else ok crc1) = ok c' ∧
      bits32 c' = stepBit (bits32 c) false := by
  obtain ⟨v, hv, hvb⟩ := bits32_shr1 c
  cases hlow : ((c &&& 1#u32) != 0#u32) with
  | true =>
    refine ⟨v ^^^ ethernet.CRC32_POLY, ?_, ?_⟩
    · simp only [lift, hv, bind_ok, hlow, ↓reduceIte]
    · rw [bits32_xor, hvb, bits32_poly]
      unfold stepBit
      have hh : (bits32 c).headD false = true := by rw [← low_bit_iff, hlow]
      rw [hh]
      rfl
  | false =>
    refine ⟨v, ?_, ?_⟩
    · simp only [lift, hv, bind_ok, hlow, Bool.false_eq_true, ↓reduceIte]
    · rw [hvb]
      unfold stepBit
      have hh : (bits32 c).headD false = false := by rw [← low_bit_iff, hlow]
      rw [hh]
      rfl

/-- The 8-bit inner loop applies `stepBit _ false` `8 - bit` times. -/
theorem fcs_inner_loop (n : Nat) (hn : n ≤ 8) (c : U32) (bit : I32) (hbit : bit.val = (8 - n : Int)) :
    ∃ c' : U32, ethernet.fcs_update_loop0_loop0 c bit = ok c' ∧
      bits32 c' = (List.replicate n false).foldl stepBit (bits32 c) := by
  have h8 : (8#i32).val = 8 := rfl
  have h1 : (1#i32).val = 1 := rfl
  induction n generalizing c bit with
  | zero =>
    have hge : ¬ (bit < 8#i32) := by
      intro hlt
      have : bit.val < (8#i32).val := hlt
      omega
    refine ⟨c, ?_, rfl⟩
    unfold ethernet.fcs_update_loop0_loop0
    simp [hge]
  | succ n ih =>
    have hlt : bit < 8#i32 := by
      show bit.val < (8#i32).val
      omega
    obtain ⟨c1, hc1, hb1⟩ := fcs_inner_step c
    obtain ⟨bit1, hbit1, hbit1v⟩ :=
      Library.ok_of_spec (I32.add_spec (x := bit) (y := 1#i32) (by scalar_tac) (by scalar_tac))
    obtain ⟨c', hc', hb'⟩ := ih (by omega) c1 bit1 (by omega)
    refine ⟨c', ?_, ?_⟩
    · unfold ethernet.fcs_update_loop0_loop0
      simp only [hlt, ↓reduceIte]
      have hbody :
          (do
            let low ← lift (c &&& 1#u32)
            let crc1 ← c >>> 1#i32
            let crc2 ← if low != 0#u32 then ok (crc1 ^^^ ethernet.CRC32_POLY) else ok crc1
            let bit1 ← bit + 1#i32
            ethernet.fcs_update_loop0_loop0 crc2 bit1) =
          ethernet.fcs_update_loop0_loop0 c1 bit1 := by
        obtain ⟨v, hv, _⟩ := bits32_shr1 c
        cases hlow : ((c &&& 1#u32) != 0#u32) with
        | true =>
          simp only [lift, hv, bind_ok, hlow, ↓reduceIte, ok.injEq] at hc1 ⊢
          rw [← hc1, hbit1, bind_ok]
        | false =>
          simp only [lift, hv, bind_ok, hlow, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hc1 ⊢
          rw [← hc1, hbit1, bind_ok]
      rw [hbody, hc']
    · simp only [List.replicate_succ, List.foldl_cons, ← hb1, hb']

/-- Residual bits of byte `b` after `k` right shifts. -/
private def byteMask (b : U8) (k : Nat) : List Bool :=
  (List.range 32).map fun i => if i + k < 8 then b.val.testBit (i + k) else false

private theorem byteMask_length (b : U8) (k : Nat) : (byteMask b k).length = 32 := by
  simp [byteMask]

private theorem byteMask_zero (b : U8) :
    byteMask b 0 = bits32 (UScalar.cast .U32 b) := by
  apply List.ext_getElem
  · simp [byteMask, bits32]
  · intro i hi _
    simp only [byteMask, bits32, List.getElem_map, List.getElem_range, Nat.add_zero]
    have hcv : (UScalar.cast .U32 b).val = b.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by have := b.hmax; scalar_tac)
    rw [hcv]
    split_ifs with h8
    · rfl
    · have hb : b.val < 2 ^ 8 := by scalar_tac
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))).symm

private theorem byteMask_eight (b : U8) : byteMask b 8 = z32 := by
  apply List.ext_getElem
  · simp [byteMask, z32]
  · intro i hi _
    simp [byteMask, z32]

private theorem stepBit_byteMask (b : U8) {k : Nat} (hk : k < 8) :
    stepBit (byteMask b k) (b.val.testBit k) = byteMask b (k + 1) := by
  have hhead : (byteMask b k).headD false = b.val.testBit k := by
    simp [byteMask, List.range_succ_eq_map, hk]
  unfold stepBit
  rw [hhead]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  apply List.ext_getElem
  · simp [byteMask]
  · intro i hi _
    have hi32 : i < 32 := by simp [byteMask] at hi; exact hi
    rw [list_tail_append_getElem (byteMask_length b k) false i hi32]
    simp only [byteMask, List.getElem_map, List.getElem_range]
    split_ifs with h31 h1 h2
    · congr 1; omega
    · omega
    · omega
    · rfl
    · omega
    · rfl

private theorem foldl_stepBit_byte (b : U8) (k : Nat) (hk : k ≤ 8) (r : List Bool)
    (hr : r.length = 32) :
    (List.replicate (8 - k) false).foldl stepBit (xorL r (byteMask b k)) =
      xorL (((List.range (8 - k)).map fun j => b.val.testBit (k + j)).foldl stepBit r)
        (byteMask b 8) := by
  induction hn : 8 - k generalizing k r with
  | zero =>
    have hk8 : k = 8 := by omega
    subst hk8
    rfl
  | succ m ih =>
    have hklt : k < 8 := by omega
    simp only [List.replicate_succ, List.foldl_cons, List.range_succ_eq_map, List.map_cons,
      List.map_map, Function.comp_def, Nat.add_zero]
    have hz : false = (b.val.testBit k != b.val.testBit k) := by simp
    conv_lhs => arg 2; rw [hz]
    rw [stepBit_xor hr (byteMask_length b k) (b.val.testBit k) (b.val.testBit k),
      stepBit_byteMask b hklt]
    have hstep := ih (k + 1) (by omega) (stepBit r (b.val.testBit k)) (stepBit_length hr _) (by omega)
    rw [hstep]
    congr 2
    apply List.ext_getElem
    · simp
    · intro j hj _
      simp only [List.getElem_map, List.getElem_range]
      congr 1; omega

/-- Processing one byte `b` in `fcs_update` equals folding `stepBit` over `octetBits (ofWire b)`. -/
theorem fcs_one_byte (c : U32) (b : U8) :
    ∃ c' : U32,
      ethernet.fcs_update_loop0_loop0 (c ^^^ UScalar.cast .U32 b) 0#i32 = ok c' ∧
      bits32 c' = (Link.Eth.octetBits (Link.ofWire b)).foldl stepBit (bits32 c) := by
  obtain ⟨c', hc', hb'⟩ := fcs_inner_loop 8 (le_refl 8) (c ^^^ UScalar.cast .U32 b) 0#i32 rfl
  refine ⟨c', hc', ?_⟩
  rw [hb', bits32_xor, ← byteMask_zero, foldl_stepBit_byte b 0 (by omega) (bits32 c) (bits32_length c),
    byteMask_eight, xorL_zero_right (foldl_stepBit_length (bits32_length c) _)]
  rfl

/-- `fcs_update_loop0` folds `stepBit` over `bitsOf` of the remaining suffix of `bytes`. -/
theorem fcs_update_loop_spec (n : Nat) (c : U32) (bytes : Slice U8) (i : Usize)
    (hi : i.val + n = bytes.val.length) :
    ∃ c' : U32, ethernet.fcs_update_loop0 c bytes i = ok c' ∧
      bits32 c' = (Link.Eth.bitsOf ((bytes.val.drop i.val).map Link.ofWire)).foldl stepBit (bits32 c) := by
  induction n generalizing c i with
  | zero =>
    have hge : ¬ (i < Slice.len bytes) := by scalar_tac
    refine ⟨c, ?_, ?_⟩
    · unfold ethernet.fcs_update_loop0
      simp [hge]
    · have hd : bytes.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      simp [hd, Link.Eth.bitsOf]
  | succ n ih =>
    have hlt : i < Slice.len bytes := by scalar_tac
    have hidx : i.val < bytes.val.length := by omega
    let b := bytes.val[i.val]'hidx
    have hget : Slice.index_usize bytes i = ok b := by
      simp [Slice.index_usize, Slice.getElem?_Usize_eq, hidx, b]
    obtain ⟨c1, hc1, hb1⟩ := fcs_one_byte c b
    obtain ⟨i1, hi1, hi1v⟩ :=
      Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hi1_eq : i1.val = i.val + 1 := by scalar_tac
    obtain ⟨c', hc', hb'⟩ := ih c1 i1 (by omega)
    refine ⟨c', ?_, ?_⟩
    · unfold ethernet.fcs_update_loop0
      simp only [hlt, ↓reduceIte, hget, lift, bind_ok]
      rw [hc1, bind_ok, hi1, bind_ok, hc']
    · have hdrop : bytes.val.drop i.val = b :: bytes.val.drop i1.val := by
        rw [List.drop_eq_getElem_cons hidx, hi1_eq]
      rw [hdrop, List.map_cons, Link.Eth.bitsOf, List.flatMap_cons, List.foldl_append, ← hb1]
      exact hb'

/-- `ethernet.fcs_update` always succeeds and folds `stepBit` over `bitsOf bytes`. -/
theorem fcs_update_spec (c : U32) (bytes : Slice U8) :
    ∃ c' : U32, ethernet.fcs_update c bytes = ok c' ∧
      bits32 c' = (Link.Eth.bitsOf (bytes.val.map Link.ofWire)).foldl stepBit (bits32 c) := by
  obtain ⟨c', hc', hb'⟩ := fcs_update_loop_spec bytes.val.length c bytes 0#usize (by simp)
  exact ⟨c', hc', by simpa using hb'⟩

/-! ## Little-endian byte output matches `Link.Eth.fcsOctets` -/

private theorem add_eq_or_of_disjoint (a b : Nat) (h : ∀ j, ¬ (a.testBit j = true ∧ b.testBit j = true)) :
    ∀ j, (a + b).testBit j = (a.testBit j || b.testBit j) := by
  intro j
  induction j generalizing a b with
  | zero =>
    simp only [Nat.testBit_zero]
    have h0 := h 0
    simp only [Nat.testBit_zero, decide_eq_true_eq] at h0
    have ha := Nat.mod_two_eq_zero_or_one a
    have hb := Nat.mod_two_eq_zero_or_one b
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb] at h0 ⊢ <;> omega
  | succ j ih =>
    have h0 := h 0
    simp only [Nat.testBit_zero, decide_eq_true_eq] at h0
    have hdiv : (a + b) / 2 = a / 2 + b / 2 := by
      have ha := Nat.mod_two_eq_zero_or_one a
      have hb := Nat.mod_two_eq_zero_or_one b
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> omega
    simp only [Nat.testBit_succ, hdiv]
    have h' : ∀ t, ¬ ((a / 2).testBit t = true ∧ (b / 2).testBit t = true) := by
      intro t
      have := h (t + 1)
      simpa [Nat.testBit_succ] using this
    exact ih (a / 2) (b / 2) h'

private theorem foldl_bits_pow (f : Nat → Bool) (k : Nat) :
    (List.range k).foldl (fun acc i => acc + if f i then 2 ^ i else 0) 0 < 2 ^ k ∧
    ∀ j, ((List.range k).foldl (fun acc i => acc + if f i then 2 ^ i else 0) 0).testBit j =
      if j < k then f j else false := by
  induction k with
  | zero =>
    refine ⟨by simp, fun j => by simp⟩
  | succ k ih =>
    obtain ⟨hbound, hbit⟩ := ih
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set s := (List.range k).foldl (fun acc i => acc + if f i then 2 ^ i else 0) 0
    have hlt : s + (if f k then 2 ^ k else 0) < 2 ^ (k + 1) := by
      rw [Nat.pow_succ]
      split_ifs <;> omega
    refine ⟨hlt, fun j => ?_⟩
    cases hfk : f k with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hbit]
      by_cases hjk : j < k
      · simp [hjk, show j < k + 1 by omega]
      · by_cases hje : j = k
        · subst hje; simp [hfk]
        · simp [hjk, show ¬ (j < k + 1) by omega]
    | true =>
      simp only [↓reduceIte]
      have hdisj : ∀ t, ¬ (s.testBit t = true ∧ (2 ^ k).testBit t = true) := by
        intro t ⟨hs, hp⟩
        rw [Nat.testBit_two_pow, decide_eq_true_eq] at hp
        subst hp
        rw [hbit k] at hs
        simp at hs
      have htb := add_eq_or_of_disjoint s (2 ^ k) hdisj j
      rw [htb, hbit j, Nat.testBit_two_pow]
      by_cases hjk : j < k
      · have hne : k ≠ j := by omega
        simp [hjk, hne, show j < k + 1 by omega]
      · by_cases hje : j = k
        · subst hje; simp [hfk]
        · have hne : k ≠ j := by omega
          simp [hjk, hne, show ¬ (j < k + 1) by omega]

private theorem u32_to_le_bytes_getElem (x : U32) (k : Nat) (hk : k < 4) :
    ((core.num.U32.to_le_bytes x).val[k]'(by simp; omega)).val = (x.val / 256 ^ k) % 256 := by
  have hbe : (core.num.U32.to_be_bytes x).val = Wire.beBytes 4 x.val :=
    CodecMeaning.u32_to_be_bytes x
  have hle : (core.num.U32.to_le_bytes x).val = (Wire.beBytes 4 x.val).reverse := by
    rw [← hbe]
    simp only [core.num.U32.to_le_bytes, core.num.U32.to_be_bytes, Std.Array.from_val,
      BitVec.toBEBytes, List.map_reverse, List.reverse_reverse]
  have hget : ((core.num.U32.to_le_bytes x).val[k]'(by simp; omega)).val =
      (((Wire.beBytes 4 x.val).reverse)[k]'(by simp [Wire.beBytes]; omega)).val := by
    congr 1
    simp [hle]
  rw [hget]
  interval_cases k <;> simp [Wire.beBytes, Wire.byte_val]

/-- `core.num.U32.to_le_bytes` of a `U32` whose `bits32` is `crcBits b` produces `fcsOctets b`. -/
theorem le_bytes_eq_fcsOctets (x : U32) (b : Link.Bytes) (h : bits32 x = Link.Eth.crcBits b) :
    (core.num.U32.to_le_bytes x).val = (Link.Eth.fcsOctets b).map Link.toWire := by
  apply List.ext_getElem
  · simp [Link.Eth.fcsOctets]
  · intro k hk _
    have hk4 : k < 4 := by simp at hk; exact hk
    apply UScalar.eq_of_val_eq
    rw [u32_to_le_bytes_getElem x k hk4]
    simp only [Link.Eth.fcsOctets, List.getElem_map, List.getElem_range, LinkWire.toWire_ofNat,
      byte_val]
    set f := fun i => (Link.Eth.crcBits b).getD (8 * k + i) false
    obtain ⟨hbound, hbit⟩ := foldl_bits_pow f 8
    have hbound256 : (List.range 8).foldl (fun acc i => acc + if f i = true then 2 ^ i else 0) 0 < 256 := hbound
    rw [Nat.mod_eq_of_lt hbound256]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [hbit j]
    have hdiv : ((x.val / 256 ^ k) % 256).testBit j =
        if j < 8 then x.val.testBit (8 * k + j) else false := by
      rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul, Nat.testBit_mod_two_pow,
        ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
      split_ifs with hj8 <;> simp [hj8]
    rw [hdiv]
    split_ifs with hj8
    · have hidx : 8 * k + j < 32 := by omega
      have hbx : (bits32 x).getD (8 * k + j) false = x.val.testBit (8 * k + j) := by
        simp [bits32, List.getD_eq_getElem?_getD, hidx]
      rw [← hbx, h]
    · rfl

private theorem bitsOf_length (l : Link.Bytes) : (Link.Eth.bitsOf l).length = 8 * l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [Link.Eth.bitsOf, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    have hx : (Link.Eth.octetBits x).length = 8 := by simp [Link.Eth.octetBits]
    omega

/-- `ethernet.fcs` computes `Link.Eth.fcsOctets` on every buffer of at least 4 octets. -/
theorem fcs_spec (sl : Slice U8) (h4 : 4 ≤ sl.val.length) :
    ∃ out, ethernet.fcs sl = ok out ∧
      out.val = (Link.Eth.fcsOctets (sl.val.map Link.ofWire)).map Link.toWire := by
  obtain ⟨c1, hc1, hb1⟩ := fcs_update_spec 4294967295#u32 sl
  refine ⟨core.num.U32.to_le_bytes (c1 ^^^ 4294967295#u32), ?_, ?_⟩
  · unfold ethernet.fcs
    simp [hc1, lift]
  · apply le_bytes_eq_fcsOctets
    rw [bits32_xor, bits32_ones, xorL_ones_right (bits32_length c1), hb1, bits32_ones]
    have h32 : 32 ≤ (Link.Eth.bitsOf (sl.val.map Link.ofWire)).length := by
      rw [bitsOf_length, List.length_map]
      omega
    rw [foldl_stepBit_ones _ h32]
    rfl

/-! ## `ethernet.decode_with_fcs` refines `Link.Eth.decodeWithFcs` -/

/-- The `Link.Eth.Error` corresponding to `ethernet.FcsError`. -/
def fcsErrorOf : ethernet.FcsError → Link.Eth.Error
  | .Frame .TooShort => .tooShort
  | .Frame .TooLong => .tooLong
  | .Frame .UndefinedLengthType => .undefinedLengthType
  | .Frame .LengthMismatch => .lengthMismatch
  | .Frame .ReservedVid => .reservedVid
  | .BadFcs => .badFcs

/-- Comparing 4 bytes against `fcsOctets body` is equivalent to `bitsOf fcs = crcBits body`. -/
private theorem bitsOf_fcsOctets (b : Link.Bytes) :
    Link.Eth.bitsOf (Link.Eth.fcsOctets b) = Link.Eth.crcBits b := by
  have hclen : (Link.Eth.crcBits b).length = 32 := by
    simp [Link.Eth.crcBits, polyRem_length]
  have hlen : (Link.Eth.bitsOf (Link.Eth.fcsOctets b)).length = 32 := by
    rw [bitsOf_length]
    simp [Link.Eth.fcsOctets]
  apply List.ext_getElem
  · rw [hlen, hclen]
  · intro idx hi _
    have hi32 : idx < 32 := by rw [hlen] at hi; exact hi
    have hflat : ∀ (l : List UInt8) (t : Nat) (ht : t < 8 * l.length),
        (Link.Eth.bitsOf l)[t]'(by rw [bitsOf_length]; exact ht) =
          (l[t / 8]'(by omega)).toNat.testBit (t % 8) := by
      intro l
      induction l with
      | nil => intro t ht; simp at ht
      | cons a tl ih =>
        intro t ht
        simp only [Link.Eth.bitsOf, List.flatMap_cons]
        by_cases h8 : t < 8
        · rw [List.getElem_append_left (by simp [Link.Eth.octetBits]; exact h8)]
          simp [Link.Eth.octetBits, Nat.div_eq_of_lt h8, Nat.mod_eq_of_lt h8]
        · rw [List.getElem_append_right (by simp [Link.Eth.octetBits]; omega)]
          simp only [List.length_cons] at ht
          have hsub : (a :: tl)[t / 8]'(by simp; omega) =
              tl[(t - 8) / 8]'(by omega) := by
            have hq : t / 8 = (t - 8) / 8 + 1 := by omega
            simp [hq]
          have hm : (t - 8) % 8 = t % 8 := by omega
          rw [hsub, ← hm]
          have hih := ih (t - 8) (by omega)
          simpa [Link.Eth.bitsOf, Link.Eth.octetBits] using hih
    rw [hflat (Link.Eth.fcsOctets b) idx (by simp [Link.Eth.fcsOctets]; exact hi32)]
    simp only [Link.Eth.fcsOctets, List.getElem_map, List.getElem_range]
    set k := idx / 8
    set j := idx % 8
    have hj8 : j < 8 := by omega
    set f := fun i => (Link.Eth.crcBits b).getD (8 * k + i) false
    obtain ⟨hbound, hbit⟩ := foldl_bits_pow f 8
    rw [UInt8.toNat_ofNat_of_lt' hbound, hbit j]
    simp only [hj8, ↓reduceIte, f, show 8 * k + j = idx by omega,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hclen]; exact hi32)]
    rfl

private theorem bitsOf_injective {a b : Link.Bytes} (hl : a.length = b.length)
    (he : Link.Eth.bitsOf a = Link.Eth.bitsOf b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ => simp at hl
  | cons x xs ih =>
    cases b with
    | nil => simp at hl
    | cons y ys =>
      simp only [Link.Eth.bitsOf, List.flatMap_cons] at he
      have hx : Link.Eth.octetBits x = Link.Eth.octetBits y := by
        have htake := congrArg (List.take 8) he
        simpa [Link.Eth.octetBits] using htake
      have hxs : Link.Eth.bitsOf xs = Link.Eth.bitsOf ys := by
        have hdrop := congrArg (List.drop 8) he
        simpa [Link.Eth.bitsOf, Link.Eth.octetBits] using hdrop
      have hxy : x = y := by
        apply UInt8.eq_of_toBitVec_eq
        apply BitVec.eq_of_toNat_eq
        apply Nat.eq_of_testBit_eq
        intro j
        by_cases hj : j < 8
        · have hjx := congrArg (fun l => l[j]?) hx
          simpa [Link.Eth.octetBits, hj] using hjx
        · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.toBitVec.isLt
                (Nat.pow_le_pow_right (by decide) (by omega))),
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le y.toBitVec.isLt
                (Nat.pow_le_pow_right (by decide) (by omega)))]
      rw [hxy, ih (by simpa using hl) hxs]

private def payloadEnd : ethernet.Payload → Nat
  | .Typed _ s => s.end.val
  | .Llc s => s.end.val

/-- Any span returned by `ethernet.payload` ends at most at `n`. -/
private theorem payload_span_le (lt : U16) (tagged : Bool) (n : Usize) (p : ethernet.Payload)
    (hp : ethernet.payload lt tagged n = ok (.Ok p)) :
    payloadEnd p ≤ n.val := by
  unfold ethernet.payload at hp
  by_cases hs : n < 60#usize
  · simp [hs] at hp
  · simp only [hs, ↓reduceIte] at hp
    let first : Usize := if tagged then 18#usize else 14#usize
    have hfirst : (if tagged = true then ok 18#usize else ok 14#usize) = ok first := by
      cases tagged <;> rfl
    rw [hfirst, bind_ok] at hp
    by_cases hl : lt ≤ 1500#u16
    · have hc : (UScalar.cast .Usize lt).val = lt.val :=
        UScalar.cast_val_mod_pow_of_inBounds_eq .Usize lt (by have := lt.hmax; scalar_tac)
      have hbound : first.val ≤ 18 := by cases tagged <;> simp [first]
      obtain ⟨fin, hfin, hfinv⟩ := Library.ok_of_spec
        (Usize.add_spec (x := first) (y := UScalar.cast .Usize lt) (by rw [hc]; scalar_tac))
      simp only [hl, ↓reduceIte, lift, bind_ok, hfin] at hp
      by_cases hb : n < fin
      · simp [hb] at hp
      · simp only [hb, ↓reduceIte] at hp
        by_cases he : fin < n
        · simp only [he, ↓reduceIte] at hp
          split at hp
          · simp only [ok.injEq, core.result.Result.Ok.injEq] at hp
            subst hp; simp only [payloadEnd]; scalar_tac
          · simp at hp
        · simp only [he, ↓reduceIte, ok.injEq, core.result.Result.Ok.injEq] at hp
          subst hp; simp only [payloadEnd]; scalar_tac
    · simp only [hl, ↓reduceIte] at hp
      by_cases hu : lt < 1536#u16
      · simp [hu] at hp
      · simp only [hu, ↓reduceIte, ok.injEq, core.result.Result.Ok.injEq] at hp
        subst hp; exact le_refl _

/-- Any span returned by `ethernet.decode` ends at most at `sl.val.length`. -/
private theorem decode_span_le (sl : Slice U8) (f : ethernet.Frame)
    (hd : ethernet.decode sl = ok (.Ok f)) :
    payloadEnd f.payload ≤ sl.val.length := by
  unfold ethernet.decode at hd
  by_cases hs : sl.val.length < 60
  · simp [show Slice.len sl < 60#usize from hs] at hd
  · by_cases hl : 1996 < sl.val.length
    · simp [show ¬ Slice.len sl < 60#usize from hs, show Slice.len sl > 1996#usize from hl] at hd
    · have hh := LinkEthRead.header_spec sl (by omega)
      simp only [show ¬ Slice.len sl < 60#usize from hs, show ¬ Slice.len sl > 1996#usize from hl,
        ↓reduceIte, hh, bind_ok, Pz.u16_get, core.result.Result.Insts.CoreOpsTry.branch] at hd
      by_cases ht : num16 (LinkEthRead.headerValue sl.val).length_type = 33024#u16
      · simp only [ht, ↓reduceIte] at hd
        let rest := sl.drop 14#usize
        have hrest : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
            sl ⟨14#usize⟩ = ok rest := by
          simp [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
            show 14 ≤ sl.val.length by omega, rest]
        rw [hrest, bind_ok, LinkEthRead.tag_spec rest (by simp [rest]; omega), bind_ok] at hd
        simp only [lift, bind_ok] at hd
        by_cases hr : num16 (LinkEthTag.tagValue rest.val).control &&& 4095#u16 = 4095#u16
        · simp [hr] at hd
        · simp only [hr, ↓reduceIte] at hd
          obtain ⟨p, hp, -⟩ := LinkEthDecode.payload_spec sl.val
            (num16 (LinkEthTag.tagValue rest.val).length_type) true (Slice.len sl) rfl
          rw [hp, bind_ok] at hd
          cases p with
          | Ok pl =>
            simp only [bind_ok, ok.injEq, core.result.Result.Ok.injEq] at hd
            have hpl : f.payload = pl := by rw [← hd]
            rw [hpl]
            simpa using payload_span_le _ true (Slice.len sl) pl hp
          | Err e =>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from] at hd
      · simp only [ht, ↓reduceIte] at hd
        obtain ⟨p, hp, -⟩ := LinkEthDecode.payload_spec sl.val
          (num16 (LinkEthRead.headerValue sl.val).length_type) false (Slice.len sl) rfl
        rw [hp, bind_ok] at hd
        cases p with
        | Ok pl =>
          simp only [bind_ok, ok.injEq, core.result.Result.Ok.injEq] at hd
          have hpl : f.payload = pl := by rw [← hd]
          rw [hpl]
          simpa using payload_span_le _ false (Slice.len sl) pl hp
        | Err e =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at hd

private theorem four_neq_iff (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : U8) :
    ((((a₀ != b₀) || (a₁ != b₁)) || (a₂ != b₂)) || (a₃ != b₃)) = true ↔
      [Link.ofWire a₀, Link.ofWire a₁, Link.ofWire a₂, Link.ofWire a₃] ≠
        [Link.ofWire b₀, Link.ofWire b₁, Link.ofWire b₂, Link.ofWire b₃] := by
  have heq_wire : ∀ a b : U8, (Link.ofWire a = Link.ofWire b) ↔ (a = b) := fun a b =>
    ⟨fun h => by simpa using congrArg Link.toWire h, congrArg Link.ofWire⟩
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, List.cons.injEq, and_true, heq_wire]
  constructor
  · intro h ⟨h0, h1, h2, h3⟩
    rcases h with ((h | h) | h) | h <;> exact h (by assumption)
  · intro h
    by_cases h0 : a₀ = b₀
    · by_cases h1 : a₁ = b₁
      · by_cases h2 : a₂ = b₂
        · by_cases h3 : a₃ = b₃
          · exact absurd ⟨h0, h1, h2, h3⟩ h
          · exact Or.inr h3
        · exact Or.inl (Or.inr h2)
      · exact Or.inl (Or.inl (Or.inr h1))
    · exact Or.inl (Or.inl (Or.inl h0))

/-- `ethernet.decode_with_fcs` refines `Link.Eth.decodeWithFcs` on every slice. -/
theorem decode_with_fcs_refines (sl : Slice U8) :
    ∃ out, ethernet.decode_with_fcs sl = ok out ∧
      (match out with
        | .Ok f => .ok (LinkEthDecode.frameOf sl.val f)
        | .Err e => .error (fcsErrorOf e) : Except Link.Eth.Error Link.Eth.Frame) =
        Link.Eth.decodeWithFcs (sl.val.map Link.ofWire) := by
  unfold ethernet.decode_with_fcs Link.Eth.decodeWithFcs Link.Eth.decodeWithFcsFor
  by_cases hshort : Slice.len sl < 64#usize
  · have hlt : sl.val.length < Link.Eth.minFrameNoFcs + 4 := by
      simp [Link.Eth.minFrameNoFcs]; scalar_tac
    refine ⟨.Err (.Frame .TooShort), by simp [hshort], by simp [hlt, fcsErrorOf]⟩
  · have hge64 : 64 ≤ sl.val.length := by scalar_tac
    have hnotshort : ¬ sl.val.length < Link.Eth.minFrameNoFcs + 4 := by
      simp [Link.Eth.minFrameNoFcs]; omega
    obtain ⟨blen, hblen, hblenv⟩ :=
      Library.ok_of_spec (Usize.sub_spec (x := Slice.len sl) (y := 4#usize) (by scalar_tac))
    have hblen_eq : blen.val = sl.val.length - 4 := by
      have := hblenv; scalar_tac
    by_cases hlong : blen > 1996#usize
    · have hgt : sl.val.length - 4 > Link.Eth.FrameLimit.envelope.withoutFcs := by
        simp [Link.Eth.FrameLimit.withoutFcs]; scalar_tac
      refine ⟨.Err (.Frame .TooLong), ?_, ?_⟩
      · simp only [hshort, ↓reduceIte, hblen, bind_ok, hlong]
      · simp only [List.length_map, List.length_take, hnotshort, ↓reduceIte,
          show min (sl.val.length - 4) sl.val.length = sl.val.length - 4 by omega,
          hgt, true_and, fcsErrorOf]
    · have hle1996 : blen.val ≤ 1996 := by scalar_tac
      have hnotlong : ¬ sl.val.length - 4 > Link.Eth.FrameLimit.envelope.withoutFcs := by
        simp [Link.Eth.FrameLimit.withoutFcs]; omega
      let body : Slice U8 := Slice.from (sl.val.take blen.val) (by
        have hle : (sl.val.take blen.val).length ≤ blen.val := List.length_take_le _ _
        scalar_tac)
      have hbody_idx : core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice U8) sl ⟨blen⟩ = ok body := by
        simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
          show blen ≤ sl.length from by scalar_tac, ↓reduceIte, List.slice, List.drop_zero,
          Nat.sub_zero, body]
      have hbody_val : body.val = sl.val.take (sl.val.length - 4) := by
        simp [body, hblen_eq]
      have hbody_len : body.val.length = sl.val.length - 4 := by
        rw [hbody_val, List.length_take]; omega
      obtain ⟨expected, hexp, hexp_val⟩ := fcs_spec body (by omega)
      have hget0 : Slice.index_usize sl blen = ok (sl.val[blen.val]'(by omega)) := by
        simp [Slice.index_usize, Slice.getElem?_Usize_eq, show blen.val < sl.val.length by omega]
      obtain ⟨b1, hb1, hb1v⟩ :=
        Library.ok_of_spec (Usize.add_spec (x := blen) (y := 1#usize) (by scalar_tac))
      have hget1 : Slice.index_usize sl b1 = ok (sl.val[blen.val + 1]'(by omega)) := by
        simp [Slice.index_usize, Slice.getElem?_Usize_eq, hb1v, show blen.val + 1 < sl.val.length by omega]
      obtain ⟨b2, hb2, hb2v⟩ :=
        Library.ok_of_spec (Usize.add_spec (x := blen) (y := 2#usize) (by scalar_tac))
      have hget2 : Slice.index_usize sl b2 = ok (sl.val[blen.val + 2]'(by omega)) := by
        simp [Slice.index_usize, Slice.getElem?_Usize_eq, hb2v, show blen.val + 2 < sl.val.length by omega]
      obtain ⟨b3, hb3, hb3v⟩ :=
        Library.ok_of_spec (Usize.add_spec (x := blen) (y := 3#usize) (by scalar_tac))
      have hget3 : Slice.index_usize sl b3 = ok (sl.val[blen.val + 3]'(by omega)) := by
        simp [Slice.index_usize, Slice.getElem?_Usize_eq, hb3v, show blen.val + 3 < sl.val.length by omega]
      have he0 : Array.index_usize expected 0#usize = ok (expected.val[0]'(by simp)) := by
        simp [Array.index_usize, Array.getElem?_Usize_eq]
      have he1 : Array.index_usize expected 1#usize = ok (expected.val[1]'(by simp)) := by
        simp [Array.index_usize, Array.getElem?_Usize_eq]
      have he2 : Array.index_usize expected 2#usize = ok (expected.val[2]'(by simp)) := by
        simp [Array.index_usize, Array.getElem?_Usize_eq]
      have he3 : Array.index_usize expected 3#usize = ok (expected.val[3]'(by simp)) := by
        simp [Array.index_usize, Array.getElem?_Usize_eq]
      have hbody_map : (sl.val.map Link.ofWire).take (sl.val.length - 4) = body.val.map Link.ofWire := by
        simp [hbody_val, List.map_take]
      have hfcs_drop : (sl.val.map Link.ofWire).drop (sl.val.length - 4) =
          [Link.ofWire (sl.val[blen.val]'(by omega)),
           Link.ofWire (sl.val[blen.val + 1]'(by omega)),
           Link.ofWire (sl.val[blen.val + 2]'(by omega)),
           Link.ofWire (sl.val[blen.val + 3]'(by omega))] := by
        apply List.ext_getElem
        · simp; omega
        · intro j hj _
          have hj4 : j < 4 := by simp at hj; omega
          interval_cases j <;> simp [hblen_eq]
      have hexp_list : Link.Eth.fcsOctets (body.val.map Link.ofWire) =
          [Link.ofWire (expected.val[0]'(by simp)),
           Link.ofWire (expected.val[1]'(by simp)),
           Link.ofWire (expected.val[2]'(by simp)),
           Link.ofWire (expected.val[3]'(by simp))] := by
        have hlen4 : (Link.Eth.fcsOctets (body.val.map Link.ofWire)).length = 4 := by
          simp [Link.Eth.fcsOctets]
        apply List.ext_getElem
        · simp [hlen4]
        · intro j hj _
          have hj4 : j < 4 := by omega
          have hej : expected.val[j]'(by simp; omega) =
              Link.toWire ((Link.Eth.fcsOctets (body.val.map Link.ofWire))[j]'(by omega)) := by
            simp [hexp_val]
          interval_cases j <;> simp [hej]
      have hmatch_iff :
          ((((sl.val[blen.val]'(by omega) != expected.val[0]'(by simp)) ||
            (sl.val[blen.val + 1]'(by omega) != expected.val[1]'(by simp))) ||
            (sl.val[blen.val + 2]'(by omega) != expected.val[2]'(by simp))) ||
            (sl.val[blen.val + 3]'(by omega) != expected.val[3]'(by simp))) = true ↔
          Link.Eth.bitsOf ((sl.val.map Link.ofWire).drop (sl.val.length - 4)) ≠
            Link.Eth.crcBits ((sl.val.map Link.ofWire).take (sl.val.length - 4)) := by
        rw [hbody_map, ← bitsOf_fcsOctets (body.val.map Link.ofWire)]
        have hbits_iff :
            Link.Eth.bitsOf ((sl.val.map Link.ofWire).drop (sl.val.length - 4)) =
              Link.Eth.bitsOf (Link.Eth.fcsOctets (body.val.map Link.ofWire)) ↔
            (sl.val.map Link.ofWire).drop (sl.val.length - 4) =
              Link.Eth.fcsOctets (body.val.map Link.ofWire) :=
          ⟨bitsOf_injective (by simp [Link.Eth.fcsOctets]; omega), congrArg Link.Eth.bitsOf⟩
        rw [ne_eq, hbits_iff, hfcs_drop, hexp_list]
        exact four_neq_iff _ _ _ _ _ _ _ _
      by_cases hbad :
          ((((sl.val[blen.val]'(by omega) != expected.val[0]'(by simp)) ||
            (sl.val[blen.val + 1]'(by omega) != expected.val[1]'(by simp))) ||
            (sl.val[blen.val + 2]'(by omega) != expected.val[2]'(by simp))) ||
            (sl.val[blen.val + 3]'(by omega) != expected.val[3]'(by simp))) = true
      · have hbad' := hmatch_iff.mp hbad
        refine ⟨.Err .BadFcs, ?_, ?_⟩
        · simp only [hshort, ↓reduceIte, hblen, bind_ok, hlong, hbody_idx, hexp,
            hget0, he0, hb1, hget1, he1, hb2, hget2, he2, hb3, hget3, he3, hbad]
        · simp only [List.length_map, List.length_take, hnotshort, ↓reduceIte,
            show min (sl.val.length - 4) sl.val.length = sl.val.length - 4 by omega,
            hnotlong, true_and]
          split_ifs with hc
          · rfl
          · exact absurd hbad' hc
      · have hgood' : Link.Eth.bitsOf ((sl.val.map Link.ofWire).drop (sl.val.length - 4)) =
            Link.Eth.crcBits ((sl.val.map Link.ofWire).take (sl.val.length - 4)) := by
          by_contra hne
          exact hbad (hmatch_iff.mpr hne)
        obtain ⟨dec, hdec, hdec_ref⟩ := LinkEthDecode.decode_refines body
        cases dec with
        | Ok f =>
          refine ⟨.Ok f, ?_, ?_⟩
          · simp only [hshort, ↓reduceIte, hblen, hlong, hbody_idx, hexp, hget0, he0, hb1, hget1,
              he1, hb2, hget2, he2, hb3, hget3, he3, bind_ok, hbad, Bool.false_eq_true, hdec]
          · simp only [List.length_map, List.length_take, hnotshort, ↓reduceIte,
              show min (sl.val.length - 4) sl.val.length = sl.val.length - 4 by omega,
              hnotlong, true_and, hgood', ne_eq, not_true_eq_false]
            rw [hbody_map]
            change _ = Link.Eth.decode (body.val.map Link.ofWire)
            rw [← hdec_ref]
            have hbounds := decode_span_le body f hdec
            have hspan : ∀ s : fictionet_codec.parse.Span,
                s.end.val ≤ body.val.length →
                (sl.val.drop s.start.val).take (s.end.val - s.start.val) =
                  (body.val.drop s.start.val).take (s.end.val - s.start.val) := by
              intro s hse
              rw [hbody_val, List.drop_take, List.take_take]
              congr 1; omega
            rcases f with ⟨dst, src, tag, pl⟩
            cases pl with
            | Typed k s =>
              simp only [LinkEthDecode.resultOf, LinkEthDecode.frameOf, LinkEthDecode.payloadOf,
                LinkEthDecode.span, Except.ok.injEq, Link.Eth.Frame.mk.injEq, true_and,
                Link.Eth.Payload.typed.injEq]
              rw [hspan s hbounds]
            | Llc s =>
              simp only [LinkEthDecode.resultOf, LinkEthDecode.frameOf, LinkEthDecode.payloadOf,
                LinkEthDecode.span, Except.ok.injEq, Link.Eth.Frame.mk.injEq, true_and,
                Link.Eth.Payload.llc.injEq]
              rw [hspan s hbounds]
        | Err e =>
          refine ⟨.Err (.Frame e), ?_, ?_⟩
          · simp only [hshort, ↓reduceIte, hblen, hlong, hbody_idx, hexp, hget0, he0, hb1, hget1,
              he1, hb2, hget2, he2, hb3, hget3, he3, bind_ok, hbad, Bool.false_eq_true, hdec]
          · simp only [List.length_map, List.length_take, hnotshort, ↓reduceIte,
              show min (sl.val.length - 4) sl.val.length = sl.val.length - 4 by omega,
              hnotlong, true_and, hgood', ne_eq, not_true_eq_false]
            rw [hbody_map]
            change _ = Link.Eth.decode (body.val.map Link.ofWire)
            rw [← hdec_ref]
            cases e <;> rfl

/-! ## `ethernet.encode_with_fcs` refines `Link.Eth.EncodesWithFcs` -/

/-- `FcsFrameEmitter` wraps `Seq FrameEmitter (PutArray 4)`. -/
def fcsFrameEmitter := ethernet.FcsFrameEmitter.Insts.Fictionet_codecEmitEmit

theorem fcs_emitter_writes (e : ethernet.FcsFrameEmitter) (W : Bytes)
    (hw : Writes (parse.Seq.Insts.Fictionet_codecEmitEmit frameEmitter
      (emit.PutArray.Insts.Fictionet_codecEmitEmit 4#usize)) e W) :
    Writes fcsFrameEmitter e W := by
  apply writes_of_step
    (fun e W => Writes (parse.Seq.Insts.Fictionet_codecEmitEmit frameEmitter
      (emit.PutArray.Insts.Fictionet_codecEmitEmit 4#usize)) e W) _ hw
  intro e W hw out
  obtain ⟨n, done, e', out', he, hn, ho, hd, hw'⟩ := Writes.step hw out
  dsimp only [frameEmitter] at he
  exact ⟨n, done, e', out', by
    simp only [fcsFrameEmitter, ethernet.FcsFrameEmitter.Insts.Fictionet_codecEmitEmit.emit]
    erw [he, bind_ok]
    rfl,
    hn, ho, hd, hw'⟩

/-- `encode_with_fcs` emits `canonical r ++ fcsOctets (canonical r)` for every valid request
and `none` for every invalid request. -/
theorem encode_with_fcs_refines (r : ethernet.Request) :
    ∃ out, ethernet.encode_with_fcs r = ok out ∧
      match out with
      | none => ¬ ∃ b, Link.Eth.Encodes (LinkEthEncode.requestOf r) b
      | some e => LinkEthEncode.Valid r ∧
          Writes fcsFrameEmitter e
            ((LinkEthEncode.canonical r ++ Link.Eth.fcsOctets (LinkEthEncode.canonical r)).map Link.toWire) := by
  have hp := LinkEthEncode.prepare_refines r
  by_cases hv : LinkEthEncode.Valid r
  · simp only [hv, ↓reduceIte] at hp
    let m := LinkEthEncode.metadata r
    have hbound : m.padding.val ≤ 46 := by
      simp only [m, LinkEthEncode.metadata, UScalar.ofNatCore_val_eq]
      have hw : 14 ≤ LinkEthEncode.width r := by cases h : r.tag <;> simp [LinkEthEncode.width, h]
      omega
    let pad := Slice.from (List.replicate m.padding.val 0#u8) (by
      have hm : 46 ≤ Usize.max := by scalar_tac
      simp; omega)
    have hpad : core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) ethernet.PAD ⟨m.padding⟩ = ok pad := by
      simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
        core.slice.index.SliceIndexRangeToUsizeSlice.index, ethernet.PAD, Array.to_slice,
        Array.repeat_val, Slice.from_val, show (46#usize).val = 46 from by scalar_tac]
      simp only [show m.padding ≤ (Slice.from (List.replicate 46 0#u8) (by scalar_tac)).length from by simpa,
        ↓reduceIte, List.slice, List.drop_zero, Nat.sub_zero, List.take_replicate,
        Nat.min_eq_left hbound, pad]
    obtain ⟨first, hfirst⟩ : ∃ first,
        emit.PutArray.new (ethernet.Header.toBytes m.header) = ok first := ⟨_, rfl⟩
    have hwfirst := putArray_writes _ first hfirst
    rw [ethernet.Header.toBytes_val, LinkEthRead.bytes_eq] at hwfirst
    let data : emit.PutBytes := ⟨r.data⟩
    let padding : emit.PutBytes := ⟨pad⟩
    let tail : PutData := ⟨data, padding, false, false, false⟩
    have htail : parse.Seq.new data padding = ok tail := rfl
    have hwdata := putBytes_writes r.data data rfl
    have hwpad := putBytes_writes pad padding rfl
    have hwtail := seq_writes _ _ hwdata hwpad tail htail
    obtain ⟨crc0, hcrc0, hbcrc0⟩ := fcs_update_spec 4294967295#u32
      (Array.to_slice (ethernet.Header.toBytes m.header))
    have hcanon_eq : (LinkEthEncode.canonical r).map Link.toWire = LinkEthEncode.encodingBytes r m :=
      (LinkEthEncode.encoding_canonical r hv).symm
    have hcanon_len : 60 ≤ (LinkEthEncode.canonical r).length := by
      have henc := LinkEthEncode.canonical_encodes r hv
      obtain ⟨_, _, _, _, _, _, padB, hpadOk, hbeq⟩ := henc
      rw [hbeq]
      have hhdr : (Link.Eth.header (LinkEthEncode.requestOf r)).length =
          if (LinkEthEncode.requestOf r).tag.isSome then 18 else 14 := by
        cases ht : r.tag <;> simp [LinkEthEncode.requestOf, Link.Eth.header, Link.u16, Link.Eth.tciBytes, ht]
      unfold Link.Eth.padLengthOk Link.Eth.minFrameNoFcs at hpadOk
      simp only [List.length_append, hhdr]
      cases htag : (LinkEthEncode.requestOf r).tag.isSome <;> simp only [htag] at hpadOk ⊢ <;> omega
    cases ht : m.tag with
    | none =>
      obtain ⟨crc1, hcrc1, hbcrc1⟩ := fcs_update_spec crc0 r.data
      obtain ⟨crc2, hcrc2, hbcrc2⟩ := fcs_update_spec crc1 pad
      let fcsArr := core.num.U32.to_le_bytes (crc2 ^^^ 4294967295#u32)
      obtain ⟨pa, hpa⟩ : ∃ pa, emit.PutArray.new fcsArr = ok pa := ⟨_, rfl⟩
      have hwpa := putArray_writes fcsArr pa hpa
      let all : PutPlain := ⟨first, tail, false, false, false⟩
      let s2 : ethernet.FcsFrameEmitter := ⟨.Plain all, pa, false, false, false⟩
      have hfcs_val : fcsArr.val = (Link.Eth.fcsOctets (LinkEthEncode.canonical r)).map Link.toWire := by
        apply le_bytes_eq_fcsOctets
        rw [bits32_xor, bits32_ones, xorL_ones_right (bits32_length crc2),
          hbcrc2, hbcrc1, hbcrc0, bits32_ones]
        simp only [← List.foldl_append, Array.val_to_slice, ethernet.Header.toBytes_val,
          LinkEthRead.bytes_eq]
        have hcat :
            Link.Eth.bitsOf ((LinkEthRead.headerBytes m.header).map Link.ofWire) ++
              Link.Eth.bitsOf (r.data.val.map Link.ofWire) ++
              Link.Eth.bitsOf (pad.val.map Link.ofWire) =
            Link.Eth.bitsOf (LinkEthEncode.canonical r) := by
          have h1 : (LinkEthRead.headerBytes m.header ++ r.data.val ++ pad.val).map Link.ofWire =
              LinkEthEncode.canonical r := by
            have := congrArg (List.map Link.ofWire) hcanon_eq
            simpa [LinkEthEncode.encodingBytes, ht, pad, List.map_map, Function.comp_def,
              List.append_assoc] using this.symm
          rw [← h1]
          simp [Link.Eth.bitsOf, List.map_append, List.flatMap_append]
        rw [hcat]
        have h32 : 32 ≤ (Link.Eth.bitsOf (LinkEthEncode.canonical r)).length := by
          rw [bitsOf_length]; omega
        rw [foldl_stepBit_ones _ h32]
        rfl
      refine ⟨some s2, ?_, hv, fcs_emitter_writes _ _ ?_⟩
      · unfold ethernet.encode_with_fcs
        simp only [hp, bind_ok, ethernet.Header.pz_write_eq, lift]
        rw [hcrc0, bind_ok, hpad, bind_ok,
          show emit.PutBytes.new r.data = ok data from rfl, bind_ok,
          show emit.PutBytes.new pad = ok padding from rfl, bind_ok,
          htail, bind_ok, hfirst, bind_ok, ht]
        dsimp only
        rw [show parse.Seq.new first tail = ok all from rfl, bind_ok,
          hcrc1, bind_ok, hcrc2, bind_ok, hpa, bind_ok]
        simp [parse.Seq.new, s2]
      · have hwframe : Writes frameEmitter (.Plain all) ((LinkEthEncode.canonical r).map Link.toWire) := by
          rw [hcanon_eq]
          apply emitter_spec
          have hw := seq_writes _ _ hwfirst hwtail all rfl
          simpa [EmitterBytes, LinkEthEncode.encodingBytes, ht, pad, plainEmitter, dataEmitter] using hw
        rw [List.map_append, ← hfcs_val]
        exact seq_writes _ _ hwframe hwpa s2 rfl
    | some extra =>
      obtain ⟨crc1, hcrc1, hbcrc1⟩ := fcs_update_spec crc0
        (Array.to_slice (ethernet.Tag.toBytes extra))
      obtain ⟨crc2, hcrc2, hbcrc2⟩ := fcs_update_spec crc1 r.data
      obtain ⟨crc3, hcrc3, hbcrc3⟩ := fcs_update_spec crc2 pad
      let fcsArr := core.num.U32.to_le_bytes (crc3 ^^^ 4294967295#u32)
      obtain ⟨pa, hpa⟩ : ∃ pa, emit.PutArray.new fcsArr = ok pa := ⟨_, rfl⟩
      have hwpa := putArray_writes fcsArr pa hpa
      obtain ⟨second, hsecond⟩ : ∃ second,
          emit.PutArray.new (ethernet.Tag.toBytes extra) = ok second := ⟨_, rfl⟩
      have hwsecond := putArray_writes _ second hsecond
      rw [ethernet.Tag.toBytes_val, LinkEthTag.bytes_eq] at hwsecond
      let tagged : parse.Seq PutTag PutData := ⟨second, tail, false, false, false⟩
      let all : PutTagged := ⟨first, tagged, false, false, false⟩
      let s4 : ethernet.FcsFrameEmitter := ⟨.Tagged all, pa, false, false, false⟩
      have hfcs_val : fcsArr.val = (Link.Eth.fcsOctets (LinkEthEncode.canonical r)).map Link.toWire := by
        apply le_bytes_eq_fcsOctets
        rw [bits32_xor, bits32_ones, xorL_ones_right (bits32_length crc3),
          hbcrc3, hbcrc2, hbcrc1, hbcrc0, bits32_ones]
        simp only [← List.foldl_append, Array.val_to_slice, ethernet.Header.toBytes_val,
          LinkEthRead.bytes_eq, ethernet.Tag.toBytes_val, LinkEthTag.bytes_eq]
        have hcat :
            Link.Eth.bitsOf ((LinkEthRead.headerBytes m.header).map Link.ofWire) ++
              Link.Eth.bitsOf ((LinkEthTag.tagBytes extra).map Link.ofWire) ++
              Link.Eth.bitsOf (r.data.val.map Link.ofWire) ++
              Link.Eth.bitsOf (pad.val.map Link.ofWire) =
            Link.Eth.bitsOf (LinkEthEncode.canonical r) := by
          have h1 : (LinkEthRead.headerBytes m.header ++ LinkEthTag.tagBytes extra ++
              r.data.val ++ pad.val).map Link.ofWire = LinkEthEncode.canonical r := by
            have := congrArg (List.map Link.ofWire) hcanon_eq
            simpa [LinkEthEncode.encodingBytes, ht, pad, List.map_map, Function.comp_def,
              List.append_assoc] using this.symm
          rw [← h1]
          simp [Link.Eth.bitsOf, List.map_append, List.flatMap_append]
        rw [hcat]
        have h32 : 32 ≤ (Link.Eth.bitsOf (LinkEthEncode.canonical r)).length := by
          rw [bitsOf_length]; omega
        rw [foldl_stepBit_ones _ h32]
        rfl
      refine ⟨some s4, ?_, hv, fcs_emitter_writes _ _ ?_⟩
      · unfold ethernet.encode_with_fcs
        simp only [hp, bind_ok, ethernet.Header.pz_write_eq, lift]
        rw [hcrc0, bind_ok, hpad, bind_ok,
          show emit.PutBytes.new r.data = ok data from rfl, bind_ok,
          show emit.PutBytes.new pad = ok padding from rfl, bind_ok,
          htail, bind_ok, hfirst, bind_ok, ht]
        dsimp only
        rw [ethernet.Tag.pz_write_eq, bind_ok,
          hcrc1, bind_ok, hsecond, bind_ok,
          show parse.Seq.new second tail = ok tagged from rfl, bind_ok,
          show parse.Seq.new first tagged = ok all from rfl, bind_ok,
          hcrc2, bind_ok, hcrc3, bind_ok, hpa, bind_ok]
        simp [parse.Seq.new, s4]
      · have hwframe : Writes frameEmitter (.Tagged all) ((LinkEthEncode.canonical r).map Link.toWire) := by
          rw [hcanon_eq]
          apply emitter_spec
          have hw := seq_writes _ _ hwfirst (seq_writes _ _ hwsecond hwtail tagged rfl) all rfl
          simpa [EmitterBytes, LinkEthEncode.encodingBytes, ht, pad, taggedEmitter, dataEmitter] using hw
        rw [List.map_append, ← hfcs_val]
        exact seq_writes _ _ hwframe hwpa s4 rfl
  · simp only [hv, ↓reduceIte] at hp
    refine ⟨none, by simp [ethernet.encode_with_fcs, hp], ?_⟩
    obtain ⟨out, he, hre⟩ := LinkEthEncode.encode_refines r
    have hnone : out = none := by
      simp [ethernet.encode, hp] at he
      exact he.symm
    subst hnone
    exact hre

#print axioms fcs_spec
#print axioms decode_with_fcs_refines
#print axioms encode_with_fcs_refines

end LinkEthFcs
