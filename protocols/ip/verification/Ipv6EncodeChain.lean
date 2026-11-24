import Ipv6EncodeDefs
import Ipv6EncodeWords
import Ipv6EncodeTail

/-! # The chain and tail checks of `ipv6::encode`, against `rfc/ip`

`ipv6::encode` runs five checks over the chain it writes: `upper_size_for`
and `chain_complete_for` (the sizes of the headers through the upper-layer
header, for the node the `Recognizes` instance is), `fragment_follows` (whether
a Fragment header lies in the chain), and `ah_valid` and `esp_valid` (whether
the octets after the chain are an Authentication Header or ESP the sender may
write). Each is proved equal to the `rfc/ip` definition it reads:
`upperHeaderSize`, `chainComplete`, `chainHasFragment`, `AhEncodes` and
`EspEncodes`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip
open Ipv6EncodeDefs
open Ipv6Walk
open Ipv6EncodeWords
open Ipv6EncodeTail

set_option autoImplicit false

namespace Ipv6EncodeChain

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

/-! ## The Fragment header in the chain -/

theorem chf_fragment (l : Bytes) : chainHasFragment 44 l = true := by
  rw [chainHasFragment]
  simp [nhFragment]

theorem chf_short (nh : Nat) (l : Bytes) (h44 : nh ≠ 44)
    (hx : nh = 0 ∨ nh = 43 ∨ nh = 60 ∨ nh = 51) (hl : l.length < 2) :
    chainHasFragment nh l = false := by
  rw [chainHasFragment]
  simp only [nhFragment, nhHopByHop, nhRouting, nhDestination, nhAuth]
  have : nh = 0 ∨ nh = 43 ∨ nh = 60 ∨ nh = 51 := hx
  simp [h44, this, hl]

theorem chf_other (nh : Nat) (l : Bytes) (h44 : nh ≠ 44)
    (hx : ¬ (nh = 0 ∨ nh = 43 ∨ nh = 60 ∨ nh = 51)) :
    chainHasFragment nh l = false := by
  rw [chainHasFragment]
  simp only [nhFragment, nhHopByHop, nhRouting, nhDestination, nhAuth]
  have : ¬ (nh = 0 ∨ nh = 43 ∨ nh = 60 ∨ nh = 51) := hx
  simp [h44, this]

theorem chf_ext (nh : Nat) (l : Bytes) (h44 : nh ≠ 44)
    (hx : nh = 0 ∨ nh = 43 ∨ nh = 60 ∨ nh = 51) (hl : ¬ l.length < 2) :
    chainHasFragment nh l = (if extSize nh (byteAt l 1) ≤ l.length then
      chainHasFragment (byteAt l 0) (l.drop (extSize nh (byteAt l 1))) else false) := by
  rw [chainHasFragment]
  simp only [nhFragment, nhHopByHop, nhRouting, nhDestination, nhAuth]
  have : nh = 0 ∨ nh = 43 ∨ nh = 60 ∨ nh = 51 := hx
  simp [h44, this, hl]

theorem fragment_loop_spec (p : Slice U8) (e : Usize) (he : e.val ≤ p.length) :
    ∀ n (next : U8) (at' : Usize), e.val - at'.val ≤ n → at'.val ≤ e.val →
      ipv6.fragment_follows_loop p e next at' ⦃ b =>
        b = chainHasFragment next.val (Ipv6Walk.seg (wire p.val) at'.val e.val) ⦄ := by
  have hb : (wire p.val).length = p.length := by simp [Slice.length]
  intro n
  induction n with
  | zero =>
    intro next at' hn hle
    rw [ipv6.fragment_follows_loop, Ipv6Walk.k_frag]
    have hsl : (Ipv6Walk.seg (wire p.val) at'.val e.val).length < 2 := by
      rw [Ipv6Walk.seg_length _ _ _ (by rw [hb]; exact he)]
      omega
    split
    · rename_i h
      have : next.val = 44 := by rw [h]; rfl
      rw [this, chf_fragment, WP.spec_ok]
    · rename_i n44
      have n44' : next.val ≠ 44 := fun e' => n44 (UScalar.eq_of_val_eq (by rw [e']; rfl))
      rw [Ipv6Walk.k_hbh, Ipv6Walk.k_routing, Ipv6Walk.k_dest, Ipv6Walk.k_ah]
      split
      · rename_i hc
        have hx : next.val = 0 ∨ next.val = 43 ∨ next.val = 60 ∨ next.val = 51 := by
          simpa [Ipv6Walk.u8_eq_iff, Ipv6Walk.lit, or_assoc] using hc
        step as ⟨i, hi⟩
        have hi2 : i.val < 2 := by omega
        have : i < 2#usize := by scalar_tac
        simp only [this, ↓reduceIte, WP.spec_ok]
        rw [chf_short _ _ n44' hx hsl]
      · rename_i hc
        have hx : ¬ (next.val = 0 ∨ next.val = 43 ∨ next.val = 60 ∨ next.val = 51) := by
          simpa [Ipv6Walk.u8_eq_iff, Ipv6Walk.lit, or_assoc] using hc
        simp only [WP.spec_ok]
        rw [chf_other _ _ n44' hx]
  | succ n ih =>
    intro next at' hn hle
    rw [ipv6.fragment_follows_loop, Ipv6Walk.k_frag]
    have sl := Ipv6Walk.seg_length (wire p.val) at'.val e.val (by rw [hb]; exact he)
    split
    · rename_i h
      have : next.val = 44 := by rw [h]; rfl
      rw [this, chf_fragment, WP.spec_ok]
    · rename_i n44
      have n44' : next.val ≠ 44 := fun e' => n44 (UScalar.eq_of_val_eq (by rw [e']; rfl))
      rw [Ipv6Walk.k_hbh, Ipv6Walk.k_routing, Ipv6Walk.k_dest, Ipv6Walk.k_ah]
      split
      · rename_i hc
        have hx : next.val = 0 ∨ next.val = 43 ∨ next.val = 60 ∨ next.val = 51 := by
          simpa [Ipv6Walk.u8_eq_iff, Ipv6Walk.lit, or_assoc] using hc
        step as ⟨i, hi⟩
        split
        · rename_i hs
          have hl2 : (Ipv6Walk.seg (wire p.val) at'.val e.val).length < 2 := by
            rw [sl]
            have : i.val < 2 := by scalar_tac
            omega
          simp only [WP.spec_ok]
          rw [chf_short _ _ n44' hx hl2]
        · rename_i hs
          have hl2 : ¬ (Ipv6Walk.seg (wire p.val) at'.val e.val).length < 2 := by
            rw [sl]
            have : ¬ i.val < 2 := by scalar_tac
            omega
          rw [chf_ext _ _ n44' hx hl2]
          step as ⟨i1, hi1⟩
          step with Ipv6Walk.idx_spec p i1 (by scalar_tac) as ⟨l1, hl1⟩
          step with Ipv6Walk.extsize_spec next l1 as ⟨sz, hsz⟩
          have h1lt : at'.val + 1 < e.val := by
            rw [sl] at hl2
            omega
          have h0lt : at'.val + 0 < e.val := by omega
          have b1 : byteAt (Ipv6Walk.seg (wire p.val) at'.val e.val) 1 = l1.val := by
            rw [Ipv6Walk.byteAt_seg _ _ _ _ (by rw [hb]; exact he), hl1, hi1]
            simp [h1lt]
          have b0 : byteAt (Ipv6Walk.seg (wire p.val) at'.val e.val) 0 =
              byteAt (wire p.val) at'.val := by
            rw [Ipv6Walk.byteAt_seg _ _ _ _ (by rw [hb]; exact he), ite_yes _ _ h0lt, Nat.add_zero]
          split
          · rename_i hgt
            have hgt' : e.val - at'.val < sz.val := by scalar_tac
            have hnot : ¬ sz.val ≤ (Ipv6Walk.seg (wire p.val) at'.val e.val).length := by
              rw [sl]
              omega
            rw [WP.spec_ok, b1, ← hsz]
            simp [hnot]
          · rename_i hle'
            have fit : sz.val ≤ (Ipv6Walk.seg (wire p.val) at'.val e.val).length := by
              rw [sl]
              have : sz.val ≤ e.val - at'.val := by scalar_tac
              exact this
            rw [b1, ← hsz, b0, Ipv6Walk.seg_drop]
            simp only [fit, ↓reduceIte]
            step with Ipv6Walk.idx_spec p at' (by omega) as ⟨n1, hn1⟩
            step as ⟨a1, ha1⟩
            have pos : 0 < sz.val := by
              rw [hsz]
              exact extSize_pos _ _
            have key : chainHasFragment n1.val (Ipv6Walk.seg (wire p.val) a1.val e.val) =
                chainHasFragment (byteAt (wire p.val) at'.val)
                  (Ipv6Walk.seg (wire p.val) (at'.val + sz.val) e.val) := by
              rw [hn1, ha1]
            exact WP.spec_mono (ih n1 a1 (by omega) (by omega)) (fun b hb' => hb'.trans key)
      · rename_i hc
        have hx : ¬ (next.val = 0 ∨ next.val = 43 ∨ next.val = 60 ∨ next.val = 51) := by
          simpa [Ipv6Walk.u8_eq_iff, Ipv6Walk.lit, or_assoc] using hc
        simp only [WP.spec_ok]
        rw [chf_other _ _ n44' hx]

theorem fragment_follows_spec (p : Slice U8) (next : U8) (at' e : Usize)
    (hae : at'.val ≤ e.val) (he : e.val ≤ p.length) :
    ipv6.fragment_follows p next at' e ⦃ b =>
      b = chainHasFragment next.val (Ipv6Walk.seg (wire p.val) at'.val e.val) ⦄ := by
  unfold ipv6.fragment_follows
  exact fragment_loop_spec p e he (e.val - at'.val) next at' le_rfl hae

#print axioms fragment_follows_spec

theorem ah_valid_spec (p : Slice U8) (at' : Usize) (h : at'.val ≤ p.length) :
    ipv6.ah_valid p at' ⦃ b =>
      (b = true ↔ ∃ a, AhEncodes true a ((wire p.val).drop at'.val)) ⦄ := by
  apply WP.spec_mono (ah_core p at' h)
  intro b hb
  rw [ah_iff]
  exact hb

#print axioms ah_valid_spec

theorem esp_valid_spec (p : Slice U8) (at' : Usize) (h : at'.val ≤ p.length) :
    ipv6.esp_valid p at' ⦃ b =>
      (b = true ↔ ∃ s, EspEncodes s ((wire p.val).drop at'.val)) ⦄ := by
  apply WP.spec_mono (esp_core p at' h)
  intro b hb
  rw [esp_iff]
  exact hb

#print axioms esp_valid_spec

/-! ## Upper-layer header sizes, for the node `cfg` -/

theorem at_least_spec (v : U64) (k : Usize) :
    ipv6.at_least v k ⦃ r => r.val = max v.val k.val ⦄ := by
  have hc := cast_usize_u64 k
  unfold ipv6.at_least
  simp only [lift, bind_ok]
  split
  · rename_i hg
    rw [WP.spec_ok]
    have h1 : k.val < v.val := by scalar_tac
    rw [Nat.max_def]
    split <;> omega
  · rename_i hg
    rw [WP.spec_ok, hc]
    have h1 : v.val ≤ k.val := by scalar_tac
    rw [Nat.max_def]
    split <;> omega

/-! ### `upperHeaderSize` unfolded for each Next Header value -/

theorem uhs_six (cfg : Ipv6Config) (nh : Nat) (b : Bytes) (h : nh = 6) :
    upperHeaderSize cfg nh b = max 20 (4 * (byteAt b 12 / 16)) := by
  rw [upperHeaderSize, ite_yes _ _ h]

theorem uhs_17_50 (cfg : Ipv6Config) (nh : Nat) (b : Bytes) (h : nh = 17 ∨ nh = 50) :
    upperHeaderSize cfg nh b = 8 := by
  rw [upperHeaderSize, ite_no _ _ (show ¬ nh = 6 by omega), ite_yes _ _ h]

theorem uhs_58 (cfg : Ipv6Config) (nh : Nat) (b : Bytes) (h : nh = 58) :
    upperHeaderSize cfg nh b = (if byteAt b 0 = 1 ∨ byteAt b 0 = 2 ∨ byteAt b 0 = 3 ∨
      byteAt b 0 = 4 ∨ byteAt b 0 = 128 ∨ byteAt b 0 = 129 then 8 else max 4 (cfg.upperHeaderLen nh)) := by
  rw [upperHeaderSize, ite_no _ _ (show ¬ nh = 6 by omega),
    ite_no _ _ (show ¬ (nh = 17 ∨ nh = 50) by omega), ite_yes _ _ h]

theorem uhs_4 (cfg : Ipv6Config) (nh : Nat) (b : Bytes) (h : nh = 4) :
    upperHeaderSize cfg nh b = max 20 (4 * (byteAt b 0 % 16)) := by
  rw [upperHeaderSize, ite_no _ _ (show ¬ nh = 6 by omega),
    ite_no _ _ (show ¬ (nh = 17 ∨ nh = 50) by omega), ite_no _ _ (show ¬ nh = 58 by omega), ite_yes _ _ h]

theorem uhs_41 (cfg : Ipv6Config) (nh : Nat) (b : Bytes) (h : nh = 41) :
    upperHeaderSize cfg nh b = 40 := by
  rw [upperHeaderSize, ite_no _ _ (show ¬ nh = 6 by omega),
    ite_no _ _ (show ¬ (nh = 17 ∨ nh = 50) by omega), ite_no _ _ (show ¬ nh = 58 by omega),
    ite_no _ _ (show ¬ nh = 4 by omega), ite_yes _ _ h]

theorem uhs_other (cfg : Ipv6Config) (nh : Nat) (b : Bytes) (h6 : nh ≠ 6) (h17 : nh ≠ 17)
    (h50 : nh ≠ 50) (h58 : nh ≠ 58) (h4 : nh ≠ 4) (h41 : nh ≠ 41) :
    upperHeaderSize cfg nh b = max 1 (cfg.upperHeaderLen nh) := by
  rw [upperHeaderSize, ite_no _ _ h6, ite_no _ _ (show ¬ (nh = 17 ∨ nh = 50) by omega), ite_no _ _ h58,
    ite_no _ _ h4, ite_no _ _ h41]

theorem upper_size_for_spec {R : Type} (inst : ipv6.Recognizes R) (cfg : Ipv6Config)
    (hrep : Represents inst cfg) (p : Slice U8) (next : U8) (at' e : Usize)
    (hae : at'.val ≤ e.val) (he : e.val ≤ p.length) :
    ipv6.upper_size_for inst p next at' e ⦃ u =>
      u.val = min (upperHeaderSize cfg next.val (Ipv6Walk.seg (wire p.val) at'.val e.val)) (2 ^ 64 - 1) ⦄ := by
  have hb : (wire p.val).length = p.length := by simp [Slice.length]
  have b0 := Ipv6Walk.byteAt_lt (Ipv6Walk.seg (wire p.val) at'.val e.val) 0
  have b12 := Ipv6Walk.byteAt_lt (Ipv6Walk.seg (wire p.val) at'.val e.val) 12
  have e8 : (8#u64 : U64).val = 8 := rfl
  have e20 : (20#u64 : U64).val = 20 := rfl
  have e40 : (40#u64 : U64).val = 40 := rfl
  have k4 : (4#usize : Usize).val = 4 := rfl
  have k1 : (1#usize : Usize).val = 1 := rfl
  obtain ⟨v, hv, hvv⟩ := hrep.2.2 next
  unfold ipv6.upper_size_for
  simp only [lift, bind_ok]
  split
  · -- next = 6
    step with Ipv6Walk.bounded_spec p at' 12#usize e hae he as ⟨x, hx⟩
    step as ⟨q, hq⟩
    step as ⟨o, ho⟩
    have ov : o.val = 4 * (byteAt (Ipv6Walk.seg (wire p.val) at'.val e.val) 12 / 16) := by
      rw [ho, U8.cast_U64_val_eq, hq, hx]
    simp only [lit, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    rw [uhs_six cfg 6 _ rfl]
    split
    · rw [WP.spec_ok]
      have h20 : 20 < o.val := by scalar_tac
      rw [ov] at h20 ⊢
      simp only [Nat.min_def, Nat.max_def]
      split_ifs <;> omega
    · rw [WP.spec_ok, e20]
      have h20 : o.val ≤ 20 := by scalar_tac
      rw [ov] at h20
      simp only [Nat.min_def, Nat.max_def]
      split_ifs <;> omega
  · -- next = 17
    simp only [lit, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    rw [WP.spec_ok, uhs_17_50 cfg 17 _ (Or.inl rfl), e8]
    simp only [Nat.min_def]
    split_ifs <;> omega
  · -- next = 50
    simp only [lit, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    rw [WP.spec_ok, uhs_17_50 cfg 50 _ (Or.inr rfl), e8]
    simp only [Nat.min_def]
    split_ifs <;> omega
  · -- next = 58
    step with Ipv6Walk.bounded_spec p at' 0#usize e hae he as ⟨x, hx⟩
    have hx' : x.val = byteAt (Ipv6Walk.seg (wire p.val) at'.val e.val) 0 := hx
    simp only [lit, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    rw [uhs_58 cfg 58 _ rfl, ← hx']
    split
    · simp [WP.spec_ok, lit, e8]
    · simp [WP.spec_ok, lit, e8]
    · simp [WP.spec_ok, lit, e8]
    · simp [WP.spec_ok, lit, e8]
    · simp [WP.spec_ok, lit, e8]
    · simp [WP.spec_ok, lit, e8]
    · rename_i m1 m2 m3 m4 m128 m129
      simp only [u8_eq_iff, lit] at m1 m2 m3 m4 m128 m129
      simp at m1 m2 m3 m4 m128 m129
      simp only [hv, bind_ok]
      apply WP.spec_mono (at_least_spec v 4#usize)
      intro r hr
      simp only [lit, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hvv
      rw [hr, k4, hvv]
      split_ifs with hc
      · omega
      · simp only [Nat.min_def, Nat.max_def]
        split_ifs <;> omega
  · -- next = 4
    step with Ipv6Walk.bounded_spec p at' 0#usize e hae he as ⟨x, hx⟩
    step as ⟨q, hq⟩
    step as ⟨o, ho⟩
    have ov : o.val = 4 * (byteAt (Ipv6Walk.seg (wire p.val) at'.val e.val) 0 % 16) := by
      rw [ho, U8.cast_U64_val_eq, hq, hx]
    simp only [lit, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    rw [uhs_4 cfg 4 _ rfl]
    split
    · rw [WP.spec_ok]
      have h20 : 20 < o.val := by scalar_tac
      rw [ov] at h20 ⊢
      simp only [Nat.min_def, Nat.max_def]
      split_ifs <;> omega
    · rw [WP.spec_ok, e20]
      have h20 : o.val ≤ 20 := by scalar_tac
      rw [ov] at h20
      simp only [Nat.min_def, Nat.max_def]
      split_ifs <;> omega
  · -- next = 41
    simp only [lit, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    rw [WP.spec_ok, uhs_41 cfg 41 _ rfl, e40]
    simp only [Nat.min_def]
    split_ifs <;> omega
  · -- default
    rename_i n6 n17 n50 n58 n4 n41
    simp only [u8_eq_iff, lit] at n6 n17 n50 n58 n4 n41
    simp at n6 n17 n50 n58 n4 n41
    simp only [hv, bind_ok]
    apply WP.spec_mono (at_least_spec v 1#usize)
    intro r hr
    rw [hr, k1, hvv, uhs_other cfg _ _ n6 n17 n50 n58 n4 n41]
    simp only [Nat.min_def, Nat.max_def]
    split_ifs <;> omega

#print axioms upper_size_for_spec

/-! ## The header chain of the node `cfg` -/

theorem chs_nonext_cfg (cfg : Ipv6Config) (l : Bytes) : chainHeaderSize cfg 59 l = some 0 := by
  rw [chainHeaderSize]; simp [nhNoNext]

theorem chs_short_cfg (cfg : Ipv6Config) (nh : Nat) (l : Bytes) (h59 : nh ≠ 59)
    (hx : nh = 0 ∨ nh = 43 ∨ nh = 60 ∨ nh = 44 ∨ nh = 51) (hl : l.length < 2) :
    chainHeaderSize cfg nh l = none := by
  rw [chainHeaderSize]
  simp only [nhNoNext, h59, ↓reduceIte, nhHopByHop, nhRouting, nhDestination, nhFragment, nhAuth]
  have : nh = 0 ∨ nh = 43 ∨ nh = 60 ∨ nh = 44 ∨ nh = 51 := hx
  simp [this, hl]

theorem chs_ext_cfg (cfg : Ipv6Config) (nh : Nat) (l : Bytes) (h59 : nh ≠ 59)
    (hx : nh = 0 ∨ nh = 43 ∨ nh = 60 ∨ nh = 44 ∨ nh = 51) (hl : ¬ l.length < 2) :
    chainHeaderSize cfg nh l =
      if nh = 51 ∧ (extSize nh (byteAt l 1) < 12 ∨ extSize nh (byteAt l 1) % 8 ≠ 0) then none
      else if extSize nh (byteAt l 1) ≤ l.length then
        (chainHeaderSize cfg (byteAt l 0) (l.drop (extSize nh (byteAt l 1)))).map
          (extSize nh (byteAt l 1) + ·)
      else none := by
  rw [chainHeaderSize]
  simp only [nhNoNext, h59, ↓reduceIte, nhHopByHop, nhRouting, nhDestination, nhFragment, nhAuth]
  simp only [hx, ↓reduceIte, hl, dite_eq_ite]
  rfl

theorem chs_upper_cfg (cfg : Ipv6Config) (nh : Nat) (l : Bytes) (h59 : nh ≠ 59)
    (hx : ¬ (nh = 0 ∨ nh = 43 ∨ nh = 60 ∨ nh = 44 ∨ nh = 51)) :
    chainHeaderSize cfg nh l =
      if upperHeaderSize cfg nh l ≤ l.length then some (upperHeaderSize cfg nh l) else none := by
  rw [chainHeaderSize]
  simp only [nhNoNext, h59, ↓reduceIte, nhHopByHop, nhRouting, nhDestination, nhFragment, nhAuth]
  simp only [hx, ↓reduceIte]

theorem le_min_iff (uhs L M : Nat) (hL : L < M) : min uhs M ≤ L ↔ uhs ≤ L := by
  simp only [Nat.min_def]
  split <;> omega

/-- The comparison `ipv6::encode` makes, `u <= i` with `u` the capped header
size, is the spec's test whether the header fits. -/
theorem upper_branch_eq (u i : U64) (uhs L : Nat) (hu : u.val = min uhs (2 ^ 64 - 1))
    (hi : i.val = L) (hL : L < 2 ^ 64 - 1) :
    decide (u ≤ i) = (if uhs ≤ L then some uhs else none).isSome := by
  have key : u ≤ i ↔ uhs ≤ L := by
    rw [← le_min_iff uhs L (2 ^ 64 - 1) hL, ← hu, ← hi]
    constructor <;> intro h <;> scalar_tac
  by_cases h : uhs ≤ L
  · have : u ≤ i := key.mpr h
    simp [h, this]
  · have : ¬ u ≤ i := fun hh => h (key.mp hh)
    simp [h, this]

theorem chain_loop_spec {R : Type} (inst : ipv6.Recognizes R) (cfg : Ipv6Config)
    (hrep : Represents inst cfg) (p : Slice U8) (e : Usize) (he : e.val ≤ p.length) :
    ∀ n (next : U8) (at' : Usize), e.val - at'.val ≤ n → at'.val ≤ e.val →
      e.val - at'.val < 2 ^ 64 - 1 →
      ipv6.chain_complete_for_loop inst p e next at' ⦃ b =>
        b = (chainHeaderSize cfg next.val (Ipv6Walk.seg (wire p.val) at'.val e.val)).isSome ⦄ := by
  have hb : (wire p.val).length = p.length := by simp [Slice.length]
  have hseg : ∀ a : Usize, (Ipv6Walk.seg (wire p.val) a.val e.val).length = e.val - a.val :=
    fun a => Ipv6Walk.seg_length _ _ _ (by rw [hb]; exact he)
  intro n
  induction n with
  | zero =>
    intro next at' hn hle hsm
    rw [ipv6.chain_complete_for_loop]
    have hsl : (Ipv6Walk.seg (wire p.val) at'.val e.val).length < 2 := by
      rw [hseg at']
      omega
    rw [Ipv6Walk.k_nonext]
    split
    · rename_i h
      have : next.val = 59 := by rw [h]; rfl
      rw [this, chs_nonext_cfg]
      simp
    rename_i n59
    have n59' : next.val ≠ 59 := fun e' => n59 (UScalar.eq_of_val_eq (by rw [e']; rfl))
    rw [Ipv6Walk.chained_eq]
    simp only [bind_ok]
    split
    · rename_i hc
      have hx : next.val = 0 ∨ next.val = 43 ∨ next.val = 60 ∨ next.val = 44 ∨ next.val = 51 := by
        simpa using hc
      step as ⟨i, hi⟩
      have hi2 : i.val < 2 := by omega
      have : i < 2#usize := by scalar_tac
      simp only [this, ↓reduceIte, WP.spec_ok]
      rw [chs_short_cfg cfg _ _ n59' hx hsl]
      rfl
    · rename_i hc
      have hx : ¬ (next.val = 0 ∨ next.val = 43 ∨ next.val = 60 ∨ next.val = 44 ∨ next.val = 51) := by
        simpa using hc
      step with upper_size_for_spec inst cfg hrep p next at' e hle he as ⟨u, hu⟩
      step as ⟨i1, hi1⟩
      simp only [lift, bind_ok, WP.spec_ok]
      rw [chs_upper_cfg cfg _ _ n59' hx, hseg at']
      exact upper_branch_eq _ _ _ _ hu (by rw [cast_usize_u64, hi1]) hsm
  | succ n ih =>
    intro next at' hn hle hsm
    rw [ipv6.chain_complete_for_loop]
    rw [Ipv6Walk.k_nonext]
    split
    · rename_i h
      have : next.val = 59 := by rw [h]; rfl
      rw [this, chs_nonext_cfg]
      simp
    rename_i n59
    have n59' : next.val ≠ 59 := fun e' => n59 (UScalar.eq_of_val_eq (by rw [e']; rfl))
    rw [Ipv6Walk.chained_eq]
    simp only [bind_ok]
    split
    · rename_i hc
      have hx : next.val = 0 ∨ next.val = 43 ∨ next.val = 60 ∨ next.val = 44 ∨ next.val = 51 := by
        simpa using hc
      step as ⟨i, hi⟩
      have sl := hseg at'
      split
      · rename_i hs
        have hi2 : i.val < 2 := by scalar_tac
        rw [chs_short_cfg cfg _ _ n59' hx (by rw [sl]; omega)]
        simp
      rename_i hs
      rw [chs_ext_cfg cfg _ _ n59' hx (by rw [sl]; scalar_tac)]
      have hat1 : at'.val + 1 < e.val := by
        have : ¬ i.val < 2 := by scalar_tac
        omega
      have b1 : byteAt (Ipv6Walk.seg (wire p.val) at'.val e.val) 1 =
          byteAt (wire p.val) (at'.val + 1) := by
        rw [Ipv6Walk.byteAt_seg _ _ _ _ (by rw [hb]; exact he)]
        simp [hat1]
      have b0 : byteAt (Ipv6Walk.seg (wire p.val) at'.val e.val) 0 =
          byteAt (wire p.val) at'.val := by
        rw [Ipv6Walk.byteAt_seg _ _ _ _ (by rw [hb]; exact he)]
        simp [show at'.val < e.val by omega]
      rw [b1, b0]
      step as ⟨i1, hi1⟩
      step with Ipv6Walk.idx_spec p i1 (by scalar_tac) as ⟨l1, hl1⟩
      step with Ipv6Walk.extsize_spec as ⟨sz, hsz⟩
      step with Ipv6Walk.ahmis_eq as ⟨m, hm⟩
      rw [hl1, hi1] at hsz
      split
      · rename_i hmis
        rw [hm] at hmis
        have : next.val = 51 ∧ (extSize next.val (byteAt (wire p.val) (at'.val + 1)) < 12 ∨
            extSize next.val (byteAt (wire p.val) (at'.val + 1)) % 8 ≠ 0) := by
          rw [← hsz]
          simpa using hmis
        simp only [eq_true this, ↓reduceIte]
        simp
      rename_i hok
      rw [hm] at hok
      have nmis : ¬ (next.val = 51 ∧ (extSize next.val (byteAt (wire p.val) (at'.val + 1)) < 12 ∨
          extSize next.val (byteAt (wire p.val) (at'.val + 1)) % 8 ≠ 0)) := by
        rw [← hsz]
        simpa using hok
      simp only [nmis, ↓reduceIte]
      split
      · rename_i hbig
        have : ¬ extSize next.val (byteAt (wire p.val) (at'.val + 1)) ≤
            (Ipv6Walk.seg (wire p.val) at'.val e.val).length := by
          rw [sl, ← hsz]
          scalar_tac
        simp [this]
      rename_i hfit
      have fit : extSize next.val (byteAt (wire p.val) (at'.val + 1)) ≤
          (Ipv6Walk.seg (wire p.val) at'.val e.val).length := by
        rw [sl, ← hsz]
        scalar_tac
      simp only [fit, ↓reduceIte]
      step with Ipv6Walk.idx_spec p at' (by omega) as ⟨n1, hn1⟩
      step as ⟨a1, ha1⟩
      have pos := extSize_pos next.val (byteAt (wire p.val) (at'.val + 1))
      have := ih n1 a1 (by omega) (by omega) (by omega)
      rw [hn1, ha1, hsz] at this
      rw [Ipv6Walk.seg_drop, Option.isSome_map]
      exact this
    · rename_i hc
      have hx : ¬ (next.val = 0 ∨ next.val = 43 ∨ next.val = 60 ∨ next.val = 44 ∨ next.val = 51) := by
        simpa using hc
      step with upper_size_for_spec inst cfg hrep p next at' e hle he as ⟨u, hu⟩
      step as ⟨i1, hi1⟩
      simp only [lift, bind_ok, WP.spec_ok]
      rw [chs_upper_cfg cfg _ _ n59' hx, hseg at']
      exact upper_branch_eq _ _ _ _ hu (by rw [cast_usize_u64, hi1]) hsm

theorem chain_complete_for_spec {R : Type} (inst : ipv6.Recognizes R) (cfg : Ipv6Config)
    (hrep : Represents inst cfg) (p : Slice U8) (next : U8) (at' e : Usize)
    (hae : at'.val ≤ e.val) (he : e.val ≤ p.length) (hsmall : e.val - at'.val < 2 ^ 64 - 1) :
    ipv6.chain_complete_for inst p next at' e ⦃ b =>
      b = chainComplete cfg next.val (Ipv6Walk.seg (wire p.val) at'.val e.val) ⦄ := by
  unfold ipv6.chain_complete_for
  have h := chain_loop_spec inst cfg hrep p e he (e.val - at'.val) next at' le_rfl hae hsmall
  unfold chainComplete
  exact h

#print axioms chain_complete_for_spec

end Ipv6EncodeChain
