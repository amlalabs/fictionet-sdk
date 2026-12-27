import Ipv6Walk.Octets
import Ipv6Walk.Constants

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip

set_option autoImplicit false

namespace Ipv6Walk

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l


variable {R : Type} {inst : ipv6.Recognizes R} {cfg : Ipv6Config} (hrep : Represents inst cfg)
-- `ipv6::decode` hands every upper-layer protocol to its caller, so the node it
-- is read against recognizes them all (`R::upper` is the sender's, `ipv6::encode`'s).
variable (hup : ∀ n, cfg.recognizesUpper n = true)


/-! ## Header sizes and the chain a first fragment holds -/

theorem chained_eq (n : U8) :
    ipv6.chained n = ok (decide (n.val = 0 ∨ n.val = 43 ∨ n.val = 60 ∨ n.val = 44 ∨ n.val = 51)) := by
  unfold ipv6.chained
  rw [ProtoIp.ipv6_HOP_BY_HOP_eq, ProtoIp.ipv6_ROUTING_eq, ProtoIp.ipv6_DESTINATION_eq, ProtoIp.ipv6_FRAGMENT_eq, ProtoIp.ipv6_AH_eq]
  simp only [u8_eq_iff]
  simp [Bool.or_assoc]

theorem extsize_spec (n l : U8) :
    ipv6.extension_size n l ⦃ s => s.val = extSize n.val l.val ⦄ := by
  unfold ipv6.extension_size
  rw [ProtoIp.ipv6_FRAGMENT_eq, ProtoIp.ipv6_AH_eq]
  have ll := bits_lt l
  split
  · rename_i h
    have : n.val = 44 := by rw [h]; rfl
    simp [extSize, nhFragment, this]
  rename_i h44
  have n44 : n.val ≠ 44 := fun e => h44 (UScalar.eq_of_val_eq (by rw [e]; rfl))
  split
  · rename_i h
    have : n.val = 51 := by rw [h]; rfl
    step as ⟨c, hc⟩
    step as ⟨c2, hc2⟩
    step as ⟨c3, hc3⟩
    simp only [extSize, nhFragment, nhAuth, this, ↓reduceIte]
    rw [hc3, hc2, hc, U8.cast_Usize_val_eq]
    simp
  rename_i h51
  have n51 : n.val ≠ 51 := fun e => h51 (UScalar.eq_of_val_eq (by rw [e]; rfl))
  step as ⟨c, hc⟩
  step as ⟨c2, hc2⟩
  step as ⟨c3, hc3⟩
  simp only [extSize, nhFragment, nhAuth, n44, n51, ↓reduceIte]
  rw [hc3, hc2, hc, U8.cast_Usize_val_eq]

theorem ahmis_eq (n : U8) (sz : Usize) :
    ipv6.ah_misaligned n sz ⦃ b => b = decide (n.val = 51 ∧ (sz.val < 12 ∨ sz.val % 8 ≠ 0)) ⦄ := by
  unfold ipv6.ah_misaligned
  step as ⟨m, hm⟩
  rw [ProtoIp.ipv6_AH_eq]
  simp only [u8_eq_iff]
  have : (12#usize : Usize).val = 12 := rfl
  by_cases h51 : n.val = 51 <;> simp [h51, hm]

theorem bounded_spec (p : Slice U8) (at' off e : Usize) (hae : at'.val ≤ e.val) (he : e.val ≤ p.length) :
    ipv6.bounded p at' off e ⦃ x => x.val = byteAt (seg (wire p.val) at'.val e.val) off.val ⦄ := by
  have hb : (wire p.val).length = p.length := by simp [Slice.length]
  unfold ipv6.bounded
  rw [byteAt_seg _ _ _ _]
  step as ⟨i, hi⟩
  split
  · rename_i h
    have h' : at'.val + off.val < e.val := by scalar_tac
    step as ⟨j, hj⟩
    simp only [h', ↓reduceIte]
    rw [← hj]
    exact idx_spec p j (by scalar_tac)
  · rename_i h
    have h' : ¬ at'.val + off.val < e.val := by scalar_tac
    simp [h']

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

theorem upper_size_spec {R : Type} (inst : ipv6.Recognizes R) (cfg : Ipv6Config)
    (hrep : Represents inst cfg) (p : Slice U8) (next : U8) (at' e : Usize)
    (hae : at'.val ≤ e.val) (he : e.val ≤ p.length) :
    ipv6.upper_size inst p next at' e ⦃ u =>
      u.val = min (upperHeaderSize cfg next.val (seg (wire p.val) at'.val e.val)) (2 ^ 64 - 1) ⦄ := by
  have hb : (wire p.val).length = p.length := by simp [Slice.length]
  have b0 := byteAt_lt (seg (wire p.val) at'.val e.val) 0
  have b12 := byteAt_lt (seg (wire p.val) at'.val e.val) 12
  have e8 : (8#u64 : U64).val = 8 := rfl
  have e20 : (20#u64 : U64).val = 20 := rfl
  have e40 : (40#u64 : U64).val = 40 := rfl
  have k4 : (4#usize : Usize).val = 4 := rfl
  have k1 : (1#usize : Usize).val = 1 := rfl
  obtain ⟨v, hv, hvv⟩ := hrep.2.2 next
  unfold ipv6.upper_size
  simp only [lift, bind_ok]
  split
  · -- next = 6
    step with bounded_spec p at' 12#usize e hae he as ⟨x, hx⟩
    step as ⟨q, hq⟩
    step as ⟨o, ho⟩
    have ov : o.val = 4 * (byteAt (seg (wire p.val) at'.val e.val) 12 / 16) := by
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
    step with bounded_spec p at' 0#usize e hae he as ⟨x, hx⟩
    have hx' : x.val = byteAt (seg (wire p.val) at'.val e.val) 0 := hx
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
    step with bounded_spec p at' 0#usize e hae he as ⟨x, hx⟩
    step as ⟨q, hq⟩
    step as ⟨o, ho⟩
    have ov : o.val = 4 * (byteAt (seg (wire p.val) at'.val e.val) 0 % 16) := by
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
      ipv6.chain_complete_loop inst p e next at' ⦃ b =>
        b = (chainHeaderSize cfg next.val (seg (wire p.val) at'.val e.val)).isSome ⦄ := by
  have hb : (wire p.val).length = p.length := by simp [Slice.length]
  have hseg : ∀ a : Usize, (seg (wire p.val) a.val e.val).length = e.val - a.val :=
    fun a => seg_length _ _ _ (by rw [hb]; exact he)
  intro n
  induction n with
  | zero =>
    intro next at' hn hle hsm
    rw [ipv6.chain_complete_loop]
    have hsl : (seg (wire p.val) at'.val e.val).length < 2 := by
      rw [hseg at']
      omega
    rw [ProtoIp.ipv6_NO_NEXT_eq]
    split
    · rename_i h
      have : next.val = 59 := by rw [h]; rfl
      rw [this, chs_nonext_cfg]
      simp
    rename_i n59
    have n59' : next.val ≠ 59 := fun e' => n59 (UScalar.eq_of_val_eq (by rw [e']; rfl))
    rw [chained_eq]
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
      step with upper_size_spec inst cfg hrep p next at' e hle he as ⟨u, hu⟩
      step as ⟨i1, hi1⟩
      simp only [lift, bind_ok, WP.spec_ok]
      rw [chs_upper_cfg cfg _ _ n59' hx, hseg at']
      exact upper_branch_eq _ _ _ _ hu (by rw [cast_usize_u64, hi1]) hsm
  | succ n ih =>
    intro next at' hn hle hsm
    rw [ipv6.chain_complete_loop]
    rw [ProtoIp.ipv6_NO_NEXT_eq]
    split
    · rename_i h
      have : next.val = 59 := by rw [h]; rfl
      rw [this, chs_nonext_cfg]
      simp
    rename_i n59
    have n59' : next.val ≠ 59 := fun e' => n59 (UScalar.eq_of_val_eq (by rw [e']; rfl))
    rw [chained_eq]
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
      have b1 : byteAt (seg (wire p.val) at'.val e.val) 1 =
          byteAt (wire p.val) (at'.val + 1) := by
        rw [byteAt_seg _ _ _ _]
        simp [hat1]
      have b0 : byteAt (seg (wire p.val) at'.val e.val) 0 =
          byteAt (wire p.val) at'.val := by
        rw [byteAt_seg _ _ _ _]
        simp [show at'.val < e.val by omega]
      rw [b1, b0]
      step as ⟨i1, hi1⟩
      step with idx_spec p i1 (by scalar_tac) as ⟨l1, hl1⟩
      step with extsize_spec as ⟨sz, hsz⟩
      step with ahmis_eq as ⟨m, hm⟩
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
            (seg (wire p.val) at'.val e.val).length := by
          rw [sl, ← hsz]
          scalar_tac
        simp [this]
      rename_i hfit
      have fit : extSize next.val (byteAt (wire p.val) (at'.val + 1)) ≤
          (seg (wire p.val) at'.val e.val).length := by
        rw [sl, ← hsz]
        scalar_tac
      simp only [fit, ↓reduceIte]
      step with idx_spec p at' (by omega) as ⟨n1, hn1⟩
      step as ⟨a1, ha1⟩
      have pos := extSize_pos next.val (byteAt (wire p.val) (at'.val + 1))
      have := ih n1 a1 (by omega) (by omega) (by omega)
      rw [hn1, ha1, hsz] at this
      rw [seg_drop, Option.isSome_map]
      exact this
    · rename_i hc
      have hx : ¬ (next.val = 0 ∨ next.val = 43 ∨ next.val = 60 ∨ next.val = 44 ∨ next.val = 51) := by
        simpa using hc
      step with upper_size_spec inst cfg hrep p next at' e hle he as ⟨u, hu⟩
      step as ⟨i1, hi1⟩
      simp only [lift, bind_ok, WP.spec_ok]
      rw [chs_upper_cfg cfg _ _ n59' hx, hseg at']
      exact upper_branch_eq _ _ _ _ hu (by rw [cast_usize_u64, hi1]) hsm

theorem chain_complete_spec {R : Type} (inst : ipv6.Recognizes R) (cfg : Ipv6Config)
    (hrep : Represents inst cfg) (p : Slice U8) (next : U8) (at' e : Usize)
    (hae : at'.val ≤ e.val) (he : e.val ≤ p.length) (hsmall : e.val - at'.val < 2 ^ 64 - 1) :
    ipv6.chain_complete inst p next at' e ⦃ b =>
      b = chainComplete cfg next.val (seg (wire p.val) at'.val e.val) ⦄ := by
  unfold ipv6.chain_complete
  have h := chain_loop_spec inst cfg hrep p e he (e.val - at'.val) next at' le_rfl hae hsmall
  unfold chainComplete
  exact h

/-! ## The payload length: a jumbogram's Jumbo Payload Length -/

theorem jv_loop (p : Slice U8) (at' tE : Usize) (hae : at'.val ≤ tE.val) (he : tE.val ≤ p.length) :
    ∀ k (i : Usize) (value : U32), i.val + k = 4 → value.val < 2 ^ (8 * i.val) →
      ipv6.jumbo_value_loop p at' tE value i ⦃ v => v.val =
        (List.range k).foldl (fun acc j => acc * 256 + byteAt (seg (wire p.val) at'.val tE.val) (i.val + j))
          value.val ⦄ := by
  intro k
  induction k with
  | zero =>
    intro i value hk hv
    rw [ipv6.jumbo_value_loop]
    have : ¬ i < 4#usize := by scalar_tac
    simp [this]
  | succ k ih =>
    intro i value hk hv
    rw [ipv6.jumbo_value_loop]
    have : i < 4#usize := by scalar_tac
    simp only [this, ↓reduceIte]
    step with bounded_spec p at' i tE hae he as ⟨x, hx⟩
    step as ⟨s0, hs0, _⟩
    step as ⟨c, hc⟩
    step as ⟨v1, hv1⟩
    step as ⟨i1, hi1⟩
    have xl := bits_lt x
    have u : U32.size = 2 ^ 32 := by simp [U32.size, U32.numBits]
    have i3 : i.val ≤ 3 := by omega
    have hv' : value.val < 2 ^ 24 := by
      have : 2 ^ (8 * i.val) ≤ 2 ^ 24 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have sv : s0.val = value.val * 256 := by
      rw [hs0, u, Nat.shiftLeft_eq]; simp; omega
    have vv : v1.val = value.val * 256 + x.val := by
      rw [hv1, UScalar.val_or, sv, hc, U8.cast_U32_val_eq]
      exact lor_eq_add _ _ 8 (by simp) (by omega)
    have := ih i1 v1 (by scalar_tac) (by
      have e : 2 ^ (8 * (i.val + 1)) = 2 ^ (8 * i.val) * 256 := by
        rw [Nat.mul_add, Nat.pow_add]
      rw [vv, hi1, e]; omega)
    apply WP.spec_mono this
    intro r hr
    rw [hr, List.range_succ_eq_map, List.foldl_cons, List.foldl_map, vv, hx, hi1]
    simp only [Nat.add_zero]
    congr 1
    funext acc j
    rw [Nat.add_assoc, Nat.add_comm 1 j]

theorem jumbo_value_spec (p : Slice U8) (at' tE : Usize) (hae : at'.val ≤ tE.val) (he : tE.val ≤ p.length) :
    ipv6.jumbo_value p at' tE ⦃ v => v.val = be32 (seg (wire p.val) at'.val tE.val) 0 ⦄ := by
  unfold ipv6.jumbo_value
  apply WP.spec_mono (jv_loop p at' tE hae he 4 0#usize 0#u32 rfl (by simp))
  intro r hr
  rw [hr]
  simp [be32, beNat]

theorem fj_nil (pos : Nat) : findJumboPayload pos [] = none := by
  rw [findJumboPayload.eq_def]

theorem fj_pad (pos : Nat) (t : UInt8) (rest : Bytes) (h0 : t.toNat = 0) :
    findJumboPayload pos (t :: rest) = findJumboPayload (pos + 1) rest := by
  conv_lhs => rw [findJumboPayload.eq_def]
  simp [h0]

theorem fj_short (pos : Nat) (t : UInt8) (h0 : t.toNat ≠ 0) : findJumboPayload pos [t] = none := by
  conv_lhs => rw [findJumboPayload.eq_def]
  simp [h0]

theorem fj_long (pos : Nat) (t len : UInt8) (data : Bytes) (h0 : t.toNat ≠ 0) (hl : data.length < len.toNat) :
    findJumboPayload pos (t :: len :: data) = none := by
  conv_lhs => rw [findJumboPayload.eq_def]
  simp [h0, hl]

theorem fj_tlv (pos : Nat) (t len : UInt8) (data : Bytes) (h0 : t.toNat ≠ 0) (hl : len.toNat ≤ data.length) :
    findJumboPayload pos (t :: len :: data) =
      if t.toNat = 194 then (if len.toNat = 4 then some (pos, be32 data 0) else none)
      else findJumboPayload (pos + 2 + len.toNat) (data.drop len.toNat) := by
  conv_lhs => rw [findJumboPayload.eq_def]
  simp [h0, Nat.not_lt.mpr hl]

/-- The Jumbo Payload option's value is the one `findJumboPayload` finds. -/
theorem find_jumbo_spec (p : Slice U8) (tE : Usize) (hto : tE.val ≤ p.length) :
    ∀ n (at' : Usize), tE.val - at'.val ≤ n → at'.val ≤ tE.val →
      ipv6.find_jumbo_loop p tE at' ⦃ r =>
        r.map (fun v => v.val) = (findJumboPayload at'.val (seg (wire p.val) at'.val tE.val)).map Prod.snd ⦄ := by
  have hb : (wire p.val).length = p.length := by simp [Slice.length]
  intro n
  induction n with
  | zero =>
    intro at' hn hle
    rw [ipv6.find_jumbo_loop]
    have : ¬ at' < tE := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    rw [seg_nil _ _ _ (by omega), fj_nil]; simp
  | succ n ih =>
    intro at' hn hle
    rw [ipv6.find_jumbo_loop]
    split
    · rename_i hlt
      have hlt' : at'.val < tE.val := by scalar_tac
      rw [seg_cons _ _ _ (by rw [hb]; omega) hlt']
      have t0 := byteAt_get (wire p.val) at'.val (by rw [hb]; omega)
      generalize (wire p.val)[at'.val]'(by rw [hb]; omega) = t at t0
      step with idx_spec p at' (by omega) as ⟨kind, hk⟩
      split
      · rename_i e0
        have k0 : t.toNat = 0 := by rw [t0, ← hk, e0]; rfl
        rw [fj_pad _ _ _ k0]
        step as ⟨a1, ha1⟩
        have := ih a1 (by scalar_tac) (by scalar_tac)
        rw [ha1] at this
        exact this
      rename_i n0
      have k0 : t.toNat ≠ 0 := by
        rw [t0, ← hk]; intro e; exact n0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
      step as ⟨i, hi⟩
      split
      · rename_i hshort
        rw [seg_nil _ (at'.val + 1) _ (by scalar_tac), fj_short _ _ k0]; simp
      rename_i hlong
      have h2 : at'.val + 1 < tE.val := by scalar_tac
      rw [seg_cons _ _ _ (by rw [hb]; omega) h2]
      have l0 := byteAt_get (wire p.val) (at'.val + 1) (by rw [hb]; omega)
      generalize (wire p.val)[at'.val + 1]'(by rw [hb]; omega) = len at l0
      step as ⟨i1, hi1⟩
      step with idx_spec p i1 (by scalar_tac) as ⟨lb, hlb⟩
      step as ⟨data, hdata⟩
      have dv : data.val = len.toNat := by
        rw [hdata, U8.cast_Usize_val_eq, hlb, hi1, l0]
      step as ⟨i3, hi3⟩
      have dl : (seg (wire p.val) (at'.val + 1 + 1) tE.val).length = tE.val - at'.val - 2 := by
        rw [seg_length _ _ _ (by rw [hb]; omega)]; omega
      split
      · rename_i hover
        have : (seg (wire p.val) (at'.val + 1 + 1) tE.val).length < len.toNat := by
          rw [dl, ← dv]; scalar_tac
        rw [fj_long _ _ _ _ k0 this]; simp
      rename_i hfit
      have fit : len.toNat ≤ (seg (wire p.val) (at'.val + 1 + 1) tE.val).length := by
        rw [dl, ← dv]; scalar_tac
      rw [fj_tlv _ _ _ _ k0 fit, seg_drop]
      rw [ProtoIp.ipv6_JUMBO_eq]
      split
      · rename_i ej
        have : t.toNat = 194 := by rw [t0, ← hk, ej]; rfl
        simp only [this, ↓reduceIte]
        split
        · rename_i ed4
          have h4 : len.toNat = 4 := by rw [← dv, ed4]; rfl
          simp only [h4, ↓reduceIte]
          step as ⟨i4, hi4⟩
          step with jumbo_value_spec p i4 tE (by scalar_tac) hto as ⟨v, hv⟩
          simp only [Option.map_some]
          rw [hv, hi4]
        · rename_i nd4
          have h4 : len.toNat ≠ 4 := fun e => nd4 (UScalar.eq_of_val_eq (by rw [dv, e]; rfl))
          simp [h4]
      · rename_i nj
        have : t.toNat ≠ 194 := by
          rw [t0, ← hk]; intro e; exact nj (UScalar.eq_of_val_eq (by rw [e]; rfl))
        simp only [this, ↓reduceIte]
        step as ⟨i4, hi4⟩
        step as ⟨a1, ha1⟩
        have := ih a1 (by scalar_tac) (by scalar_tac)
        have e : a1.val = at'.val + 2 + len.toNat := by rw [ha1, hi4, dv]; omega
        rw [e] at this
        rw [show at'.val + 1 + 1 + len.toNat = at'.val + 2 + len.toNat by omega]
        exact this
    · rename_i hge
      simp only [WP.spec_ok]
      rw [seg_nil _ _ _ (by scalar_tac), fj_nil]; simp

theorem slice_seg (b : Bytes) (a l : Nat) : slice b a l = seg b a (a + l) := by
  unfold slice seg
  rw [List.drop_take]; simp

/-- `jumbo_field` is `v6JumboField`'s length. -/
theorem jumbo_field_spec (p : Slice U8) (h40 : 40 ≤ p.length) :
    ipv6.jumbo_field p ⦃ r => r.map (fun v => v.val) = (v6JumboField (wire p.val)).map Prod.snd ⦄ := by
  have hb : (wire p.val).length = p.length := by simp [Slice.length]
  unfold ipv6.jumbo_field
  step with idx_spec p 6#usize (by simp only [show (6#usize : Usize).val = 6 from rfl]; omega) as ⟨nh, hnh⟩
  rw [ProtoIp.ipv6_HOP_BY_HOP_eq, ProtoIp.ipv6_HEADER_eq]
  unfold v6JumboField v6NextHeader
  split
  · rename_i hne
    have : ¬ byteAt (wire p.val) 6 = 0 := by rw [← hnh]; simpa using hne
    simp [this]
  rename_i heq
  have h0 : byteAt (wire p.val) 6 = 0 := by rw [← hnh]; simpa using heq
  simp only [h0, true_and]
  step as ⟨i2, hi2⟩
  split
  · rename_i hs
    have hl : (wire p.val).length < 48 := by simp only [List.length_map]; scalar_tac
    have hn : ¬ (48 + 8 * byteAt (wire p.val) 41 ≤ p.val.length) := by
      simp only [List.length_map] at hl; omega
    simp [hn]
  rename_i hs
  step as ⟨i3, hi3⟩
  step with idx_spec p i3 (by scalar_tac) as ⟨l41, hl41⟩
  step as ⟨c, hc⟩
  step as ⟨i6, hi6⟩
  step as ⟨e, he⟩
  have ev : e.val = 48 + 8 * byteAt (wire p.val) 41 := by
    rw [he, hi6, hc, U8.cast_Usize_val_eq, hl41, hi3, hi2]
  split
  · rename_i hs2
    have hn : ¬ (48 + 8 * byteAt (wire p.val) 41 ≤ p.val.length) := by
      have : p.length < e.val := by scalar_tac
      rw [← ev]; simp [Slice.length] at this; omega
    simp [hn]
  rename_i hs2
  have : (wire p.val).length ≥ 48 + 8 * byteAt (wire p.val) 41 := by rw [hb, ← ev]; scalar_tac
  simp only [this, ↓reduceIte]
  step as ⟨i8, hi8⟩
  unfold ipv6.find_jumbo
  have := find_jumbo_spec p e (by scalar_tac) (e.val - i8.val) i8 (le_refl _) (by scalar_tac)
  apply WP.spec_mono this
  intro r hr
  rw [hr, slice_seg, hi8, ev]
  congr 3
  omega

/-- `payload_length` is `v6PacketPayloadLength`. -/
theorem payload_length_spec (p : Slice U8) (base : Usize) (h40 : 40 ≤ p.length)
    (hbase : base.val = v6PayloadLength (wire p.val)) :
    ipv6.payload_length p base ⦃ r => r.val = v6PacketPayloadLength (wire p.val) ⦄ := by
  unfold ipv6.payload_length v6PacketPayloadLength v6ValidJumboField
  split
  · rename_i hne
    have hne' : base.val ≠ 0 := by simpa using hne
    have : v6PayloadLength (wire p.val) ≠ 0 := by rw [← hbase]; exact hne'
    simp [this, hbase]
  rename_i heq
  have : v6PayloadLength (wire p.val) = 0 := by
    rw [← hbase]; simpa using heq
  simp only [this, ↓reduceIte]
  apply WP.spec_bind (jumbo_field_spec p h40)
  intro o ho
  cases o with
  | none =>
    cases hfj : v6JumboField (wire p.val) with
    | none => simp
    | some j => rw [hfj] at ho; cases ho
  | some v =>
    cases hfj : v6JumboField (wire p.val) with
    | none => rw [hfj] at ho; cases ho
    | some j =>
      rw [hfj] at ho
      simp only [Option.map_some, Option.some.injEq] at ho
      simp only [lift, bind_ok, ProtoIp.ipv6_PAYLOAD_MAX_eq]
      have hcast : (UScalar.cast .Usize v : Usize).val = v.val := U32.cast_Usize_val_eq v
      split
      · rename_i hgt
        have hj : 65535 < j.2 := by
          have : (65535#usize : Usize).val < (UScalar.cast .Usize v : Usize).val := by scalar_tac
          rw [hcast, ho] at this; exact this
        simp [Option.filter, hj, hcast, ho]
      · rename_i hle
        have hj : ¬ 65535 < j.2 := by
          have h1 : (UScalar.cast .Usize v : Usize).val ≤ (65535#usize : Usize).val := by scalar_tac
          have h2 : (65535#usize : Usize).val = 65535 := rfl
          rw [hcast, ho, h2] at h1; omega
        simp [Option.filter, hj]


end Ipv6Walk
