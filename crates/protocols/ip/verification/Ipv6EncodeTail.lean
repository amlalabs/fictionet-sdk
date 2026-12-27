import Ipv6EncodeWords
import Ipv6Walk.Constants

/-! # The Authentication Header and ESP of `ipv6::encode`, against `rfc/ip`

`ah_valid` and `esp_valid` read the octets after the header chain. Their
equivalence with `AhEncodes` and `EspEncodes` is proved here; the statements
over the encoder are in `Ipv6EncodeChain`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip
open Ipv6Walk
open Ipv6EncodeWords

set_option autoImplicit false

namespace Ipv6EncodeTail

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

/-! ## The Authentication Header and ESP -/

/-- The octets `AhEncodes` reads as an Authentication Header (RFC 4302 2.2 to
2.4, the length a multiple of eight for IPv6, the reserved field zero, an SPI of
at least 256). -/
def AhShape (bs : Bytes) : Prop :=
  12 ≤ bs.length ∧ 12 ≤ (byteAt bs 1 + 2) * 4 ∧ (byteAt bs 1 + 2) * 4 ≤ bs.length ∧
    (byteAt bs 1 + 2) * 4 % 8 = 0 ∧ be16 bs 2 = 0 ∧ 256 ≤ be32 bs 4

theorem ah_iff (bs : Bytes) : (∃ a, AhEncodes true a bs) ↔ AhShape bs := by
  constructor
  · rintro ⟨a, hmean, hres, hspi, -⟩
    simp only [ahMeaning] at hmean
    split at hmean
    · rename_i hc
      have hs := Option.some.inj hmean
      subst hs
      obtain ⟨h12, hsz12, hszle, -, hmod⟩ := hc
      refine ⟨h12, hsz12, hszle, hmod trivial, ?_, ?_⟩
      · dsimp only at hres
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (be16_lt bs 2)] at hres
        exact hres
      · dsimp only at hspi
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (be32_lt bs 4)] at hspi
        exact hspi
    · simp at hmean
  · rintro ⟨h12, hsz12, hszle, hmod, hres, hspi⟩
    refine ⟨⟨BitVec.ofNat 8 (byteAt bs 0), BitVec.ofNat 16 (be16 bs 2),
      BitVec.ofNat 32 (be32 bs 4), BitVec.ofNat 32 (be32 bs 8), slice bs 12 ((byteAt bs 1 + 2) * 4 - 12),
      bs.drop ((byteAt bs 1 + 2) * 4)⟩, ?_⟩
    have hm : ahMeaning true bs = some ⟨BitVec.ofNat 8 (byteAt bs 0), BitVec.ofNat 16 (be16 bs 2),
        BitVec.ofNat 32 (be32 bs 4), BitVec.ofNat 32 (be32 bs 8),
        slice bs 12 ((byteAt bs 1 + 2) * 4 - 12), bs.drop ((byteAt bs 1 + 2) * 4)⟩ := by
      simp only [ahMeaning]
      split
      · rfl
      · rename_i hn
        exact absurd ⟨h12, hsz12, hszle, by omega, fun _ => hmod⟩ hn
    unfold AhEncodes
    refine ⟨hm, ?_, ?_, ?_⟩
    · dsimp only
      rw [BitVec.toNat_ofNat, hres]
    · dsimp only
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (be32_lt bs 4)]
      exact hspi
    · obtain ⟨c0, c1, c2, c3, hs0, h0, h1, h2, h3⟩ := slice_four bs 0 (by omega)
      simp only [Nat.zero_add] at h1 h2 h3
      have hz := Ipv6Walk.be16_eq bs 2
      simp only [Nat.reduceAdd] at hz
      have a2 := Ipv6Walk.byteAt_lt bs 2
      have a3 := Ipv6Walk.byteAt_lt bs 3
      have hz2 : byteAt bs 2 = 0 := by omega
      have hz3 : byteAt bs 3 = 0 := by omega
      have hc2 : c2 = 0 := UInt8.toNat_inj.mp (by rw [← h2, hz2]; rfl)
      have hc3 : c3 = 0 := UInt8.toNat_inj.mp (by rw [← h3, hz3]; rfl)
      subst hc2 hc3
      have P1 : UInt8.ofNat (BitVec.toNat (BitVec.ofNat 8 (byteAt bs 0))) = c0 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show byteAt bs 0 < 2 ^ 8 by
          have := Ipv6Walk.byteAt_lt bs 0; norm_num; omega), h0, UInt8.ofNat_toNat]
      have P2 : UInt8.ofNat ((12 + (slice bs 12 ((byteAt bs 1 + 2) * 4 - 12)).length) / 4 - 2) = c1 := by
        rw [slice_length bs 12 _ (by omega),
          show (12 + ((byteAt bs 1 + 2) * 4 - 12)) / 4 - 2 = c1.toNat by omega, UInt8.ofNat_toNat]
      have P3 : natBytes 4 (BitVec.toNat (BitVec.ofNat 32 (be32 bs 4))) = slice bs 4 4 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (be32_lt bs 4), natBytes4_slice bs 4 (by omega)]
      have P4 : natBytes 4 (BitVec.toNat (BitVec.ofNat 32 (be32 bs 8))) = slice bs 8 4 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (be32_lt bs 8), natBytes4_slice bs 8 (by omega)]
      have f12 : slice bs 12 ((byteAt bs 1 + 2) * 4 - 12) ++ bs.drop ((byteAt bs 1 + 2) * 4)
          = bs.drop 12 := by
        have := slice_append_drop bs 12 ((byteAt bs 1 + 2) * 4 - 12)
        rwa [show 12 + ((byteAt bs 1 + 2) * 4 - 12) = (byteAt bs 1 + 2) * 4 by omega] at this
      have f8 : slice bs 8 4 ++ bs.drop 12 = bs.drop 8 := slice_append_drop bs 8 4
      have f4 : slice bs 4 4 ++ bs.drop 8 = bs.drop 4 := slice_append_drop bs 4 4
      have f0 : slice bs 0 4 ++ bs.drop 4 = bs := by simpa using slice_append_drop bs 0 4
      dsimp only
      rw [P1, P2, P3, P4, ← hs0]
      simp only [List.append_assoc]
      rw [f12, f8, f4, f0]

theorem ah_core (p : Slice U8) (at' : Usize) (h : at'.val ≤ p.length) :
    ipv6.ah_valid p at' ⦃ b => (b = true ↔ AhShape ((wire p.val).drop at'.val)) ⦄ := by
  have hb : (wire p.val).length = p.length := by simp [Slice.length]
  have hlen : ((wire p.val).drop at'.val).length = p.length - at'.val := by simp [hb]
  have e51 : ipv6.AH.val = 51 := by rw [ProtoIp.ipv6_AH_eq]; rfl
  unfold ipv6.ah_valid
  have hL : (Slice.len p).val = p.length := Slice.len_val p
  step as ⟨left, hleft⟩
  split
  · rename_i hl
    have hl' : left.val < 12 := by scalar_tac
    rw [WP.spec_ok]
    constructor
    · intro h'
      exact absurd h' (by simp)
    · rintro ⟨h12, -⟩
      omega
  · rename_i hl
    have hl' : 12 ≤ left.val := by scalar_tac
    step as ⟨i1, hi1⟩
    step with Ipv6Walk.idx_spec p i1 (by scalar_tac) as ⟨l1, hl1⟩
    step with Ipv6Walk.extsize_spec ipv6.AH l1 as ⟨sz, hsz⟩
    step with Ipv6Walk.ahmis_eq ipv6.AH sz as ⟨m, hm⟩
    have hb1 : byteAt ((wire p.val).drop at'.val) 1 = l1.val := by
      rw [byteAt_drop, hl1, hi1]
    have hsz' : sz.val = (byteAt ((wire p.val).drop at'.val) 1 + 2) * 4 := by
      rw [hsz, e51, hb1]
      simp [extSize, nhFragment, nhAuth]
    rw [e51] at hm
    split
    · rename_i hmis
      rw [WP.spec_ok]
      have hmis' := hmis
      rw [hm] at hmis'
      simp at hmis'
      constructor
      · intro h'
        exact absurd h' (by simp)
      · rintro ⟨h12, h2, -, hmod, -, -⟩
        omega
    · rename_i hmis
      have hszs : ¬ (sz.val < 12 ∨ sz.val % 8 ≠ 0) := by
        intro hc
        apply hmis
        rw [hm]
        simp [hc]
      split
      · rename_i hgt
        rw [WP.spec_ok]
        have hgt' : left.val < sz.val := by scalar_tac
        constructor
        · intro h'
          exact absurd h' (by simp)
        · rintro ⟨-, -, hle, -, -, -⟩
          rw [hlen] at hle
          omega
      · rename_i hok
        have hok' : sz.val ≤ left.val := by scalar_tac
        step as ⟨i3, hi3⟩
        step with Ipv6Walk.be16_spec p i3 (by scalar_tac) as ⟨r, hr⟩
        step as ⟨i5, hi5⟩
        step with Ipv6Walk.be32_spec p i5 (by scalar_tac) as ⟨v, hv⟩
        have hbe16 : be16 ((wire p.val).drop at'.val) 2 = r.val := by
          rw [be16_drop, hr, hi3]
        have hbe32 : be32 ((wire p.val).drop at'.val) 4 = v.val := by
          rw [be32_drop, hv, hi5]
        have hszs' : 12 ≤ sz.val ∧ sz.val % 8 = 0 := by omega
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        have hr0 : (r = 0#u16) ↔ r.val = 0 :=
          ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq (by rw [h]; rfl)⟩
        have hv0 : (v ≥ 256#u32) ↔ 256 ≤ v.val := by
          constructor <;> intro h <;> scalar_tac
        rw [hr0, hv0]
        unfold AhShape
        rw [hbe16, hbe32, hlen]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨by omega, by omega, by omega, by omega, h1, h2⟩
        · rintro ⟨-, -, -, -, h5, h6⟩
          exact ⟨h5, h6⟩


/-- The octets `EspEncodes` reads as ESP: the fixed fields, an SPI of at
least 256, and at least two octets after them. -/
theorem esp_iff (bs : Bytes) : (∃ s, EspEncodes s bs) ↔ 10 ≤ bs.length ∧ 256 ≤ be32 bs 0 := by
  constructor
  · rintro ⟨s, hmean, hspi, hsealed, -⟩
    simp only [espMeaning] at hmean
    split at hmean
    · rename_i hc
      have hs := Option.some.inj hmean
      subst hs
      obtain ⟨h8, -⟩ := hc
      dsimp only at hspi hsealed
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (be32_lt bs 0)] at hspi
      rw [List.length_drop] at hsealed
      exact ⟨by omega, hspi⟩
    · simp at hmean
  · rintro ⟨hlen, hspi⟩
    have hc : 8 ≤ bs.length ∧ be32 bs 0 ≠ 0 := ⟨by omega, by omega⟩
    refine ⟨⟨BitVec.ofNat 32 (be32 bs 0), BitVec.ofNat 32 (be32 bs 4), bs.drop 8⟩, ?_⟩
    unfold EspEncodes
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [espMeaning]
      split
      · rfl
      · rename_i hn
        exact absurd hc hn
    · dsimp only
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (be32_lt bs 0)]
      exact hspi
    · dsimp only
      rw [List.length_drop]
      omega
    · dsimp only
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (be32_lt bs 0),
        Nat.mod_eq_of_lt (be32_lt bs 4), natBytes4_slice bs 0 (by omega),
        natBytes4_slice bs 4 (by omega)]
      have e1 : slice bs 4 4 ++ bs.drop 8 = bs.drop 4 := slice_append_drop bs 4 4
      have e0 : slice bs 0 4 ++ bs.drop 4 = bs := by simpa using slice_append_drop bs 0 4
      simp only [List.append_assoc]
      rw [e1, e0]

theorem esp_core (p : Slice U8) (at' : Usize) (h : at'.val ≤ p.length) :
    ipv6.esp_valid p at' ⦃ b =>
      (b = true ↔ 10 ≤ ((wire p.val).drop at'.val).length ∧
        256 ≤ be32 ((wire p.val).drop at'.val) 0) ⦄ := by
  have hb : (wire p.val).length = p.length := by simp [Slice.length]
  have hlen : ((wire p.val).drop at'.val).length = p.length - at'.val := by simp [hb]
  have hbe : be32 ((wire p.val).drop at'.val) 0 = be32 (wire p.val) at'.val := by
    have := be32_drop (wire p.val) at'.val 0
    rw [Nat.add_zero] at this
    exact this
  unfold ipv6.esp_valid
  have hL : (Slice.len p).val = p.length := Slice.len_val p
  step as ⟨i1, hi1⟩
  split
  · rename_i hl
    have hl' : i1.val < 10 := by scalar_tac
    rw [WP.spec_ok]
    constructor
    · intro h'
      exact absurd h' (by simp)
    · rintro ⟨h10, -⟩
      rw [hlen] at h10
      omega
  · rename_i hl
    have hl' : 10 ≤ i1.val := by scalar_tac
    step with Ipv6Walk.be32_spec p at' (by scalar_tac) as ⟨v, hv⟩
    rw [hbe]
    constructor
    · intro h'
      have h'' : 256 ≤ v.val := by scalar_tac
      refine ⟨?_, ?_⟩
      · rw [hlen]; omega
      · rw [hv] at h''; exact h''
    · rintro ⟨-, h2⟩
      have : 256 ≤ v.val := by rw [hv]; exact h2
      scalar_tac

end Ipv6EncodeTail
