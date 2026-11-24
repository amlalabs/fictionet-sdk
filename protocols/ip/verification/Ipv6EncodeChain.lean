import Ipv6EncodeDefs
import Ipv6EncodeWords
import Ipv6EncodeTail

/-! # The chain and tail checks of `ipv6::encode`, against `rfc/ip`

`ipv6::encode` runs five checks over the chain it writes: `upper_size`
and `chain_complete` (the sizes of the headers through the upper-layer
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

end Ipv6EncodeChain
