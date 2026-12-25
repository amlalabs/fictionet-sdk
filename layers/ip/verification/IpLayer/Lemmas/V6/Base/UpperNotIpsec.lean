import IpLayer.Lemmas.V6.Field.DecodeFragmentProps

/-! # An upper layer is neither ESP nor AH

The walk of the headers of an IPv6 packet ends at ESP or AH as IPsec, never as an upper layer. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerV6

theorem chainUpperAt_not_ipsec (l : Bytes) : ∀ (nh pos pr at_ : Nat),
    chainUpperAt nh pos l = some (pr, at_) → pr ≠ 50 ∧ pr ≠ 51 := by
  refine v6_bytes_strong_rec (P := fun l => ∀ nh pos pr at_,
    chainUpperAt nh pos l = some (pr, at_) → pr ≠ 50 ∧ pr ≠ 51) (fun l ih => ?_) l
  intro nh pos pr at_ h1
  rw [chainUpperAt_step] at h1
  by_cases c1 : nh = nhNoNext ∨ nh = 50; · rw [ite_eq_left c1] at h1; cases h1
  rw [ite_eq_right c1] at h1
  by_cases c2 : nh = nhHopByHop ∨ nh = nhRouting ∨ nh = nhDestination ∨ nh = nhFragment ∨ nh = nhAuth
  · rw [ite_eq_left c2] at h1
    by_cases hl2 : l.length < 2; · rw [ite_eq_left hl2] at h1; cases h1
    rw [ite_eq_right hl2] at h1
    by_cases hf : nh = nhFragment ∧ be16 l 2 / 8 ≠ 0; · rw [ite_eq_left hf] at h1; cases h1
    rw [ite_eq_right hf] at h1
    by_cases ha : nh = nhAuth ∧ (extSize nh (byteAt l 1) < 12 ∨ extSize nh (byteAt l 1) % 8 ≠ 0)
    · rw [ite_eq_left ha] at h1; cases h1
    rw [ite_eq_right ha] at h1
    by_cases hfit : extSize nh (byteAt l 1) ≤ l.length
    · rw [v6_dif_t hfit] at h1
      have hpos : 0 < extSize nh (byteAt l 1) := by unfold extSize; split_ifs <;> omega
      exact ih (l.drop (extSize nh (byteAt l 1))) (by simp [List.length_drop]; omega) _ _ _ _ h1
    · rw [v6_dif_f hfit] at h1; cases h1
  · rw [ite_eq_right c2] at h1
    simp only [Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, _⟩ := h1; unfold nhAuth at c2; omega

theorem walk_upper_not_ipsec {p : Bytes} {pr at_ : Nat}
    (upper : (ipv6Walk Ipv6Walk.C p).result = .ok (.upper pr at_)) : pr ≠ 50 ∧ pr ≠ 51 := by
  unfold ipv6Walk at upper
  split_ifs at upper
  · dsimp only at upper
    split at upper <;> cases upper
  · exact chainUpperAt_not_ipsec _ _ _ _ _ (chainUpperAt_of_walkChain_upper _ _ _ _ _ _ _ _ _ upper)

end IpLayerV6
