import IpLayer.Lemmas.V6.Base.ForUs6Loop

/-! # The walk of an IPv6 option list

`walkOptions_soft_only`: the errors it passes over are padding that is not zero and an option out of its
alignment. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6
open scoped Classical

theorem walkOptions_soft_only (cfg : Ipv6Config) (isHbh : Bool) (hStart pl : Nat) :
    ∀ (n pos : Nat) (bs : Bytes), bs.length ≤ n →
      ∀ e ∈ (walkOptions cfg isHbh hStart pl pos bs).soft,
        (∃ k, e = .padNonzero k) ∨ (∃ k, e = .optionFormat k) := by
  intro n; induction n with
  | zero =>
    intro pos bs hle e he
    cases bs with
    | nil => unfold walkOptions at he; cases he
    | cons _ _ => simp at hle
  | succ n ih =>
    intro pos bs hle e he
    cases bs with
    | nil => unfold walkOptions at he; cases he
    | cons ty rest =>
      unfold walkOptions at he
      by_cases h0 : ty.toNat = 0
      · rw [v6_if_t h0] at he; exact ih (pos + 1) rest (by simp at hle; omega) e he
      · rw [v6_if_f h0] at he
        cases rest with
        | nil => cases he
        | cons len tail =>
          dsimp only at he
          by_cases hgt : len.toNat > tail.length
          · rw [v6_if_t hgt] at he; cases he
          · rw [v6_if_f hgt] at he
            have hdrop_le : (tail.drop len.toNat).length ≤ n := by simp at hle ⊢; omega
            by_cases h1 : ty.toNat = 1
            · rw [v6_if_t h1] at he; dsimp only at he
              simp only [List.mem_append, List.mem_map] at he
              rcases he with ⟨k, _, rfl⟩ | he
              · exact Or.inl ⟨_, rfl⟩
              · exact ih (pos + 2 + len.toNat) (tail.drop len.toNat) hdrop_le e he
            · rw [v6_if_f h1] at he
              by_cases h5 : ty.toNat = 5 ∧ isHbh = true
              · rw [v6_if_t h5] at he
                by_cases hl2 : len.toNat ≠ 2
                · rw [v6_if_t hl2] at he; cases he
                · rw [v6_if_f hl2] at he; dsimp only at he
                  simp only [List.mem_append] at he
                  rcases he with he | he
                  · by_cases hmod : (pos - hStart) % 2 ≠ 0
                    · rw [v6_if_t hmod] at he; simp only [List.mem_singleton] at he; exact Or.inr ⟨_, he⟩
                    · rw [v6_if_f hmod] at he; cases he
                  · exact ih (pos + 2 + len.toNat) (tail.drop len.toNat) hdrop_le e he
              · rw [v6_if_f h5] at he
                by_cases h194 : ty.toNat = 194
                · rw [v6_if_t h194] at he
                  by_cases hnh : ¬ isHbh = true
                  · rw [v6_if_t hnh] at he; cases he
                  · rw [v6_if_f hnh] at he
                    by_cases hl4 : len.toNat ≠ 4
                    · rw [v6_if_t hl4] at he; cases he
                    · rw [v6_if_f hl4] at he
                      by_cases hpl0 : pl ≠ 0
                      · rw [v6_if_t hpl0] at he; cases he
                      · rw [v6_if_f hpl0] at he
                        by_cases hj : be32 (tail.take len.toNat) 0 ≤ 65535
                        · rw [v6_if_t hj] at he; cases he
                        · rw [v6_if_f hj] at he; dsimp only at he
                          simp only [List.mem_append] at he
                          rcases he with he | he
                          · by_cases hmod : (pos - hStart) % 4 ≠ 2
                            · rw [v6_if_t hmod] at he; simp only [List.mem_singleton] at he; exact Or.inr ⟨_, he⟩
                            · rw [v6_if_f hmod] at he; cases he
                          · exact ih (pos + 2 + len.toNat) (tail.drop len.toNat) hdrop_le e he
                · rw [v6_if_f h194] at he
                  by_cases hrec : cfg.recognizesOption ty.toNat = true ∨ optionAction ty.toNat = 0
                  · rw [v6_if_t hrec] at he; exact ih (pos + 2 + len.toNat) (tail.drop len.toNat) hdrop_le e he
                  · rw [v6_if_f hrec] at he; cases he

end IpLayerV6
