import Ipv6Walk
import Ip.Spec.Ipv6OptionLimits

/-! # IPv6 option count and padding bounds for `ipv6::decode`

Bidirectional tie between `ipv6OptionLimitAt` and the plain limits on parsed
option lists (`ExtsWithinLimit 8`: at most 8 non-padding options per Hop-by-Hop
or Destination Options header, at most 7 consecutive octets of padding, and
all-zero `PadN` data):

- `ipv6OptionLimitAt_none_iff_extsWithinLimit`: for any packet with RFC 8200
  meaning `ipv6Meaning cfg b = some m`,
  `ipv6OptionLimitAt cfg 8 b = none ↔ ExtsWithinLimit 8 m.exts`.
- `ipv6_decode_option_bounds`: bidirectional plain-limit theorem on `ipv6::decode`
  (accept implies `ExtsWithinLimit 8 m.exts`; `Error.OptionLimit` implies
  `¬ ExtsWithinLimit 8 m.exts` whenever `ipv6Meaning = some m`).
- `ipv6_decode_rejects_excess_options_or_padding`: every packet with
  `ipv6OptionLimitAt Ipv6Walk.C 8 (wire p.val) = some pos` (including packets
  with no `ipv6Meaning`, such as a ninth option carrying unrecognized action
  10 or 11) is rejected by `ipv6::decode` with `Error.OptionLimit q` at `pos`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip

set_option autoImplicit false

namespace Ipv6OptionBounds

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

/-- Generalized induction for `walkOptions` + `optionLimitStop` (forward):
starting from accumulated `count ≤ most` and `padding ≤ 7`, when `walkOptions`
finishes without stopping and `optionLimitStop` reports no violation, the parsed
options respect the remaining option budget, the 7-octet consecutive padding
bound, and all-zero `PadN` data. -/
private theorem walkOptions_bounds (cfg : Ipv6Config) (hbh : Bool) (hs base most : Nat) :
    ∀ n (pos count padding : Nat) (area : Bytes),
      area.length ≤ n → count ≤ most → padding ≤ 7 →
      (walkOptions cfg hbh hs base pos area).stop = none →
      optionLimitStop most pos count padding area = none →
      count + nonPaddingCount (walkOptions cfg hbh hs base pos area).options ≤ most ∧
      maxPaddingRunFrom padding (walkOptions cfg hbh hs base pos area).options ≤ 7 ∧
      padNAllZero (walkOptions cfg hbh hs base pos area).options := by
  intro n
  induction n with
  | zero =>
    intro pos count padding area hlen hcnt hpad _ _
    have hnil : area = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    simp [walkOptions, nonPaddingCount, maxPaddingRunFrom, padNAllZero, hcnt, hpad]
  | succ n ih =>
    intro pos count padding area hlen hcnt hpad hstop hlim
    match area with
    | [] =>
      simp [walkOptions, nonPaddingCount, maxPaddingRunFrom, padNAllZero, hcnt, hpad]
    | t :: rest =>
      by_cases h0 : t.toNat = 0
      · rw [walkOptions.eq_def] at hstop ⊢
        rw [optionLimitStop.eq_def] at hlim
        simp only [h0, ↓reduceIte] at hstop hlim ⊢
        by_cases hp7 : 7 ≤ padding
        · simp [hp7] at hlim
        · simp only [hp7, ↓reduceIte] at hlim
          obtain ⟨hc, hp, hz⟩ := ih (pos + 1) count (padding + 1) rest
            (by simp at hlen; omega) hcnt (by omega) hstop hlim
          refine ⟨by simpa [nonPaddingCount] using hc, ?_, by simpa [padNAllZero] using hz⟩
          simp only [maxPaddingRunFrom]
          omega
      · match rest with
        | [] =>
          rw [walkOptions] at hstop; simp [h0] at hstop
        | len :: data =>
          by_cases hgt : len.toNat > data.length
          · rw [walkOptions] at hstop; simp [h0, hgt] at hstop
          · rw [walkOptions.eq_def] at hstop ⊢
            rw [optionLimitStop.eq_def] at hlim
            simp only [h0, hgt, ↓reduceIte] at hstop hlim ⊢
            have hdrop_len : (data.drop len.toNat).length ≤ n := by simp at hlen ⊢; omega
            by_cases h1 : t.toNat = 1
            · simp only [h1, ↓reduceIte, true_and] at hstop hlim ⊢
              split at hlim
              · cases hlim
              · rename_i hviol
                have hpad' : padding + 2 + len.toNat ≤ 7 := by omega
                have htake_len : (data.take len.toNat).length = len.toNat :=
                  List.length_take_of_le (by omega)
                have hzero : ∀ b ∈ data.take len.toNat, b = 0 := by
                  have hnf : (data.take len.toNat).any (· != 0) = false := by
                    cases h : (data.take len.toNat).any (· != 0)
                    · rfl
                    · exact absurd (Or.inr (Or.inr h)) hviol
                  intro b hb
                  have hne := List.any_eq_false.mp hnf b hb
                  simpa using hne
                obtain ⟨hc, hp, hz⟩ := ih (pos + 2 + len.toNat) count (padding + 2 + len.toNat)
                  (data.drop len.toNat) hdrop_len hcnt hpad' hstop hlim
                refine ⟨by simpa [nonPaddingCount] using hc, ?_, ⟨hzero, hz⟩⟩
                simp only [maxPaddingRunFrom, htake_len]
                omega
            · simp only [h1, ↓reduceIte, false_and, or_false] at hstop hlim ⊢
              split at hlim
              · cases hlim
              · rename_i hviol
                have hcnt' : count + 1 ≤ most := by omega
                have hstep : ∀ (opt : Ipv6Option),
                    (opt ≠ .pad1 ∧ ∀ d, opt ≠ .padN d) →
                    (walkOptions cfg hbh hs base (pos + 2 + len.toNat) (data.drop len.toNat)).stop = none →
                    count + nonPaddingCount (opt :: (walkOptions cfg hbh hs base (pos + 2 + len.toNat) (data.drop len.toNat)).options) ≤ most ∧
                    maxPaddingRunFrom padding (opt :: (walkOptions cfg hbh hs base (pos + 2 + len.toNat) (data.drop len.toNat)).options) ≤ 7 ∧
                    padNAllZero (opt :: (walkOptions cfg hbh hs base (pos + 2 + len.toNat) (data.drop len.toNat)).options) := by
                  intro opt ⟨hnp1, hnpn⟩ hst'
                  obtain ⟨hc, hp, hz⟩ := ih (pos + 2 + len.toNat) (count + 1) 0
                    (data.drop len.toNat) hdrop_len hcnt' (by omega) hst' hlim
                  cases opt with
                  | pad1 => exact absurd rfl hnp1
                  | padN d => exact absurd rfl (hnpn d)
                  | routerAlert _ | jumboPayload _ | other _ _ =>
                    refine ⟨by simp only [nonPaddingCount]; omega, ?_, hz⟩
                    simp only [maxPaddingRunFrom]; omega
                split at hstop
                · split at hstop
                  · simp at hstop
                  · rename_i h5 hl2
                    obtain ⟨h5t, rfl⟩ := h5
                    simp only [h5t, hl2, and_self, ↓reduceIte]
                    refine hstep _ ?_ hstop
                    exact ⟨by simp, fun _ => by simp⟩
                · split at hstop
                  · split at hstop
                    · simp at hstop
                    · split at hstop
                      · simp at hstop
                      · split at hstop
                        · simp at hstop
                        · split at hstop
                          · simp at hstop
                          · rename_i h5 h194 hhb hl4 hb0 hj
                            simp only [h194, hhb, hl4, hb0, hj, ↓reduceIte]
                            refine hstep _ ?_ hstop
                            exact ⟨by simp, fun _ => by simp⟩
                  · split at hstop
                    · rename_i h5 h194 hok
                      simp only [h5, h194, hok, ↓reduceIte]
                      refine hstep _ ?_ hstop
                      exact ⟨by simp, fun _ => by simp⟩
                    · simp at hstop

/-- Generalized induction for `walkOptions` + `optionLimitStop` (converse):
when `walkOptions` finishes without stopping and the parsed options meet the
remaining option budget, 7-octet consecutive padding bound, and all-zero `PadN`
data, `optionLimitStop` reports no violation (`= none`). -/
private theorem walkOptions_bounds_rev (cfg : Ipv6Config) (hbh : Bool) (hs base most : Nat) :
    ∀ n (pos count padding : Nat) (area : Bytes),
      area.length ≤ n → count ≤ most → padding ≤ 7 →
      (walkOptions cfg hbh hs base pos area).stop = none →
      count + nonPaddingCount (walkOptions cfg hbh hs base pos area).options ≤ most →
      maxPaddingRunFrom padding (walkOptions cfg hbh hs base pos area).options ≤ 7 →
      padNAllZero (walkOptions cfg hbh hs base pos area).options →
      optionLimitStop most pos count padding area = none := by
  intro n
  induction n with
  | zero =>
    intro pos count padding area hlen _ _ _ _ _ _
    have hnil : area = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    simp [optionLimitStop]
  | succ n ih =>
    intro pos count padding area hlen hcnt hpad hstop hc hp hz
    match area with
    | [] => simp [optionLimitStop]
    | t :: rest =>
      by_cases h0 : t.toNat = 0
      · rw [walkOptions.eq_def] at hstop hc hp hz
        rw [optionLimitStop.eq_def]
        simp only [h0, ↓reduceIte] at hstop hc hp hz ⊢
        simp only [maxPaddingRunFrom] at hp
        have hlt7 : ¬ 7 ≤ padding := by omega
        simp only [hlt7, ↓reduceIte]
        exact ih (pos + 1) count (padding + 1) rest (by simp at hlen; omega) hcnt (by omega)
          hstop (by simpa [nonPaddingCount] using hc) (by omega) (by simpa [padNAllZero] using hz)
      · match rest with
        | [] => rw [walkOptions] at hstop; simp [h0] at hstop
        | len :: data =>
          by_cases hgt : len.toNat > data.length
          · rw [walkOptions] at hstop; simp [h0, hgt] at hstop
          · rw [walkOptions.eq_def] at hstop hc hp hz
            rw [optionLimitStop.eq_def]
            simp only [h0, hgt, ↓reduceIte] at hstop hc hp hz ⊢
            have hdrop_len : (data.drop len.toNat).length ≤ n := by simp at hlen ⊢; omega
            by_cases h1 : t.toNat = 1
            · simp only [h1, ↓reduceIte, true_and] at hstop hc hp hz ⊢
              have htake_len : (data.take len.toNat).length = len.toNat :=
                List.length_take_of_le (by omega)
              simp only [maxPaddingRunFrom, htake_len] at hp
              obtain ⟨hzero, hz'⟩ := hz
              have hnf : (data.take len.toNat).any (· != 0) = false := by
                apply List.any_eq_false.mpr
                intro b hb; simp [hzero b hb]
              have hnv : ¬ (most < count ∨ 7 < padding + 2 + len.toNat ∨
                  (data.take len.toNat).any (· != 0) = true) := by
                rw [hnf]; simp; omega
              simp only [hnv, ↓reduceIte]
              exact ih (pos + 2 + len.toNat) count (padding + 2 + len.toNat) (data.drop len.toNat)
                hdrop_len hcnt (by omega) hstop (by simpa [nonPaddingCount] using hc) (by omega) hz'
            · simp only [h1, ↓reduceIte, false_and, or_false] at hstop hc hp hz ⊢
              have hstep : ∀ (opt : Ipv6Option),
                  (opt ≠ .pad1 ∧ ∀ d, opt ≠ .padN d) →
                  (walkOptions cfg hbh hs base (pos + 2 + len.toNat) (data.drop len.toNat)).stop = none →
                  count + nonPaddingCount (opt :: (walkOptions cfg hbh hs base (pos + 2 + len.toNat) (data.drop len.toNat)).options) ≤ most →
                  maxPaddingRunFrom padding (opt :: (walkOptions cfg hbh hs base (pos + 2 + len.toNat) (data.drop len.toNat)).options) ≤ 7 →
                  padNAllZero (opt :: (walkOptions cfg hbh hs base (pos + 2 + len.toNat) (data.drop len.toNat)).options) →
                  (if most < count + 1 ∨ 7 < 0 then some pos
                   else optionLimitStop most (pos + 2 + len.toNat) (count + 1) 0 (data.drop len.toNat)) = none := by
                intro opt ⟨hnp1, hnpn⟩ hst' hc' hp' hz'
                cases opt with
                | pad1 => exact absurd rfl hnp1
                | padN d => exact absurd rfl (hnpn d)
                | routerAlert _ | jumboPayload _ | other _ _ =>
                  simp only [nonPaddingCount, maxPaddingRunFrom, padNAllZero] at hc' hp' hz'
                  have hlt : ¬ (most < count + 1 ∨ 7 < 0) := by omega
                  simp only [hlt, ↓reduceIte]
                  exact ih (pos + 2 + len.toNat) (count + 1) 0 (data.drop len.toNat)
                    hdrop_len (by omega) (by omega) hst' (by omega) (by omega) hz'
              split at hstop
              · split at hstop
                · simp at hstop
                · rename_i h5 hl2
                  obtain ⟨h5t, rfl⟩ := h5
                  simp only [h5t, hl2, and_self, ↓reduceIte] at hc hp hz
                  exact hstep _ ⟨by simp, fun _ => by simp⟩ hstop hc hp hz
              · split at hstop
                · split at hstop
                  · simp at hstop
                  · split at hstop
                    · simp at hstop
                    · split at hstop
                      · simp at hstop
                      · split at hstop
                        · simp at hstop
                        · rename_i h5 h194 hhb hl4 hb0 hj
                          simp only [h194, hhb, hl4, hb0, hj, ↓reduceIte] at hc hp hz
                          exact hstep _ ⟨by simp, fun _ => by simp⟩ hstop hc hp hz
                · split at hstop
                  · rename_i h5 h194 hok
                    simp only [h5, h194, hok, ↓reduceIte] at hc hp hz
                    exact hstep _ ⟨by simp, fun _ => by simp⟩ hstop hc hp hz
                  · simp at hstop

/-- When `walkOptions` finishes without stopping, `optionLimitStop` reports no
violation if and only if the parsed options meet `OptionsWithinLimit most`. -/
private theorem optionsWithinLimit_iff_optionLimitStop_none (cfg : Ipv6Config) (hbh : Bool)
    (hs base pos most : Nat) (area : Bytes)
    (hstop : (walkOptions cfg hbh hs base pos area).stop = none) :
    optionLimitStop most pos 0 0 area = none ↔
      OptionsWithinLimit most (walkOptions cfg hbh hs base pos area).options := by
  constructor
  · intro hlim
    have ⟨hc, hp, hz⟩ := walkOptions_bounds cfg hbh hs base most area.length pos 0 0 area
      (le_refl _) (Nat.zero_le _) (by omega) hstop hlim
    exact ⟨by simpa using hc, hp, hz⟩
  · rintro ⟨hc, hp, hz⟩
    exact walkOptions_bounds_rev cfg hbh hs base most area.length pos 0 0 area
      (le_refl _) (Nat.zero_le _) (by omega) hstop (by simpa using hc) hp hz

/-- Bidirectional equivalence for `walkChain` + `walkChainOptionLimit`: when
`walkChain` succeeds, `walkChainOptionLimit = none` if and only if every
Hop-by-Hop and Destination Options header in `exts` meets
`OptionsWithinLimit most`. -/
private theorem extsWithinLimit_iff_walkChainOptionLimit_none (cfg : Ipv6Config) (most pl base : Nat) :
    ∀ n (nh nhPos : Nat) (first : Bool) (pos : Nat) (l : Bytes) (t : Ipv6Tail),
      l.length ≤ n →
      (walkChain cfg pl nh nhPos first pos l base).result = .ok t →
      (walkChainOptionLimit cfg most pl nh nhPos first pos l base = none ↔
        ExtsWithinLimit most (walkChain cfg pl nh nhPos first pos l base).exts) := by
  intro n
  induction n with
  | zero =>
    intro nh nhPos first pos l t hlen hres
    have hnil : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    rw [walkChain, walkChainOptionLimit]
    simp only [List.length_nil, show (0 : Nat) < 2 by decide, show (0 : Nat) < 8 by decide,
      ↓reduceIte, ↓reduceDIte]
    split_ifs <;> simp [ExtsWithinLimit]
  | succ n ih =>
    intro nh nhPos first pos l t hlen hres
    rw [walkChain] at hres ⊢
    rw [walkChainOptionLimit]
    by_cases c1 : nh = nhNoNext
    · simp only [c1, ↓reduceIte]; simp [ExtsWithinLimit]
    simp only [c1, ↓reduceIte] at hres ⊢
    by_cases c2 : nh = nhHopByHop ∧ ¬ first = true
    · simp only [c2, ↓reduceIte] at hres; cases hres
    simp only [c2, ↓reduceIte] at hres ⊢
    by_cases c3 : nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting
    · simp only [c3, ↓reduceIte] at hres ⊢
      by_cases hl2 : l.length < 2
      · simp only [hl2, ↓reduceIte] at hres; cases hres
      simp only [hl2, ↓reduceIte] at hres ⊢
      by_cases hfit : 8 + 8 * byteAt l 1 ≤ l.length
      · simp only [hfit, ↓reduceDIte] at hres ⊢
        by_cases h43 : nh = nhRouting
        · simp only [h43, ↓reduceIte] at hres ⊢
          split at hres
          · cases hres
          · rename_i hsl
            simp only [hsl, ↓reduceIte]
            have htail := ih (byteAt l 0) pos false (pos + (8 + 8 * byteAt l 1))
              (l.drop (8 + 8 * byteAt l 1)) t (by simp [List.length_drop]; omega) hres
            rw [htail]
            constructor
            · intro h e he
              simp only [List.mem_cons] at he
              rcases he with rfl | hm
              · trivial
              · exact h e hm
            · intro h e he; exact h e (List.mem_cons_of_mem _ he)
        · simp only [h43, ↓reduceIte] at hres ⊢
          cases hws : (walkOptions cfg (decide (nh = nhHopByHop)) pos base (pos + 2)
              (slice l 2 (8 + 8 * byteAt l 1 - 2))).stop with
          | some _ => rw [hws] at hres; cases hres
          | none =>
            rw [hws] at hres
            have hhere_iff := optionsWithinLimit_iff_optionLimitStop_none cfg
              (decide (nh = nhHopByHop)) pos base (pos + 2) most
              (slice l 2 (8 + 8 * byteAt l 1 - 2)) hws
            have htail := ih (byteAt l 0) pos false (pos + (8 + 8 * byteAt l 1))
              (l.drop (8 + 8 * byteAt l 1)) t (by simp [List.length_drop]; omega) hres
            have hhead_iff : OptionsWithinLimit most
                (walkOptions cfg (decide (nh = nhHopByHop)) pos base (pos + 2)
                  (slice l 2 (8 + 8 * byteAt l 1 - 2))).options ↔
                (match (if nh = nhHopByHop then
                    Ipv6Ext.hopByHop (walkOptions cfg (decide (nh = nhHopByHop)) pos base (pos + 2)
                      (slice l 2 (8 + 8 * byteAt l 1 - 2))).options
                  else
                    Ipv6Ext.destination (walkOptions cfg (decide (nh = nhHopByHop)) pos base (pos + 2)
                      (slice l 2 (8 + 8 * byteAt l 1 - 2))).options) with
                 | .hopByHop opts | .destination opts => OptionsWithinLimit most opts
                 | _ => True) := by
              by_cases hh : nh = nhHopByHop <;> simp [hh]
            cases hls : optionLimitStop most (pos + 2) 0 0 (slice l 2 (8 + 8 * byteAt l 1 - 2)) with
            | some at' =>
              have hnot_here : ¬ OptionsWithinLimit most
                  (walkOptions cfg (decide (nh = nhHopByHop)) pos base (pos + 2)
                    (slice l 2 (8 + 8 * byteAt l 1 - 2))).options := by
                intro hw; have := hhere_iff.mpr hw; rw [hls] at this; cases this
              simp only [optionErrorBefore, Bool.false_eq_true, ↓reduceIte, Option.some_ne_none, false_iff]
              intro hexts
              have h0 := hexts _ List.mem_cons_self
              dsimp only at h0
              exact hnot_here (hhead_iff.mpr h0)
            | none =>
              have hhere := hhere_iff.mp hls
              rw [htail]
              constructor
              · intro ht e he
                simp only [List.mem_cons] at he
                rcases he with rfl | hm
                · dsimp only
                  exact hhead_iff.mp hhere
                · exact ht e hm
              · intro hexts e he
                exact hexts e (List.mem_cons_of_mem _ he)
      · simp only [hfit, ↓reduceDIte] at hres; cases hres
    simp only [c3, ↓reduceIte] at hres ⊢
    by_cases c4 : nh = nhFragment
    · simp only [c4, ↓reduceIte] at hres ⊢
      by_cases hpl : pl > 65535
      · simp only [hpl, ↓reduceIte] at hres; cases hres
      simp only [hpl, ↓reduceIte] at hres ⊢
      by_cases hl8 : l.length < 8
      · simp only [hl8, ↓reduceDIte] at hres; cases hres
      simp only [hl8, ↓reduceDIte] at hres ⊢
      by_cases h00 : be16 l 2 / 8 = 0 ∧ byteAt l 0 = nhHopByHop
      · simp only [h00, and_self, ↓reduceIte] at hres; cases hres
      simp only [h00, ↓reduceIte] at hres ⊢
      by_cases hatom : be16 l 2 / 8 = 0 ∧ ¬ be16 l 2 % 2 = 1
      · simp only [hatom, not_false_eq_true, and_self, ↓reduceIte] at hres ⊢
        have htail := ih (byteAt l 0) pos false (pos + 8) (l.drop 8) t
          (by simp [List.length_drop]; omega) hres
        rw [htail]
        constructor
        · intro ht e he
          simp only [List.mem_cons] at he
          rcases he with rfl | hm
          · trivial
          · exact ht e hm
        · intro hexts e he; exact hexts e (List.mem_cons_of_mem _ he)
      · simp only [hatom, ↓reduceIte] at hres ⊢
        by_cases he0 : ((if be16 l 2 % 2 = 1 ∧ (l.length - 8) % 8 ≠ 0 then [Ipv6Error.fragmentMisaligned] else []) ++
            if pos - 40 + 8 * (be16 l 2 / 8) + (l.length - 8) > 65535 then [Ipv6Error.fragmentTooLong (pos + 2)] else []) = []
        · simp only [he0, ↓reduceIte, true_iff]
          intro e he; simp only [List.mem_singleton] at he; subst he; trivial
        · simp only [he0, ↓reduceIte, true_iff]
          intro e he; simp at he
    · simp only [c4, ↓reduceIte] at hres ⊢
      split_ifs <;> simp [ExtsWithinLimit]

/-- Any packet with an RFC 8200 meaning (`ipv6Meaning cfg b = some m`) has no
early Hop-by-Hop option error (`v6EarlyHbhError cfg b = none`), and its early
Hop-by-Hop limit check (`v6EarlyHbhLimit`) is `none` whenever
`walkChainOptionLimit` is `none`. -/
private theorem meaning_walk_facts (cfg : Ipv6Config) (b : Bytes) (m : Ipv6Packet)
    (hm : ipv6Meaning cfg b = some m) :
    (b.length ≥ 40 ∧ b.length ≥ 40 + v6PacketPayloadLength b ∧ v6Version b = 6) ∧
    ¬ (v6PayloadLength b = 0 ∧ v6NextHeader b = nhHopByHop ∧ v6ValidJumboField b = none) ∧
    v6EarlyHbhError cfg b = none ∧
    (ipv6Walk cfg b).result = .ok m.tail ∧
    m.exts = (ipv6Walk cfg b).exts := by
  have hcond : b.length ≥ 40 ∧ b.length ≥ 40 + v6PacketPayloadLength b ∧ v6Version b = 6 := by
    unfold ipv6Meaning at hm; by_contra hc; simp [hc] at hm
  have hcw : (ipv6Walk cfg b).result = .ok m.tail ∧ m.exts = (ipv6Walk cfg b).exts := by
    unfold ipv6Meaning at hm; simp only [hcond, and_self, ↓reduceIte] at hm
    cases hw : (ipv6Walk cfg b).result with
    | error _ => rw [hw] at hm; cases hm
    | ok t => rw [hw] at hm; injection hm with hm; subst hm; exact ⟨rfl, rfl⟩
  have hno_mj : ¬ (v6PayloadLength b = 0 ∧ v6NextHeader b = nhHopByHop ∧ v6ValidJumboField b = none) := by
    intro hmj
    have hr := hcw.1
    unfold ipv6Walk at hr; simp only [hmj, and_self, ↓reduceIte] at hr
    split at hr
    · cases hr
    · split at hr
      · cases hr
      · cases hs : (walkOptions cfg true 40 0 42 (slice b 42 (6 + 8 * byteAt b 41))).stop <;>
          (rw [hs] at hr; cases hr)
  have hearly : v6EarlyHbhError cfg b = none := by
    unfold v6EarlyHbhError
    split
    · rename_i hc
      have hvj : ∃ j, v6ValidJumboField b = some j := by
        cases hv : v6ValidJumboField b with
        | none => exact absurd ⟨hc.1, hc.2.1, hv⟩ hno_mj
        | some j => exact ⟨j, rfl⟩
      obtain ⟨j, hj⟩ := hvj
      have hj_gt : 65535 < j.2 := by
        unfold v6ValidJumboField at hj
        cases hf : v6JumboField b with
        | none => rw [hf] at hj; cases hj
        | some j0 =>
          rw [hf] at hj; simp only [Option.filter_some] at hj
          split at hj
          · rename_i hg; simp only [Option.some.injEq] at hj; subst hj; exact of_decide_eq_true hg
          · cases hj
      have hpl_gt : 65535 < v6PacketPayloadLength b := by
        unfold v6PacketPayloadLength; simp [hc.1, hj]; omega
      have hb41_lt : byteAt b 41 < 256 := by
        unfold byteAt; cases b[41]? with | none => decide | some x => exact x.toNat_lt
      have hpay_len : (v6Payload b).length = v6PacketPayloadLength b := by
        unfold v6Payload; rw [Ipv6Walk.slice_seg, Ipv6Walk.seg_length _ _ _ hcond.2.1]; omega
      have hb41_pay : byteAt (v6Payload b) 1 = byteAt b 41 := by
        unfold v6Payload; rw [Ipv6Walk.slice_seg, Ipv6Walk.byteAt_seg]; simp; omega
      have hcontent : slice (v6Payload b) 2 (8 + 8 * byteAt b 41 - 2) = slice b 42 (6 + 8 * byteAt b 41) := by
        unfold v6Payload
        rw [Ipv6Walk.slice_seg, Ipv6Walk.slice_seg, Ipv6Walk.slice_seg]
        unfold Ipv6Walk.seg
        rw [List.take_drop, List.drop_drop, List.take_take,
          show min (40 + (2 + (8 + 8 * byteAt b 41 - 2))) (40 + v6PacketPayloadLength b) =
            42 + (6 + 8 * byteAt b 41) by omega]
      have hres := hcw.1
      rw [Ipv6Walk.walk_eq b hno_mj, walkChain.eq_def] at hres
      rw [hc.2.1] at hres
      simp only [show ¬ (nhHopByHop = nhNoNext) by decide,
        show ¬ ((v6Payload b).length < 2) by omega,
        show ¬ (nhHopByHop = nhRouting) by decide,
        ↓reduceIte, not_true_eq_false, and_false, true_or] at hres
      rw [dite_eq_left (by rw [hb41_pay, hpay_len]; omega)] at hres
      rw [hb41_pay, hcontent, hc.1] at hres
      simp only [decide_true] at hres
      cases hws : (walkOptions cfg true 40 0 42 (slice b 42 (6 + 8 * byteAt b 41))).stop with
      | none => rfl
      | some e => rw [hws] at hres; cases hres
    · rfl
  exact ⟨hcond, hno_mj, hearly, hcw.1, hcw.2⟩

/-- **Bidirectional equivalence between `ipv6OptionLimitAt` and `ExtsWithinLimit`.**
For any packet with RFC 8200 meaning `ipv6Meaning cfg b = some m`,
`ipv6OptionLimitAt cfg 8 b = none` holds if and only if every Hop-by-Hop and
Destination Options header in `m.exts` has at most 8 non-padding options, at
most 7 consecutive octets of padding, and all-zero `PadN` data. -/
theorem ipv6OptionLimitAt_none_iff_extsWithinLimit (cfg : Ipv6Config) (b : Bytes) (m : Ipv6Packet)
    (hm : ipv6Meaning cfg b = some m) :
    ipv6OptionLimitAt cfg 8 b = none ↔ ExtsWithinLimit 8 m.exts := by
  obtain ⟨hcond, hno_mj, hearly, hres, hexts_eq⟩ := meaning_walk_facts cfg b m hm
  have hwc_eq : ipv6Walk cfg b =
      walkChain cfg (v6PacketPayloadLength b) (v6NextHeader b) 6 true 40 (v6Payload b) (v6PayloadLength b) :=
    Ipv6Walk.walk_eq b hno_mj
  rw [hwc_eq] at hres
  have hwc_iff := extsWithinLimit_iff_walkChainOptionLimit_none cfg 8 (v6PacketPayloadLength b)
    (v6PayloadLength b) (v6Payload b).length (v6NextHeader b) 6 true 40 (v6Payload b) m.tail
    (le_refl _) hres
  rw [hexts_eq, hwc_eq, ← hwc_iff]
  unfold ipv6OptionLimitAt
  simp only [show ¬ (b.length < 40 ∨ v6Version b ≠ 6) by omega, ↓reduceIte, hearly, ne_eq,
    not_true_eq_false, false_or, show ¬ b.length < 40 + v6PacketPayloadLength b by omega, hno_mj]
  cases hel : v6EarlyHbhLimit cfg 8 b with
  | none => rfl
  | some at' =>
    simp only [Option.some_ne_none, false_iff]
    intro hwl
    unfold v6EarlyHbhLimit at hel
    split at hel
    · rename_i hc
      have hvj : ∃ j, v6ValidJumboField b = some j := by
        cases hv : v6ValidJumboField b with
        | none => exact absurd ⟨hc.1, hc.2.1, hv⟩ hno_mj
        | some j => exact ⟨j, rfl⟩
      obtain ⟨j, hj⟩ := hvj
      have hj_gt : 65535 < j.2 := by
        unfold v6ValidJumboField at hj
        cases hf : v6JumboField b with
        | none => rw [hf] at hj; cases hj
        | some j0 =>
          rw [hf] at hj; simp only [Option.filter_some] at hj
          split at hj
          · rename_i hg; simp only [Option.some.injEq] at hj; subst hj; exact of_decide_eq_true hg
          · cases hj
      have hpl_gt : 65535 < v6PacketPayloadLength b := by
        unfold v6PacketPayloadLength; simp [hc.1, hj]; omega
      have hb41_lt : byteAt b 41 < 256 := by
        unfold byteAt; cases b[41]? with | none => decide | some x => exact x.toNat_lt
      have hpay_len : (v6Payload b).length = v6PacketPayloadLength b := by
        unfold v6Payload; rw [Ipv6Walk.slice_seg, Ipv6Walk.seg_length _ _ _ hcond.2.1]; omega
      have hb41_pay : byteAt (v6Payload b) 1 = byteAt b 41 := by
        unfold v6Payload; rw [Ipv6Walk.slice_seg, Ipv6Walk.byteAt_seg]; simp; omega
      have hcontent : slice (v6Payload b) 2 (8 + 8 * byteAt b 41 - 2) = slice b 42 (6 + 8 * byteAt b 41) := by
        unfold v6Payload
        rw [Ipv6Walk.slice_seg, Ipv6Walk.slice_seg, Ipv6Walk.slice_seg]
        unfold Ipv6Walk.seg
        rw [List.take_drop, List.drop_drop, List.take_take,
          show min (40 + (2 + (8 + 8 * byteAt b 41 - 2))) (40 + v6PacketPayloadLength b) =
            42 + (6 + 8 * byteAt b 41) by omega]
      rw [walkChainOptionLimit.eq_def, hc.2.1] at hwl
      simp only [show ¬ (nhHopByHop = nhNoNext) by decide,
        show ¬ ((v6Payload b).length < 2) by omega,
        ↓reduceIte, not_true_eq_false, and_false, true_or] at hwl
      rw [dite_eq_left (by rw [hb41_pay, hpay_len]; omega)] at hwl
      dsimp only at hel hwl
      rw [hb41_pay, hcontent, hc.1] at hwl
      simp only [show ¬ (nhHopByHop = nhRouting) by decide, ↓reduceIte, decide_true] at hwl
      cases hls : optionLimitStop 8 42 0 0 (slice b 42 (6 + 8 * byteAt b 41)) with
      | none => rw [hls] at hel; cases hel
      | some a0 =>
        rw [hls] at hel hwl
        by_cases hnb : optionErrorBefore a0 (walkOptions cfg true 40 0 42 (slice b 42 (6 + 8 * byteAt b 41))).stop = true
        · simp [hnb] at hel
        · simp [hnb] at hwl
    · cases hel

/-- **IPv6 option count and padding bounds on `ipv6::decode`.**
Whenever `ipv6::decode` accepts a packet, its RFC 8200 header chain
(`ipv6Meaning`) meets `ExtsWithinLimit 8 m.exts` (at most 8 non-padding
options, at most 7 consecutive octets of padding, and all-zero `PadN` data in
every Hop-by-Hop and Destination Options header). Conversely, whenever
`ipv6::decode` returns `Error.OptionLimit` on a packet with `ipv6Meaning = some m`,
`¬ ExtsWithinLimit 8 m.exts`. -/
theorem ipv6_decode_option_bounds (p : Slice U8) :
    ipv6.decode ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p ⦃ r =>
      match r with
      | .Ok _ =>
        ∃ m, ipv6Meaning Ipv6Walk.C (wire p.val) = some m ∧
          ExtsWithinLimit 8 m.exts
      | .Err (.OptionLimit _) =>
        ∀ m, ipv6Meaning Ipv6Walk.C (wire p.val) = some m →
          ¬ ExtsWithinLimit 8 m.exts
      | .Err _ => True ⦄ := by
  apply WP.spec_mono (Ipv6Walk.ipv6_packet_decode p)
  intro r hr
  cases r with
  | Ok k =>
    obtain ⟨m, hm, -, -, -, -, hlim⟩ := hr
    exact ⟨m, hm, (ipv6OptionLimitAt_none_iff_extsWithinLimit Ipv6Walk.C (wire p.val) m hm).mp hlim⟩
  | Err e =>
    cases e with
    | OptionLimit q =>
      intro m hm hok
      have hnone : ipv6OptionLimitAt Ipv6Walk.C 8 (wire p.val) = none :=
        (ipv6OptionLimitAt_none_iff_extsWithinLimit Ipv6Walk.C (wire p.val) m hm).mpr hok
      change ipv6OptionLimitAt Ipv6Walk.C 8 (wire p.val) = some q.val at hr
      rw [hr] at hnone; cases hnone
    | _ => trivial

/-- Every IPv6 packet where `ipv6OptionLimitAt Ipv6Walk.C 8` detects a limit
violation at `pos` before any earlier RFC error — whether or not the packet has
an `ipv6Meaning` (so covering both valid nine-option packets and packets whose
ninth option is unrecognized with action 10 or 11) — is rejected by
`ipv6::decode` with `Error.OptionLimit q` (`q.val = pos`). -/
theorem ipv6_decode_rejects_excess_options_or_padding (p : Slice U8) (pos : Nat)
    (hlim : ipv6OptionLimitAt Ipv6Walk.C 8 (wire p.val) = some pos) :
    ipv6.decode ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p ⦃ r =>
      ∃ q : Usize, q.val = pos ∧ r = .Err (.OptionLimit q) ⦄ := by
  apply WP.spec_mono (Ipv6Walk.decode_spec Ipv6Walk.receiver_represents Ipv6Walk.receiver_upper p)
  intro r hr
  cases r with
  | Ok _ =>
    obtain ⟨-, -, -, -, -, -, -, -, hnone⟩ := hr
    rw [hlim] at hnone; cases hnone
  | Err e =>
    cases e with
    | OptionLimit q =>
      rw [hlim] at hr
      exact ⟨q, Option.some.inj hr.symm, rfl⟩
    | Truncated | BadVersion | ExtOverrun _ | FragmentCut _ | OptionOverrun _
    | OptionUnrecognized _ _ | HopByHopMisplaced _ | RoutingUnrecognized _
    | FragmentMisaligned | FragmentTooLong _ | FirstFragmentIncomplete
    | IpsecMalformed _ _ | JumboMalformed _ =>
      obtain ⟨-, hnone⟩ := hr
      rw [hlim] at hnone; cases hnone

end Ipv6OptionBounds
