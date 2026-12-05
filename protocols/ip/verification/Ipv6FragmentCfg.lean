import Ipv6Walk
import Ipv6Fragment

/-! # A fragment packet means the same to every node

`ipv6::decode` accepts a packet under its own node `Ipv6Walk.C`. When the walk
of `C` ends at a fragment's data, the walk of any node `cfg` over the same
octets records the same headers and ends the same way. The one soft error that
depends on `cfg` is `firstFragmentIncomplete` (through `chainComplete`), and it
is not mandatory. So the packet means the same under `cfg` as under `C`, and
breaks no rule a node must reject for. The proofs are by strong induction on
the octets, one step of `walkOptions` and `walkChain` at a time. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip

set_option autoImplicit false

namespace Ipv6FragmentCfg

open Ipv6Fragment (bytes_strong_rec)

/-- A soft error `optionFormat` is not mandatory. -/
theorem mem_optionFormat_ite (p : Prop) [Decidable p] (k : Nat) (x : Ipv6Error)
    (h : x ∈ (if p then [Ipv6Error.optionFormat k] else [])) : x.mandatory = false := by
  split at h
  · have hx := List.mem_singleton.mp h
    subst hx
    rfl
  · simp at h

/-- Every soft error of an options area is one of the non-mandatory kinds. -/
theorem walkOptions_soft_nm (cfg : Ipv6Config) (hbh : Bool) (hs base : Nat) (b : Bytes) :
    ∀ pos : Nat, ∀ e ∈ (walkOptions cfg hbh hs base pos b).soft, e.mandatory = false := by
  refine bytes_strong_rec (P := fun b => ∀ pos : Nat,
      ∀ e ∈ (walkOptions cfg hbh hs base pos b).soft, e.mandatory = false) ?_ b
  intro b ih pos e he
  cases b with
  | nil =>
    unfold walkOptions at he
    simp at he
  | cons t rest =>
    rw [walkOptions.eq_def (cfg := cfg)] at he
    dsimp only at he
    by_cases h0 : t.toNat = 0
    · simp only [eq_true h0, ↓reduceIte] at he
      exact ih rest (by simp) (pos + 1) e he
    · simp only [eq_false h0, ↓reduceIte] at he
      cases rest with
      | nil => simp at he
      | cons len data =>
        dsimp only at he
        by_cases hl : len.toNat > data.length
        · simp [eq_true hl] at he
        simp only [eq_false hl, ↓reduceIte] at he
        by_cases h1 : t.toNat = 1
        · simp only [eq_true h1, ↓reduceIte] at he
          rcases List.mem_append.mp he with h | h
          · obtain ⟨k, -, hk⟩ := List.mem_map.mp h
            subst hk
            rfl
          · exact ih (data.drop len.toNat)
              (by simp only [List.length_drop, List.length_cons]; omega)
              (pos + 2 + len.toNat) e h
        simp only [eq_false h1, ↓reduceIte] at he
        by_cases h5 : t.toNat = 5 ∧ hbh = true
        · simp only [eq_true h5, ↓reduceIte] at he
          by_cases hl2 : len.toNat ≠ 2
          · simp [eq_true hl2] at he
          simp only [eq_false hl2, ↓reduceIte] at he
          rcases List.mem_append.mp he with h | h
          · exact mem_optionFormat_ite _ _ e h
          · exact ih (data.drop len.toNat)
              (by simp only [List.length_drop, List.length_cons]; omega)
              (pos + 2 + len.toNat) e h
        simp only [eq_false h5, ↓reduceIte] at he
        by_cases h194 : t.toNat = 194
        · simp only [eq_true h194, ↓reduceIte] at he
          by_cases hh : hbh = true
          · simp only [eq_false (show ¬ (¬ hbh = true) from fun h => h hh), ↓reduceIte] at he
            by_cases hl4 : len.toNat ≠ 4
            · simp [eq_true hl4] at he
            simp only [eq_false hl4, ↓reduceIte] at he
            by_cases hb : base ≠ 0
            · simp [eq_true hb] at he
            simp only [eq_false hb, ↓reduceIte] at he
            by_cases hj : be32 (data.take len.toNat) 0 ≤ 65535
            · simp [eq_true hj] at he
            simp only [eq_false hj, ↓reduceIte] at he
            rcases List.mem_append.mp he with h | h
            · exact mem_optionFormat_ite _ _ e h
            · exact ih (data.drop len.toNat)
                (by simp only [List.length_drop, List.length_cons]; omega)
                (pos + 2 + len.toNat) e h
          · simp [eq_true hh] at he
        simp only [eq_false h194, ↓reduceIte] at he
        by_cases hX : cfg.recognizesOption t.toNat = true ∨ optionAction t.toNat = 0
        · simp only [eq_true hX, ↓reduceIte] at he
          exact ih (data.drop len.toNat)
            (by simp only [List.length_drop, List.length_cons]; omega)
            (pos + 2 + len.toNat) e he
        · simp only [eq_false hX, ↓reduceIte] at he
          simp at he

/-- Where `C` reads an options area without stopping, every node reads it the
same way. -/
theorem walkOptions_cfg_all_pos (cfg : Ipv6Config) (hbh : Bool) (hs base : Nat) (b : Bytes) :
    ∀ pos : Nat, (walkOptions Ipv6Walk.C hbh hs base pos b).stop = none →
      walkOptions cfg hbh hs base pos b = walkOptions Ipv6Walk.C hbh hs base pos b := by
  refine bytes_strong_rec (P := fun b => ∀ pos : Nat,
      (walkOptions Ipv6Walk.C hbh hs base pos b).stop = none →
      walkOptions cfg hbh hs base pos b = walkOptions Ipv6Walk.C hbh hs base pos b) ?_ b
  intro b ih pos hnone
  cases b with
  | nil =>
    unfold walkOptions
    rfl
  | cons t rest =>
    rw [walkOptions.eq_def (cfg := cfg), walkOptions.eq_def (cfg := Ipv6Walk.C)]
    rw [walkOptions.eq_def (cfg := Ipv6Walk.C)] at hnone
    dsimp only at hnone ⊢
    by_cases h0 : t.toNat = 0
    · simp only [eq_true h0, ↓reduceIte] at hnone ⊢
      rw [ih rest (by simp) (pos + 1) hnone]
    · simp only [eq_false h0, ↓reduceIte] at hnone ⊢
      cases rest with
      | nil => simp at hnone
      | cons len data =>
        dsimp only at hnone ⊢
        by_cases hl : len.toNat > data.length
        · simp [eq_true hl] at hnone
        simp only [eq_false hl, ↓reduceIte] at hnone ⊢
        by_cases h1 : t.toNat = 1
        · simp only [eq_true h1, ↓reduceIte] at hnone ⊢
          rw [ih (data.drop len.toNat)
            (by simp only [List.length_drop, List.length_cons]; omega)
            (pos + 2 + len.toNat) hnone]
        simp only [eq_false h1, ↓reduceIte] at hnone ⊢
        by_cases h5 : t.toNat = 5 ∧ hbh = true
        · simp only [eq_true h5, ↓reduceIte] at hnone ⊢
          by_cases hl2 : len.toNat ≠ 2
          · simp [eq_true hl2] at hnone
          simp only [eq_false hl2, ↓reduceIte] at hnone ⊢
          rw [ih (data.drop len.toNat)
            (by simp only [List.length_drop, List.length_cons]; omega)
            (pos + 2 + len.toNat) hnone]
        simp only [eq_false h5, ↓reduceIte] at hnone ⊢
        by_cases h194 : t.toNat = 194
        · simp only [eq_true h194, ↓reduceIte] at hnone ⊢
          by_cases hh : hbh = true
          · simp only [eq_false (show ¬ (¬ hbh = true) from fun h => h hh), ↓reduceIte] at hnone ⊢
            by_cases hl4 : len.toNat ≠ 4
            · simp [eq_true hl4] at hnone
            simp only [eq_false hl4, ↓reduceIte] at hnone ⊢
            by_cases hb : base ≠ 0
            · simp [eq_true hb] at hnone
            simp only [eq_false hb, ↓reduceIte] at hnone ⊢
            by_cases hj : be32 (data.take len.toNat) 0 ≤ 65535
            · simp [eq_true hj] at hnone
            simp only [eq_false hj, ↓reduceIte] at hnone ⊢
            rw [ih (data.drop len.toNat)
              (by simp only [List.length_drop, List.length_cons]; omega)
              (pos + 2 + len.toNat) hnone]
          · simp [eq_true hh] at hnone
        simp only [eq_false h194, ↓reduceIte] at hnone ⊢
        by_cases hA : optionAction t.toNat = 0
        · simp only [hA, or_true, ↓reduceIte] at hnone ⊢
          rw [ih (data.drop len.toNat)
            (by simp only [List.length_drop, List.length_cons]; omega)
            (pos + 2 + len.toNat) hnone]
        · simp [Ipv6Walk.C, hA] at hnone

/-- The options area `C` reads without stopping reads the same under every node. -/
theorem walkOptions_cfg (cfg : Ipv6Config) (hbh : Bool) (hs base pos : Nat) (l : Bytes)
    (h : (walkOptions Ipv6Walk.C hbh hs base pos l).stop = none) :
    walkOptions cfg hbh hs base pos l = walkOptions Ipv6Walk.C hbh hs base pos l :=
  walkOptions_cfg_all_pos cfg hbh hs base l pos h

/-- A chain walk of `C` that ends at a fragment's data ends the same way under any
node `cfg`: the same extension headers, the same result, and only non-mandatory
soft errors. -/
theorem walkChain_cfg_frag (cfg : Ipv6Config) (pl base : Nat) :
    ∀ (l : Bytes) (nh nhPos pos : Nat) (first : Bool) (q : Nat),
      (walkChain Ipv6Walk.C pl nh nhPos first pos l base).result = .ok (.fragmentData q) →
      (walkChain cfg pl nh nhPos first pos l base).exts =
          (walkChain Ipv6Walk.C pl nh nhPos first pos l base).exts ∧
        (walkChain cfg pl nh nhPos first pos l base).result = .ok (.fragmentData q) ∧
        ∀ e ∈ (walkChain cfg pl nh nhPos first pos l base).soft, e.mandatory = false := by
  intro l
  refine bytes_strong_rec (P := fun l => ∀ (nh nhPos pos : Nat) (first : Bool) (q : Nat),
      (walkChain Ipv6Walk.C pl nh nhPos first pos l base).result = .ok (.fragmentData q) →
      (walkChain cfg pl nh nhPos first pos l base).exts =
          (walkChain Ipv6Walk.C pl nh nhPos first pos l base).exts ∧
        (walkChain cfg pl nh nhPos first pos l base).result = .ok (.fragmentData q) ∧
        ∀ e ∈ (walkChain cfg pl nh nhPos first pos l base).soft, e.mandatory = false) ?_ l
  intro l ih nh nhPos pos first q hq
  rw [walkChain.eq_def (cfg := Ipv6Walk.C)] at hq
  rw [walkChain.eq_def (cfg := Ipv6Walk.C), walkChain.eq_def (cfg := cfg)]
  by_cases c1 : nh = nhNoNext
  · simp [c1] at hq
  simp only [eq_false c1, ↓reduceIte] at hq ⊢
  by_cases c2 : nh = nhHopByHop ∧ ¬ first = true
  · simp [c2] at hq
  simp only [eq_false c2, ↓reduceIte] at hq ⊢
  by_cases c3 : nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting
  · simp only [eq_true c3, ↓reduceIte] at hq ⊢
    by_cases hl2 : l.length < 2
    · simp [hl2] at hq
    simp only [eq_false hl2, ↓reduceIte] at hq ⊢
    by_cases hfit : 8 + 8 * byteAt l 1 ≤ l.length
    swap
    · simp [hfit] at hq
    simp only [eq_true hfit, ↓reduceDIte] at hq ⊢
    by_cases h43 : nh = nhRouting
    · simp only [eq_true h43, ↓reduceIte] at hq ⊢
      by_cases hsl : byteAt (slice l 2 (8 + 8 * byteAt l 1 - 2)) 1 ≠ 0
      · simp [hsl] at hq
      simp only [eq_false hsl, ↓reduceIte] at hq ⊢
      obtain ⟨e1, e2, e3⟩ := ih (l.drop (8 + 8 * byteAt l 1))
        (by simp only [List.length_drop]; omega) (byteAt l 0) pos
        (pos + (8 + 8 * byteAt l 1)) false q hq
      exact ⟨by simp only [e1], e2, e3⟩
    · simp only [eq_false h43, ↓reduceIte] at hq ⊢
      cases hws : (walkOptions Ipv6Walk.C (decide (nh = nhHopByHop)) pos base (pos + 2)
          (slice l 2 (8 + 8 * byteAt l 1 - 2))).stop with
      | some _ => simp [hws] at hq
      | none =>
        have hcfg := walkOptions_cfg cfg (decide (nh = nhHopByHop)) pos base (pos + 2)
          (slice l 2 (8 + 8 * byteAt l 1 - 2)) hws
        simp only [hws, hcfg] at hq ⊢
        obtain ⟨e1, e2, e3⟩ := ih (l.drop (8 + 8 * byteAt l 1))
          (by simp only [List.length_drop]; omega) (byteAt l 0) pos
          (pos + (8 + 8 * byteAt l 1)) false q hq
        refine ⟨by simp only [e1], e2, ?_⟩
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact walkOptions_soft_nm Ipv6Walk.C _ _ _ _ _ x hx
        · exact e3 x hx
  simp only [eq_false c3, ↓reduceIte] at hq ⊢
  by_cases c4 : nh = nhFragment
  · simp only [eq_true c4, ↓reduceIte] at hq ⊢
    by_cases hpl : pl > 65535
    · simp [hpl] at hq
    simp only [eq_false hpl, ↓reduceIte] at hq ⊢
    by_cases hl8 : l.length < 8
    · simp [hl8] at hq
    simp only [eq_false hl8, ↓reduceDIte] at hq ⊢
    by_cases h00 : be16 l 2 / 8 = 0 ∧ byteAt l 0 = nhHopByHop
    · simp [h00] at hq
    simp only [eq_false h00, ↓reduceIte] at hq ⊢
    by_cases hatom : be16 l 2 / 8 = 0 ∧ ¬ be16 l 2 % 2 = 1
    · simp only [eq_true hatom, ↓reduceIte] at hq ⊢
      obtain ⟨e1, e2, e3⟩ := ih (l.drop 8) (by simp only [List.length_drop]; omega)
        (byteAt l 0) pos (pos + 8) false q hq
      exact ⟨by simp only [e1], e2, e3⟩
    · simp only [eq_false hatom, ↓reduceIte] at hq ⊢
      split_ifs at hq ⊢ <;> first
        | (simp at hq; done)
        | (simp only [Except.ok.injEq, Ipv6Tail.fragmentData.injEq] at hq
           subst hq
           refine ⟨rfl, rfl, ?_⟩
           intro x hx
           first
             | (simp at hx; done)
             | (simp at hx; subst hx; rfl))
  simp only [eq_false c4, ↓reduceIte] at hq ⊢
  by_cases c5 : nh = nhAuth
  · simp only [eq_true c5, ↓reduceIte] at hq
    split at hq <;> simp at hq
  simp only [eq_false c5, ↓reduceIte] at hq ⊢
  by_cases c6 : nh = 50
  · simp only [eq_true c6, ↓reduceIte] at hq
    split at hq <;> simp at hq
  simp only [eq_false c6, ↓reduceIte] at hq ⊢
  split at hq <;> simp at hq

/-- The walk over a packet under `cfg`, when `C`'s walk ends at a fragment. -/
theorem ipv6Walk_cfg (cfg : Ipv6Config) (b : Bytes) (q : Nat)
    (h : (ipv6Walk Ipv6Walk.C b).result = .ok (.fragmentData q)) :
    (ipv6Walk cfg b).exts = (ipv6Walk Ipv6Walk.C b).exts ∧
      (ipv6Walk cfg b).result = .ok (.fragmentData q) ∧
      ∀ e ∈ (ipv6Walk cfg b).soft, e.mandatory = false := by
  by_cases hc : v6PayloadLength b = 0 ∧ v6NextHeader b = nhHopByHop ∧ v6ValidJumboField b = none
  · exfalso
    unfold ipv6Walk at h
    simp only [eq_true hc, ↓reduceIte] at h
    repeat' split at h
    all_goals simp at h
  · unfold ipv6Walk at h ⊢
    simp only [eq_false hc, ↓reduceIte] at h ⊢
    exact walkChain_cfg_frag cfg _ _ _ _ _ _ _ _ h

/-- The early Hop-by-Hop check is the same under every node, where `C` finds none. -/
theorem early_cfg (cfg : Ipv6Config) (b : Bytes)
    (hearly : v6EarlyHbhError Ipv6Walk.C b = none) :
    v6EarlyHbhError cfg b = none := by
  unfold v6EarlyHbhError at hearly ⊢
  by_cases hcond : v6PayloadLength b = 0 ∧ v6NextHeader b = nhHopByHop ∧
      b.length ≥ 48 + 8 * byteAt b 41
  · simp only [eq_true hcond, ↓reduceIte] at hearly ⊢
    rw [walkOptions_cfg cfg true 40 0 42 _ hearly]
    exact hearly
  · simp only [eq_false hcond, ↓reduceIte]

/-- A fragment packet, whose `C` walk ends at its fragment data, means the same
under every node `cfg` and breaks no rule a node must reject for. -/
theorem fragment_packet_cfg (cfg : Ipv6Config) (b : Bytes) (q : Nat)
    (h40 : 40 ≤ b.length) (hfit : 40 + v6PacketPayloadLength b ≤ b.length) (hv : v6Version b = 6)
    (hres : (ipv6Walk Ipv6Walk.C b).result = .ok (.fragmentData q))
    (hearly : v6EarlyHbhError Ipv6Walk.C b = none) :
    ipv6Meaning cfg b = ipv6Meaning Ipv6Walk.C b ∧ ¬ Ipv6MustReject cfg b := by
  obtain ⟨hex, hres', hsoft⟩ := ipv6Walk_cfg cfg b q hres
  constructor
  · have hres_eq : (ipv6Walk cfg b).result = (ipv6Walk Ipv6Walk.C b).result :=
      hres'.trans hres.symm
    unfold ipv6Meaning
    simp only [hres_eq, hex]
  · rintro ⟨e, he, hm⟩
    cases e
    case truncated =>
      simp only [Ipv6HasError] at he
      rcases he with h | ⟨-, -, h⟩ <;> omega
    case badVersion =>
      simp only [Ipv6HasError] at he
      exact he.2 hv
    all_goals
      simp only [Ipv6HasError] at he
      obtain ⟨-, -, h3⟩ := he
      rcases h3 with h3 | ⟨-, h5⟩
      · rw [early_cfg cfg b hearly] at h3
        simp at h3
      · rcases h5 with h5 | ⟨es, hes, -⟩
        · have h6 := hsoft _ h5
          simp [h6] at hm
        · rw [hres'] at hes
          simp at hes

#print axioms Ipv6FragmentCfg.walkOptions_cfg
#print axioms Ipv6FragmentCfg.walkChain_cfg_frag
#print axioms Ipv6FragmentCfg.fragment_packet_cfg

end Ipv6FragmentCfg
