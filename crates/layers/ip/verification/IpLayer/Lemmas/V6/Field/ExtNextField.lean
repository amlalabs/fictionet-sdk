import IpLayer.Lemmas.V6.Base.ForUs6Loop
import Ipv6Walk.Passes
import Ipv6Walk.Constants

/-! # IP layer proofs: V6 Field

This file: `frag_nonatom_not_upper`, `walkChain_upper_pos_le`, `walkChain_unrecognized_of_upper`, `walkOptions_congr_opt`, `passes_other_config`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6
open scoped Classical

theorem frag_nonatom_not_upper {e : Ipv6ExtEntry} {s errs : List Ipv6Error} {pos pr at_ : Nat}
    (h : (if errs = [] then ({ exts := [e], soft := s, result := Except.ok (.fragmentData (pos + 8)) } : ChainWalk)
      else ({ exts := [], soft := s, result := Except.error errs } : ChainWalk)).result = .ok (.upper pr at_)) : False := by
  by_cases he : errs = []
  · rw [v6_if_t he] at h; cases h
  · rw [v6_if_f he] at h; cases h

/-! ## Tracking `h.field` through `ipv6.decode` for `Refused.Protocol` (`HandBack6`) -/

private theorem walkChain_upper_pos_le :
    ∀ (l : Bytes) (pl nh nhPos pos basePl : Nat) (fromHdr : Bool) (pr at_ : Nat),
      (walkChain Ipv6Walk.C pl nh nhPos fromHdr pos l basePl).result = .ok (.upper pr at_) →
      pos ≤ at_ := by
  intro l
  refine v6_bytes_strong_rec (P := fun l => ∀ (pl nh nhPos pos basePl : Nat) (fromHdr : Bool) (pr at_ : Nat),
      (walkChain Ipv6Walk.C pl nh nhPos fromHdr pos l basePl).result = .ok (.upper pr at_) →
      pos ≤ at_) (fun l ih => ?_) l
  intro pl nh nhPos pos basePl fromHdr pr at_ hr
  rw [walkChain.eq_def] at hr
  by_cases c1 : nh = nhNoNext
  · rw [v6_if_t c1] at hr; cases hr
  rw [v6_if_f c1] at hr
  by_cases c2 : nh = nhHopByHop ∧ ¬ fromHdr
  · rw [v6_if_t c2] at hr; cases hr
  rw [v6_if_f c2] at hr
  by_cases c3 : nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting
  · rw [v6_if_t c3] at hr
    by_cases hl2 : l.length < 2
    · rw [v6_if_t hl2] at hr; cases hr
    rw [v6_if_f hl2] at hr
    by_cases hfit : 8 + 8 * byteAt l 1 ≤ l.length
    · rw [v6_dif_t hfit] at hr
      by_cases h43 : nh = nhRouting
      · rw [v6_if_t h43] at hr
        by_cases hsl : byteAt (slice l 2 (8 + 8 * byteAt l 1 - 2)) 1 ≠ 0
        · rw [v6_if_t hsl] at hr; cases hr
        · rw [v6_if_f hsl] at hr
          have := ih (l.drop (8 + 8 * byteAt l 1)) (by simp [List.length_drop]; omega)
            pl (byteAt l 0) pos (pos + (8 + 8 * byteAt l 1)) basePl false pr at_ hr
          omega
      · rw [v6_if_f h43] at hr; dsimp only at hr
        cases hws : (walkOptions Ipv6Walk.C (decide (nh = nhHopByHop)) pos basePl (pos + 2)
            (slice l 2 (8 + 8 * byteAt l 1 - 2))).stop with
        | some _ => rw [hws] at hr; cases hr
        | none =>
          rw [hws] at hr
          have := ih (l.drop (8 + 8 * byteAt l 1)) (by simp [List.length_drop]; omega)
            pl (byteAt l 0) pos (pos + (8 + 8 * byteAt l 1)) basePl false pr at_ hr
          omega
    · rw [v6_dif_f hfit] at hr; cases hr
  rw [v6_if_f c3] at hr
  by_cases c4 : nh = nhFragment
  · rw [v6_if_t c4] at hr
    by_cases hpl : pl > 65535
    · rw [v6_if_t hpl] at hr; cases hr
    rw [v6_if_f hpl] at hr
    by_cases hl8 : l.length < 8
    · rw [v6_dif_t hl8] at hr; cases hr
    rw [v6_dif_f hl8] at hr
    by_cases h00 : be16 l 2 / 8 = 0 ∧ byteAt l 0 = nhHopByHop
    · rw [v6_if_t h00] at hr; cases hr
    rw [v6_if_f h00] at hr
    by_cases hatom : be16 l 2 / 8 = 0 ∧ ¬ be16 l 2 % 2 = 1
    · rw [v6_if_t hatom] at hr
      have := ih (l.drop 8) (by simp [List.length_drop]; omega)
        pl (byteAt l 0) pos (pos + 8) basePl false pr at_ hr
      omega
    · rw [v6_if_f hatom] at hr
      exact (frag_nonatom_not_upper hr).elim
  rw [v6_if_f c4] at hr
  by_cases c5 : nh = nhAuth
  · rw [v6_if_t c5] at hr
    cases h : (ahMeaning true l).isSome <;> simp [h, Ipv6Walk.C] at hr
  rw [v6_if_f c5] at hr
  by_cases c6 : nh = 50
  · rw [v6_if_t c6] at hr
    cases h : (espMeaning l).isSome <;> simp [h, Ipv6Walk.C] at hr
  rw [v6_if_f c6] at hr
  have recognized : ¬ ((nh = nhAuth ∨ nh = 50) ∧ ¬ Ipv6Walk.C.recognizesUpper nh = true) := fun other => other.2 rfl
  rw [v6_if_f recognized] at hr
  have hrec : nh = nhIcmpv6 ∨ Ipv6Walk.C.recognizesUpper nh = true := Or.inr rfl
  rw [v6_if_t hrec] at hr
  injection hr with h1; injection h1 with _ h2; omega

theorem walkChain_unrecognized_of_upper (cfg : Ipv6Config) (pr : Nat)
    (hpr58 : pr ≠ 58) (hpr50 : pr ≠ 50) (hpr51 : pr ≠ 51)
    (hup : cfg.recognizesUpper pr = false) :
    ∀ (l : Bytes) (pl nh nhPos pos basePl : Nat) (fromHdr : Bool),
      (walkChain Ipv6Walk.C pl nh nhPos fromHdr pos l basePl).result = .ok (.upper pr pos) →
      (walkChain cfg pl nh nhPos fromHdr pos l basePl).result = .error [.nextHeaderUnrecognized nhPos] := by
  intro l pl nh nhPos pos basePl fromHdr hres
  rw [walkChain.eq_def] at hres ⊢
  by_cases h59 : nh = nhNoNext
  · rw [v6_if_t h59] at hres; cases hres
  rw [v6_if_f h59] at hres ⊢
  by_cases h0f : nh = nhHopByHop ∧ ¬ fromHdr
  · rw [v6_if_t h0f] at hres; cases hres
  rw [v6_if_f h0f] at hres ⊢
  by_cases hext : nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting
  · exfalso
    rw [v6_if_t hext] at hres
    by_cases hl2 : l.length < 2
    · rw [v6_if_t hl2] at hres; cases hres
    rw [v6_if_f hl2] at hres
    by_cases hfit : 8 + 8 * byteAt l 1 ≤ l.length
    · rw [v6_dif_t hfit] at hres
      by_cases h43 : nh = nhRouting
      · rw [v6_if_t h43] at hres
        by_cases hsl : byteAt (slice l 2 (8 + 8 * byteAt l 1 - 2)) 1 ≠ 0
        · rw [v6_if_t hsl] at hres; cases hres
        · rw [v6_if_f hsl] at hres
          have := walkChain_upper_pos_le _ _ _ _ _ _ _ _ _ hres; omega
      · rw [v6_if_f h43] at hres; dsimp only at hres
        cases hws : (walkOptions Ipv6Walk.C (decide (nh = nhHopByHop)) pos basePl (pos + 2)
            (slice l 2 (8 + 8 * byteAt l 1 - 2))).stop with
        | some _ => rw [hws] at hres; cases hres
        | none =>
          rw [hws] at hres
          have := walkChain_upper_pos_le _ _ _ _ _ _ _ _ _ hres; omega
    · rw [v6_dif_f hfit] at hres; cases hres
  rw [v6_if_f hext] at hres ⊢
  by_cases h44 : nh = nhFragment
  · exfalso
    rw [v6_if_t h44] at hres
    by_cases hpl : pl > 65535
    · rw [v6_if_t hpl] at hres; cases hres
    rw [v6_if_f hpl] at hres
    by_cases hl8 : l.length < 8
    · rw [v6_dif_t hl8] at hres; cases hres
    rw [v6_dif_f hl8] at hres
    by_cases h00 : be16 l 2 / 8 = 0 ∧ byteAt l 0 = nhHopByHop
    · rw [v6_if_t h00] at hres; cases hres
    rw [v6_if_f h00] at hres
    by_cases hatom : be16 l 2 / 8 = 0 ∧ ¬ be16 l 2 % 2 = 1
    · rw [v6_if_t hatom] at hres
      have := walkChain_upper_pos_le _ _ _ _ _ _ _ _ _ hres; omega
    · rw [v6_if_f hatom] at hres
      exact frag_nonatom_not_upper hres
  rw [v6_if_f h44] at hres ⊢
  by_cases h51 : nh = nhAuth
  · rw [v6_if_t h51] at hres; cases h : (ahMeaning true l).isSome <;> simp [h, Ipv6Walk.C] at hres
  rw [v6_if_f h51] at hres ⊢
  by_cases h50 : nh = 50
  · rw [v6_if_t h50] at hres; cases h : (espMeaning l).isSome <;> simp [h, Ipv6Walk.C] at hres
  rw [v6_if_f h50] at hres ⊢
  have recognized : ¬ ((nh = nhAuth ∨ nh = 50) ∧ ¬ Ipv6Walk.C.recognizesUpper nh = true) := fun other => other.2 rfl
  have plain : ¬ ((nh = nhAuth ∨ nh = 50) ∧ ¬ cfg.recognizesUpper nh = true) := fun other => other.1.elim h51 h50
  rw [v6_if_f recognized] at hres
  rw [v6_if_f plain]
  have hrec_c : nh = nhIcmpv6 ∨ Ipv6Walk.C.recognizesUpper nh = true := Or.inr rfl
  rw [v6_if_t hrec_c] at hres
  injection hres with h1; injection h1 with hpr_eq _
  subst hpr_eq
  have hne58 : nh ≠ nhIcmpv6 := hpr58
  have hnot_rec : ¬ (nh = nhIcmpv6 ∨ cfg.recognizesUpper nh = true) := by simp [hne58, hup]
  rw [v6_if_f hnot_rec]

theorem walkOptions_congr_opt (cfg1 cfg2 : Ipv6Config)
    (hopt : ∀ n, cfg1.recognizesOption n = cfg2.recognizesOption n)
    (isHbh : Bool) (hdrPos basePl pos : Nat) (b : Bytes) :
    walkOptions cfg1 isHbh hdrPos basePl pos b = walkOptions cfg2 isHbh hdrPos basePl pos b := by
  refine v6_bytes_strong_rec (P := fun b => ∀ pos,
      walkOptions cfg1 isHbh hdrPos basePl pos b = walkOptions cfg2 isHbh hdrPos basePl pos b) ?_ b pos
  intro b ih pos
  rw [walkOptions.eq_def, walkOptions.eq_def]
  cases b with
  | nil => rfl
  | cons t rest =>
    dsimp only
    by_cases ht0 : t.toNat = 0
    · simp only [ht0, ↓reduceIte]; rw [ih rest (by simp)]
    · simp only [ht0, ↓reduceIte]
      cases rest with
      | nil => rfl
      | cons len data =>
        dsimp only
        by_cases hgt : len.toNat > data.length
        · simp only [hgt, ↓reduceIte]
        · simp only [hgt, ↓reduceIte]
          have hrec := ih (data.drop len.toNat) (by simp; omega) (pos + 2 + len.toNat)
          simp only [hrec, hopt]

/-- The headers a walk passes do not depend on the upper-layer protocols the node recognizes. -/
theorem passes_other_config {cfg cfg' : Ipv6Config} (same : ∀ n, cfg'.recognizesOption n = cfg.recognizesOption n)
    {p : Slice U8} {bd : fictionet_proto_ip.ipv6.Bounds} {nx m : U8} {a b f named : Usize} {first last : Bool}
    (way : Ipv6Walk.Passes cfg p bd nx a f first m b named last) :
    Ipv6Walk.Passes cfg' p bd nx a f first m b named last := by
  induction way with
  | here => exact .here
  | extension kind ext _ ih =>
    have pass := ext.options_pass
    rw [← walkOptions_congr_opt cfg' cfg same] at pass
    exact .extension kind { ext with options_pass := pass } ih
  | atomic kind atom _ ih => exact .atomic kind atom ih

end IpLayerV6
