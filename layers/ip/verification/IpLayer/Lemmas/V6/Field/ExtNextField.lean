import IpLayer.Lemmas.V6.Base.ForUs6Loop
import Ipv6Walk.Constants

/-! # IP layer proofs: V6 Field

This file: `frag_nonatom_not_upper`, `walkChain_upper_pos_le`, `walkChain_unrecognized_of_upper`, `walkOptions_congr_opt`, `step_field_spec`, `walk_loop_field_unrec`. -/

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
    cases h : (ahMeaning true l).isSome <;> simp [h] at hr
  rw [v6_if_f c5] at hr
  by_cases c6 : nh = 50
  · rw [v6_if_t c6] at hr
    cases h : (espMeaning l).isSome <;> simp [h] at hr
  rw [v6_if_f c6] at hr
  have hrec : nh = nhIcmpv6 ∨ Ipv6Walk.C.recognizesUpper nh = true := Or.inr rfl
  rw [v6_if_t hrec] at hr
  injection hr with h1; injection h1 with _ h2; omega

private theorem walkChain_unrecognized_of_upper (cfg : Ipv6Config) (pr : Nat)
    (hpr58 : pr ≠ 58) (hpr50 : pr ≠ 50) (hpr51 : pr ≠ 51)
    (hup : ∀ n, cfg.recognizesUpper n = decide (n ≠ pr)) :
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
  · rw [v6_if_t h51] at hres; cases h : (ahMeaning true l).isSome <;> simp [h] at hres
  rw [v6_if_f h51] at hres ⊢
  by_cases h50 : nh = 50
  · rw [v6_if_t h50] at hres; cases h : (espMeaning l).isSome <;> simp [h] at hres
  rw [v6_if_f h50] at hres ⊢
  have hrec_c : nh = nhIcmpv6 ∨ Ipv6Walk.C.recognizesUpper nh = true := Or.inr rfl
  rw [v6_if_t hrec_c] at hres
  injection hres with h1; injection h1 with hpr_eq _
  subst hpr_eq
  have hne58 : nh ≠ nhIcmpv6 := hpr58
  have hnu : cfg.recognizesUpper nh = false := by rw [hup]; simp
  have hnot_rec : ¬ (nh = nhIcmpv6 ∨ cfg.recognizesUpper nh = true) := by simp [hne58, hnu]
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

section
open fictionet_proto_ip

/-- Direct recursive proof for `ipv6.step` + `ipv6.walk_loop` tracking `field`:
when `ipv6.walk fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p bd` returns `.Ok (.Upper pr at_, fld)` with `pr.val ≠ 58`,
`fld.val < bd.end.val` and `walkChain cfg' ... = .error [.nextHeaderUnrecognized fld.val]`. -/
theorem step_field_spec (p : Slice U8) (bd : ipv6.Bounds) (nx : U8) (a f : Usize) (fst : Bool)
    (hE : bd.end.val ≤ p.length) (h40 : 40 ≤ a.val) (hle : a.val ≤ bd.end.val)
    (hend : bd.end.val = 40 + bd.payload.val) (pr : U8) (hpr58 : pr.val ≠ 58)
    (cfg' : Ipv6Config)
    (hopt : ∀ n, cfg'.recognizesOption n = Ipv6Walk.C.recognizesOption n)
    (hup : ∀ n, cfg'.recognizesUpper n = decide (n ≠ pr.val)) :
    ipv6.step fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p bd nx a f fst ⦃ g =>
      Ipv6Walk.StepRel Ipv6Walk.C p bd (Ipv6Walk.WC Ipv6Walk.C p bd nx.val f.val fst a.val) a.val g ∧
      (∀ n' a' f', g = .Next n' a' f' → f'.val = a.val ∧
        (walkChain cfg' bd.payload.val nx.val f.val fst a.val (Ipv6Walk.seg (wire p.val) a.val bd.end.val) bd.base.val).result =
          (walkChain cfg' bd.payload.val n'.val f'.val false a'.val (Ipv6Walk.seg (wire p.val) a'.val bd.end.val) bd.base.val).result) ∧
      (∀ at_, g = .End (.Upper pr at_) →
        (walkChain cfg' bd.payload.val nx.val f.val fst a.val (Ipv6Walk.seg (wire p.val) a.val bd.end.val) bd.base.val).result =
          .error [.nextHeaderUnrecognized f.val]) ⦄ := by
  have hs := Ipv6Walk.step_spec Ipv6Walk.receiver_represents Ipv6Walk.receiver_upper p bd nx a f fst hE h40 hle hend
  obtain ⟨g, hg, hrel⟩ := ok_of_spec hs
  rw [hg, WP.spec_ok]
  refine ⟨hrel, ?_, ?_⟩
  · intro n' a' f' hgn
    subst hgn
    obtain ⟨here, ⟨named, ext⟩ | ⟨named, atom⟩⟩ :=
      Ipv6Walk.step_shows Ipv6Walk.receiver_represents p bd nx a f fst hE hle hg
    all_goals subst f'
    · have pass := ext.options_pass
      rw [← walkOptions_congr_opt cfg' Ipv6Walk.C hopt] at pass
      have same : Ipv6Walk.ExtensionProps cfg' p bd nx n' a a' := { ext with options_pass := pass }
      exact ⟨rfl, (Ipv6Walk.walk_past_extension hE named same f.val).1⟩
    · rw [named]
      exact ⟨rfl, (Ipv6Walk.walk_past_atomic (cfg := cfg') hE atom f.val fst).1⟩
  · intro at_ hge
    subst hge
    have hwc_ok : (walkChain Ipv6Walk.C bd.payload.val nx.val f.val fst a.val
        (Ipv6Walk.seg (wire p.val) a.val bd.end.val) bd.base.val).result = .ok (.upper pr.val at_.val) := by
      simpa [wire, Ipv6Walk.StepRel, Ipv6Walk.WC, Ipv6Walk.tailSpec] using hrel
    obtain ⟨rfl, rfl, not_esp, not_ah⟩ :=
      Ipv6Walk.step_shows Ipv6Walk.receiver_represents p bd nx a f fst hE hle hg
    exact walkChain_unrecognized_of_upper cfg' _ hpr58 not_esp not_ah hup _ _ _ _ _ _ _ hwc_ok

theorem walk_loop_field_unrec (p : Slice U8) (bd : ipv6.Bounds) (hE : bd.end.val ≤ p.length)
    (hend : bd.end.val = 40 + bd.payload.val) (pr : U8) (hpr58 : pr.val ≠ 58)
    (cfg' : Ipv6Config)
    (hopt : ∀ n, cfg'.recognizesOption n = Ipv6Walk.C.recognizesOption n)
    (hup : ∀ n, cfg'.recognizesUpper n = decide (n ≠ pr.val)) :
    ∀ n (going : ipv6.Step) (nx : U8) (a f : Usize) (fst : Bool),
      bd.end.val - a.val ≤ n → 40 ≤ a.val → a.val ≤ bd.end.val → f.val < bd.end.val →
      Ipv6Walk.StepRel Ipv6Walk.C p bd (Ipv6Walk.WC Ipv6Walk.C p bd nx.val f.val fst a.val) a.val going →
      (∀ n' a' f', going = .Next n' a' f' → f'.val = a.val ∧
        (walkChain cfg' bd.payload.val nx.val f.val fst a.val (Ipv6Walk.seg (wire p.val) a.val bd.end.val) bd.base.val).result =
          (walkChain cfg' bd.payload.val n'.val f'.val false a'.val (Ipv6Walk.seg (wire p.val) a'.val bd.end.val) bd.base.val).result) →
      (∀ at_, going = .End (.Upper pr at_) →
        (walkChain cfg' bd.payload.val nx.val f.val fst a.val (Ipv6Walk.seg (wire p.val) a.val bd.end.val) bd.base.val).result =
          .error [.nextHeaderUnrecognized f.val]) →
      ipv6.walk_loop fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes going p bd nx a f fst ⦃ r =>
        ∀ at_, r.2 = .End (.Upper pr at_) →
          r.1.val < bd.end.val ∧
          (walkChain cfg' bd.payload.val nx.val f.val fst a.val
            (Ipv6Walk.seg (wire p.val) a.val bd.end.val) bd.base.val).result =
            .error [.nextHeaderUnrecognized r.1.val] ⦄ := by
  intro n
  induction n with
  | zero =>
    intro going nx a f fst hn h40 hle hf hrel hnext hend_u
    cases going with
    | Next _ _ _ => simp only [Ipv6Walk.StepRel] at hrel; omega
    | End t =>
      rw [ipv6.walk_loop, WP.spec_ok]
      intro at_ ht; injection ht with ht; subst ht
      exact ⟨hf, hend_u at_ rfl⟩
    | Refused _ => rw [ipv6.walk_loop, WP.spec_ok]; intro _ h; cases h
  | succ n ih =>
    intro going nx a f fst hn h40 hle hf hrel hnext hend_u
    cases going with
    | Next n' a' f' =>
      obtain ⟨hlt, hle', _, _⟩ := hrel
      obtain ⟨hf'eq, hwc_step⟩ := hnext n' a' f' rfl
      rw [ipv6.walk_loop]
      apply WP.spec_bind (step_field_spec p bd n' a' f' false hE (by omega) hle' hend pr hpr58 cfg' hopt hup)
      intro g ⟨hgrel, hgnext, hgend⟩
      have hrec := ih g n' a' f' false (by omega) (by omega) hle' (by omega) hgrel hgnext hgend
      apply WP.spec_mono hrec
      intro r hr at_ hat
      obtain ⟨hr1, hr2⟩ := hr at_ hat
      exact ⟨hr1, hwc_step.trans hr2⟩
    | End t =>
      rw [ipv6.walk_loop, WP.spec_ok]
      intro at_ ht; injection ht with ht; subst ht
      exact ⟨hf, hend_u at_ rfl⟩
    | Refused _ => rw [ipv6.walk_loop, WP.spec_ok]; intro _ h; cases h

end

end IpLayerV6
