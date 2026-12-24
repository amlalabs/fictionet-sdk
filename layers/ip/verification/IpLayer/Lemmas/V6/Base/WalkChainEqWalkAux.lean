import IpLayer.Lemmas.V6.Base.WalkOptions
import IpLayer.Effect.Constants
import IpLayer.Lemmas.V6.Base.WalkChainOptionLimits

/-! # IPv6 receive, rejection, ICMPv6, and refusal of the IP layer against `rfc/ip`

This file: `WalkAgrees`, `walkChain_eq_walk_aux`, `walkChain_to_walkFrom`, `chainUpperAt_bounds`, `chainUpper_of_chainUpperAt`, `has_fragment_header_loop_spec`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6
open scoped Classical

/-! ## Bridge between `walkChain` (`Ipv6Walk.C`) and `walkFrom` (`hostOf`) -/

/-- An error `walkChain` can find in a packet whose RFC walk ends at a Fragment header: one it passes
over, or one of that fragment itself, at an octet of a payload of at most 65,535. -/
def FragmentError : Ipv6Error → Prop
  | .padNonzero _ | .optionFormat _ | .firstFragmentIncomplete | .fragmentMisaligned => True
  | .fragmentTooLong position => position ≤ 65575
  | _ => False

/-- An error of an option that the walk passes over (RFC 8200 4.2 makes both a rule for the sender). -/
def PassedOver (e : Ipv6Error) : Prop := (∃ k, e = .padNonzero k) ∨ ∃ k, e = .optionFormat k

/-- The IPv6 walk `cw` of a packet and the RFC walk `wk` of it agree on every
outcome: the same upper layer, IPsec as an upper layer, no next header, a
Fragment header, and on an error only IPsec can be the RFC walk's upper layer.
At a Fragment header the errors are `FragmentError`s, and at No Next Header those the walk passes over. -/
structure WalkAgrees (cw : ChainWalk) (wk : Walk) : Prop where
  upper : (∀ pr at_, cw.result = .ok (.upper pr at_) → wk = .upper pr at_)
  ipsec : (∀ pr at_, cw.result = .ok (.ipsec pr at_) → (pr = 50 ∨ pr = 51) ∧ wk = .upper pr at_)
  no_next : (∀ at_, cw.result = .ok (.noNext at_) → wk = .noNext)
  fragment : (∀ at_, cw.result = .ok (.fragmentData at_) → ∃ pos' fld', wk = .fragment pos' fld')
  error : (∀ errs, cw.result = .error errs → ∀ pr at_, wk = .upper pr at_ → pr = 50 ∨ pr = 51)
  fragment_error : ∀ pos' fld', wk = .fragment pos' fld' →
    ∀ e, (e ∈ cw.soft ∨ ∃ es, cw.result = .error es ∧ e ∈ es) → FragmentError e
  no_next_error : wk = .noNext → ∀ e, (e ∈ cw.soft ∨ ∃ es, cw.result = .error es ∧ e ∈ es) → PassedOver e

private theorem walkChain_eq_walk_aux (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (p : Bytes) (hfit : limit6 p ≤ p.length)
    (hno_mj : ¬ (v6PayloadLength p = 0 ∧ v6NextHeader p = nhHopByHop ∧ v6ValidJumboField p = none)) :
    ∀ (fuel nh nhPos pos : Nat) (first : Bool),
      40 ≤ pos → pos ≤ limit6 p → limit6 p - pos < fuel →
      (first = true → nh = v6NextHeader p ∧ pos = 40) →
      walkChainOptionLimit Ipv6Walk.C 8 (payloadLength6 p) nh nhPos first pos
        (Ipv6Walk.seg p pos (limit6 p)) (v6PayloadLength p) = none →
      WalkAgrees
        (walkChain Ipv6Walk.C (payloadLength6 p) nh nhPos first pos (Ipv6Walk.seg p pos (limit6 p)) (v6PayloadLength p))
        (walk (hostOf c e4 e6 g4 g6) p (limit6 p) (multicast6 (destination6 p)) fuel nh pos nhPos first) := by
  intro fuel
  induction fuel with
  | zero => intro nh nhPos pos first _ _ h _ _; omega
  | succ f ih =>
    intro nh nhPos pos first hpos40 hposle hfuel hfirst hlim
    have hseglen : (Ipv6Walk.seg p pos (limit6 p)).length = limit6 p - pos :=
      Ipv6Walk.seg_length p pos (limit6 p) hfit
    have hseg_b : ∀ k, pos + k < limit6 p → byteAt (Ipv6Walk.seg p pos (limit6 p)) k = byteAt p (pos + k) :=
      fun k hk => by rw [Ipv6Walk.byteAt_seg p pos (limit6 p) k]; simp [hk]
    rw [walkChain.eq_def, walk]
    by_cases h59 : nh = 59
    · have hc : nh = nhNoNext := h59
      rw [v6_if_t hc, v6_if_t h59]
      refine
        { upper := fun _ _ h => (by cases h)
          ipsec := fun _ _ h => (by cases h)
          no_next := fun _ _ => rfl
          fragment := fun _ h => (by cases h)
          error := fun _ h => (by cases h)
          fragment_error := fun _ _ h => (by cases h)
          no_next_error := fun _ _ he => (by
            rcases he with he | ⟨_, h, _⟩
            · cases he
            · cases h) }
    · have hne59 : nh ≠ nhNoNext := h59
      rw [v6_if_f hne59, v6_if_f h59]
      by_cases h0f : nh = 0 ∧ first = false
      · have hc : nh = nhHopByHop ∧ ¬ first = true := ⟨h0f.1, by simp [h0f.2]⟩
        rw [v6_if_t hc, v6_if_t h0f]
        refine
          { upper := fun _ _ h => (by cases h)
            ipsec := fun _ _ h => (by cases h)
            no_next := fun _ h => (by cases h)
            fragment := fun _ h => (by cases h)
            error := fun _ _ _ _ h => (by cases h)
            fragment_error := fun _ _ h => (by cases h)
            no_next_error := fun h => (by cases h) }
      · have hnc0f : ¬ (nh = nhHopByHop ∧ ¬ first = true) := by
          intro ⟨a, b⟩; apply h0f; exact ⟨a, Bool.eq_false_iff.mpr b⟩
        rw [v6_if_f hnc0f, v6_if_f h0f]
        by_cases h44 : nh = 44
        · have hc44 : nh = nhFragment := h44
          have hne_ext : ¬ (nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting) := by
            unfold nhHopByHop nhDestination nhRouting; omega
          rw [v6_if_f hne_ext, v6_if_t hc44, v6_if_t h44]
          by_cases hpl : payloadLength6 p > 65535
          · rw [v6_if_t hpl, v6_if_t hpl]
            refine
              { upper := fun _ _ h => (by cases h)
                ipsec := fun _ _ h => (by cases h)
                no_next := fun _ h => (by cases h)
                fragment := fun _ h => (by cases h)
                error := fun _ _ _ _ h => (by cases h)
                fragment_error := fun _ _ h => (by cases h)
                no_next_error := fun h => (by cases h) }
          · rw [v6_if_f hpl, v6_if_f hpl]
            by_cases hlt8 : (Ipv6Walk.seg p pos (limit6 p)).length < 8
            · have hlt8' : limit6 p < pos + 8 := by omega
              rw [v6_dif_t hlt8, v6_if_t hlt8']
              refine
                { upper := fun _ _ h => (by cases h)
                  ipsec := fun _ _ h => (by cases h)
                  no_next := fun _ h => (by cases h)
                  fragment := fun _ h => (by cases h)
                  error := fun _ _ _ _ h => (by cases h)
                  fragment_error := fun _ _ h => (by cases h)
                  no_next_error := fun h => (by cases h) }
            · have hge8 : ¬ limit6 p < pos + 8 := by omega
              have hbe2 : be16 (Ipv6Walk.seg p pos (limit6 p)) 2 = be16 p (pos + 2) := by
                rw [Ipv6Walk.be16_eq, Ipv6Walk.be16_eq, hseg_b 2 (by omega), hseg_b 3 (by omega)]
              have hb0 : byteAt (Ipv6Walk.seg p pos (limit6 p)) 0 = byteAt p pos := hseg_b 0 (by omega)
              rw [v6_dif_f hlt8, v6_if_f hge8]; dsimp only; rw [hbe2, hb0]
              by_cases h00 : be16 p (pos + 2) / 8 = 0 ∧ byteAt p pos = 0
              · have h00' : be16 p (pos + 2) / 8 = 0 ∧ byteAt p pos = nhHopByHop := h00
                rw [v6_if_t h00', v6_if_t h00]
                refine
                  { upper := fun _ _ h => (by cases h)
                    ipsec := fun _ _ h => (by cases h)
                    no_next := fun _ h => (by cases h)
                    fragment := fun _ h => (by cases h)
                    error := fun _ _ _ _ h => (by cases h)
                    fragment_error := fun _ _ h => (by cases h)
                    no_next_error := fun h => (by cases h) }
              · have hnc00 : ¬ (be16 p (pos + 2) / 8 = 0 ∧ byteAt p pos = nhHopByHop) := h00
                rw [v6_if_f hnc00, v6_if_f h00]
                by_cases hatom : be16 p (pos + 2) / 8 = 0 ∧ ¬ (be16 p (pos + 2) % 2 = 1)
                · have hatom_w : be16 p (pos + 2) / 8 = 0 ∧ be16 p (pos + 2) % 2 = 0 := ⟨hatom.1, by omega⟩
                  rw [v6_if_t hatom, v6_if_t hatom_w]
                  have hdrop8 : (Ipv6Walk.seg p pos (limit6 p)).drop 8 = Ipv6Walk.seg p (pos + 8) (limit6 p) :=
                    Ipv6Walk.seg_drop p pos (limit6 p) 8
                  have hlim' : walkChainOptionLimit Ipv6Walk.C 8 (payloadLength6 p) (byteAt p pos) pos false (pos + 8)
                      (Ipv6Walk.seg p (pos + 8) (limit6 p)) (v6PayloadLength p) = none := by
                    rw [walkChainOptionLimit.eq_def, v6_if_f hne59, v6_if_f hnc0f, v6_if_f hne_ext, v6_if_t hc44,
                      v6_if_f hpl, v6_dif_f hlt8] at hlim
                    dsimp only at hlim
                    rw [hbe2, hb0, v6_if_f hnc00, v6_if_t hatom, hdrop8] at hlim
                    exact hlim
                  rw [hdrop8]
                  exact { (ih (byteAt p pos) pos (pos + 8) false (by omega) (by omega) (by omega) (fun h => by cases h) hlim') with }
                · have hnot_atom_w : ¬ (be16 p (pos + 2) / 8 = 0 ∧ be16 p (pos + 2) % 2 = 0) := by
                    intro ⟨a, b⟩; exact hatom ⟨a, by omega⟩
                  rw [v6_if_f hatom, v6_if_f hnot_atom_w]
                  by_cases herrs : ((if be16 p (pos + 2) % 2 = 1 ∧ ((Ipv6Walk.seg p pos (limit6 p)).length - 8) % 8 ≠ 0 then [Ipv6Error.fragmentMisaligned] else []) ++
                      (if (pos - 40) + 8 * (be16 p (pos + 2) / 8) + ((Ipv6Walk.seg p pos (limit6 p)).length - 8) > 65535 then [Ipv6Error.fragmentTooLong (pos + 2)] else [])) = []
                  · rw [v6_if_t herrs]
                    refine
                      { upper := fun _ _ h => (by cases h)
                        ipsec := fun _ _ h => (by cases h)
                        no_next := fun _ h => (by cases h)
                        fragment := fun _ _ => ⟨pos, nhPos, rfl⟩
                        error := fun _ h => (by cases h)
                        fragment_error := fun _ _ _ e he => (by
                          rcases he with he | ⟨_, h, _⟩
                          · split at he
                            · rw [List.mem_singleton.mp he]; trivial
                            · cases he
                          · cases h)
                        no_next_error := fun h => (by cases h) }
                  · rw [v6_if_f herrs]
                    refine
                      { upper := fun _ _ h => (by cases h)
                        ipsec := fun _ _ h => (by cases h)
                        no_next := fun _ h => (by cases h)
                        fragment := fun _ h => (by cases h)
                        error := fun _ _ _ _ h => (by cases h)
                        fragment_error := fun _ _ _ e he => (by
                          rcases he with he | ⟨_, h, he⟩
                          · split at he
                            · rw [List.mem_singleton.mp he]; trivial
                            · cases he
                          · cases h
                            rcases List.mem_append.mp he with he | he <;> split at he
                            · rw [List.mem_singleton.mp he]; trivial
                            · cases he
                            · rw [List.mem_singleton.mp he]
                              show pos + 2 ≤ 65575
                              unfold limit6 at hge8; omega
                            · cases he)
                        no_next_error := fun h => (by cases h) }
        · rw [v6_if_f h44]
          by_cases hext : nh = 0 ∨ nh = 60 ∨ nh = 43
          · have hcext : nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting := by
              unfold nhHopByHop nhDestination nhRouting; omega
            have hmj_f : ¬ (first = true ∧ nh = 0 ∧ v6PayloadLength p = 0 ∧ (validJumbo6 p).isNone = true) := by
              intro ⟨hf1, hnh0, hpl0, hvj⟩
              have hvj' : v6ValidJumboField p = none := by
                unfold validJumbo6 at hvj
                cases hv : v6ValidJumboField p with
                | none => rfl
                | some x => simp [hv] at hvj
              have hnhp : v6NextHeader p = nhHopByHop := by rw [← (hfirst hf1).1, hnh0]; rfl
              exact hno_mj ⟨hpl0, hnhp, hvj'⟩
            have hmj_b : ¬ ((first && (nh == 0) && (v6PayloadLength p == 0) && (validJumbo6 p).isNone) = true) := by
              intro h; simp only [Bool.and_eq_true, beq_iff_eq] at h
              exact hmj_f ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
            rw [v6_if_t hcext, v6_if_t hext]
            have hmj_b' : (first && (nh == 0) && (v6PayloadLength p == 0) && (validJumbo6 p).isNone) = false := Bool.eq_false_iff.mpr hmj_b
            simp only [hmj_b', Bool.false_eq_true, ↓reduceIte]
            by_cases hl2 : (Ipv6Walk.seg p pos (limit6 p)).length < 2
            · have hlt_len : limit6 p < pos + (8 + 8 * byteAt p (pos + 1)) := by omega
              rw [v6_if_t hl2, v6_if_t hlt_len]
              refine
                { upper := fun _ _ h => (by cases h)
                  ipsec := fun _ _ h => (by cases h)
                  no_next := fun _ h => (by cases h)
                  fragment := fun _ h => (by cases h)
                  error := fun _ _ _ _ h => (by split at h <;> cases h)
                  fragment_error := fun _ _ h => (by split at h <;> cases h)
                  no_next_error := fun h => (by split at h <;> cases h) }
            · rw [v6_if_f hl2]
              have hb1 : byteAt (Ipv6Walk.seg p pos (limit6 p)) 1 = byteAt p (pos + 1) := hseg_b 1 (by omega)
              by_cases hfit8 : 8 + 8 * byteAt (Ipv6Walk.seg p pos (limit6 p)) 1 ≤ (Ipv6Walk.seg p pos (limit6 p)).length
              · have hge8 : ¬ limit6 p < pos + (8 + 8 * byteAt p (pos + 1)) := by rw [hb1, hseglen] at hfit8; omega
                have hb0 : byteAt (Ipv6Walk.seg p pos (limit6 p)) 0 = byteAt p pos := hseg_b 0 (by omega)
                have hdrop_eq : (Ipv6Walk.seg p pos (limit6 p)).drop (8 + 8 * byteAt p (pos + 1)) =
                    Ipv6Walk.seg p (pos + (8 + 8 * byteAt p (pos + 1))) (limit6 p) :=
                  Ipv6Walk.seg_drop p pos (limit6 p) (8 + 8 * byteAt p (pos + 1))
                rw [v6_dif_t hfit8, v6_if_f hge8]; rw [hb1, hb0, hdrop_eq]
                by_cases h43 : nh = 43
                · have h43r : nh = nhRouting := h43
                  rw [v6_if_t h43r, v6_if_t h43]
                  have hsegL : byteAt (slice (Ipv6Walk.seg p pos (limit6 p)) 2 (8 + 8 * byteAt p (pos + 1) - 2)) 1 =
                      byteAt p (pos + 3) := by
                    rw [Ipv6Walk.slice_seg]; unfold Ipv6Walk.seg
                    rw [List.take_drop, List.drop_drop, List.take_take,
                      show min (pos + (2 + (8 + 8 * byteAt p (pos + 1) - 2))) (limit6 p) =
                        pos + (8 + 8 * byteAt p (pos + 1)) by omega]
                    have := Ipv6Walk.byteAt_seg p (pos + 2) (pos + (8 + 8 * byteAt p (pos + 1))) 1
                    unfold Ipv6Walk.seg at this
                    rw [this]; simp [show pos + 2 + 1 < pos + (8 + 8 * byteAt p (pos + 1)) by omega]
                  rw [hsegL]
                  by_cases hsl0 : byteAt p (pos + 3) = 0
                  · have hne0 : ¬ byteAt p (pos + 3) ≠ 0 := not_not.mpr hsl0
                    have hlim' : walkChainOptionLimit Ipv6Walk.C 8 (payloadLength6 p) (byteAt p pos) pos false
                        (pos + (8 + 8 * byteAt p (pos + 1))) (Ipv6Walk.seg p (pos + (8 + 8 * byteAt p (pos + 1))) (limit6 p))
                        (v6PayloadLength p) = none := by
                      rw [walkChainOptionLimit.eq_def, v6_if_f hne59, v6_if_f hnc0f, v6_if_t hcext, v6_if_f hl2,
                        v6_dif_t hfit8] at hlim
                      dsimp only at hlim
                      rw [hb1, hb0, hdrop_eq, v6_if_t h43r, hsegL, v6_if_f hne0] at hlim
                      exact hlim
                    rw [v6_if_f hne0, v6_if_t hsl0]
                    exact { (ih (byteAt p pos) pos (pos + (8 + 8 * byteAt p (pos + 1))) false
                      (by omega) (by omega) (by omega) (fun h => (by cases h)) hlim') with }
                  · rw [v6_if_t hsl0, v6_if_f hsl0]
                    refine
                      { upper := fun _ _ h => (by cases h)
                        ipsec := fun _ _ h => (by cases h)
                        no_next := fun _ h => (by cases h)
                        fragment := fun _ h => (by cases h)
                        error := fun _ _ _ _ h => (by cases h)
                        fragment_error := fun _ _ h => (by cases h)
                        no_next_error := fun h => (by cases h) }
                · have hne43 : nh ≠ nhRouting := h43
                  rw [v6_if_f hne43, v6_if_f h43]
                  have hcontent : slice (Ipv6Walk.seg p pos (limit6 p)) 2 (8 + 8 * byteAt p (pos + 1) - 2) =
                      Ipv6Walk.seg p (pos + 2) (pos + (8 + 8 * byteAt p (pos + 1))) := by
                    rw [Ipv6Walk.slice_seg]; unfold Ipv6Walk.seg
                    rw [List.take_drop, List.drop_drop, List.take_take]
                    congr 1; congr 1; omega
                  rw [hcontent]
                  have hbeqh : decide (nh = nhHopByHop) = (nh == 0) := by
                    unfold nhHopByHop; cases h : (nh == 0) <;> simp_all
                  rw [hbeqh]
                  have hopt_iff := walkOptions_ok_iff_options_ok c e4 e6 g4 g6 p (multicast6 (destination6 p)) (nh == 0)
                    pos (v6PayloadLength p) rfl (8 + 8 * byteAt p (pos + 1) - 2) (pos + 2)
                    (pos + (8 + 8 * byteAt p (pos + 1))) (by omega) (by omega) (by omega)
                  cases hws : (walkOptions Ipv6Walk.C (nh == 0) pos (v6PayloadLength p) (pos + 2)
                      (Ipv6Walk.seg p (pos + 2) (pos + (8 + 8 * byteAt p (pos + 1))))).stop with
                  | none =>
                    have hlim_step : optionLimitStop 8 (pos + 2) 0 0
                          (Ipv6Walk.seg p (pos + 2) (pos + (8 + 8 * byteAt p (pos + 1)))) = none ∧
                        walkChainOptionLimit Ipv6Walk.C 8 (payloadLength6 p) (byteAt p pos) pos false
                          (pos + (8 + 8 * byteAt p (pos + 1))) (Ipv6Walk.seg p (pos + (8 + 8 * byteAt p (pos + 1))) (limit6 p))
                          (v6PayloadLength p) = none := by
                      rw [walkChainOptionLimit.eq_def, v6_if_f hne59, v6_if_f hnc0f, v6_if_t hcext, v6_if_f hl2,
                        v6_dif_t hfit8] at hlim
                      dsimp only at hlim
                      rw [hb1, hb0, hdrop_eq, v6_if_f hne43, hcontent, hbeqh] at hlim
                      cases hopt_lim : optionLimitStop 8 (pos + 2) 0 0
                          (Ipv6Walk.seg p (pos + 2) (pos + (8 + 8 * byteAt p (pos + 1)))) with
                      | none =>
                        rw [hopt_lim, hws] at hlim
                        exact ⟨rfl, hlim⟩
                      | some at' =>
                        rw [hopt_lim, hws] at hlim
                        simp [optionErrorBefore] at hlim
                    have hok := hopt_iff.mp ⟨hws, hlim_step.1⟩
                    rw [hok]; dsimp only
                    have next := ih (byteAt p pos) pos (pos + (8 + 8 * byteAt p (pos + 1))) false
                      (by omega) (by omega) (by omega) (fun h => (by cases h)) hlim_step.2
                    exact { next with
                      fragment_error := fun a b ends e he => (by
                        rcases he with he | he
                        · rcases List.mem_append.mp he with he | he
                          · rcases walkOptions_soft_only _ _ _ _ _ _ _ (le_refl _) e he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> trivial
                          · exact next.fragment_error a b ends e (.inl he)
                        · exact next.fragment_error a b ends e (.inr he))
                      no_next_error := fun ends e he => (by
                        rcases he with he | he
                        · rcases List.mem_append.mp he with he | he
                          · exact walkOptions_soft_only _ _ _ _ _ _ _ (le_refl _) e he
                          · exact next.no_next_error ends e (.inl he)
                        · exact next.no_next_error ends e (.inr he)) }
                  | some err =>
                    have hnok : options (hostOf c e4 e6 g4 g6) p (multicast6 (destination6 p)) (nh == 0)
                        (8 + 8 * byteAt p (pos + 1) - 2) (pos + 2) (pos + (8 + 8 * byteAt p (pos + 1))) ≠ .ok :=
                      fun h => by rw [(hopt_iff.mpr h).1] at hws; cases hws
                    cases hw_opt : options (hostOf c e4 e6 g4 g6) p (multicast6 (destination6 p)) (nh == 0)
                        (8 + 8 * byteAt p (pos + 1) - 2) (pos + 2) (pos + (8 + 8 * byteAt p (pos + 1))) with
                    | ok => exact absurd hw_opt hnok
                    | discard =>
                      refine
                        { upper := fun _ _ h => (by cases h)
                          ipsec := fun _ _ h => (by cases h)
                          no_next := fun _ h => (by cases h)
                          fragment := fun _ h => (by cases h)
                          error := fun _ _ _ _ h => (by cases h)
                          fragment_error := fun _ _ h => (by cases h)
                          no_next_error := fun h => (by cases h) }
                    | problem _ _ =>
                      refine
                        { upper := fun _ _ h => (by cases h)
                          ipsec := fun _ _ h => (by cases h)
                          no_next := fun _ h => (by cases h)
                          fragment := fun _ h => (by cases h)
                          error := fun _ _ _ _ h => (by cases h)
                          fragment_error := fun _ _ h => (by cases h)
                          no_next_error := fun h => (by cases h) }
                    | malformed _ =>
                      refine
                        { upper := fun _ _ h => (by cases h)
                          ipsec := fun _ _ h => (by cases h)
                          no_next := fun _ h => (by cases h)
                          fragment := fun _ h => (by cases h)
                          error := fun _ _ _ _ h => (by cases h)
                          fragment_error := fun _ _ h => (by cases h)
                          no_next_error := fun h => (by cases h) }
              · have hlt8 : limit6 p < pos + (8 + 8 * byteAt p (pos + 1)) := by rw [hb1, hseglen] at hfit8; omega
                rw [v6_dif_f hfit8, v6_if_t hlt8]
                refine
                  { upper := fun _ _ h => (by cases h)
                    ipsec := fun _ _ h => (by cases h)
                    no_next := fun _ h => (by cases h)
                    fragment := fun _ h => (by cases h)
                    error := fun _ _ _ _ h => (by split at h <;> cases h)
                    fragment_error := fun _ _ h => (by split at h <;> cases h)
                    no_next_error := fun h => (by split at h <;> cases h) }
          · have hncext : ¬ (nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting) := by
              unfold nhHopByHop nhDestination nhRouting; omega
            have hnc44 : nh ≠ nhFragment := h44
            rw [v6_if_f hncext, v6_if_f hnc44, v6_if_f hext]
            by_cases h51 : nh = 51
            · have hc51 : nh = nhAuth := h51
              have hup51 : nh = 50 ∨ nh = 51 ∨ nh = 58 ∨ (hostOf c e4 e6 g4 g6).upper6 nh = true := Or.inr (Or.inl h51)
              rw [v6_if_t hc51, v6_if_t hup51]
              by_cases hah : (ahMeaning true (Ipv6Walk.seg p pos (limit6 p))).isSome = true
              · rw [v6_if_t hah]
                refine
                  { upper := fun _ _ h => (by cases h)
                    ipsec := fun pr at_ h => ?_
                    no_next := fun _ h => (by cases h)
                    fragment := fun _ h => (by cases h)
                    error := fun _ h => (by cases h)
                    fragment_error := fun _ _ h => (by cases h)
                    no_next_error := fun h => (by cases h) }
                injection h with h1; injection h1 with h2 h3; subst h2; subst h3
                exact ⟨Or.inr h51, rfl⟩
              · rw [v6_if_f hah]
                refine
                  { upper := fun _ _ h => (by cases h)
                    ipsec := fun _ _ h => (by cases h)
                    no_next := fun _ h => (by cases h)
                    fragment := fun _ h => (by cases h)
                    error := fun _ _ pr at_ h => ?_
                    fragment_error := fun _ _ h => (by cases h)
                    no_next_error := fun h => (by cases h) }
                injection h with h1 _; subst h1; exact Or.inr h51
            · have hnc51 : nh ≠ nhAuth := h51
              rw [v6_if_f hnc51]
              by_cases h50 : nh = 50
              · have hup50 : nh = 50 ∨ nh = 51 ∨ nh = 58 ∨ (hostOf c e4 e6 g4 g6).upper6 nh = true := Or.inl h50
                rw [v6_if_t h50, v6_if_t hup50]
                by_cases hesp : (espMeaning (Ipv6Walk.seg p pos (limit6 p))).isSome = true
                · rw [v6_if_t hesp]
                  refine
                    { upper := fun _ _ h => (by cases h)
                      ipsec := fun pr at_ h => ?_
                      no_next := fun _ h => (by cases h)
                      fragment := fun _ h => (by cases h)
                      error := fun _ h => (by cases h)
                      fragment_error := fun _ _ h => (by cases h)
                      no_next_error := fun h => (by cases h) }
                  injection h with h1; injection h1 with h2 h3; subst h2; subst h3
                  exact ⟨Or.inl h50, rfl⟩
                · rw [v6_if_f hesp]
                  refine
                    { upper := fun _ _ h => (by cases h)
                      ipsec := fun _ _ h => (by cases h)
                      no_next := fun _ h => (by cases h)
                      fragment := fun _ h => (by cases h)
                      error := fun _ _ pr at_ h => ?_
                      fragment_error := fun _ _ h => (by cases h)
                      no_next_error := fun h => (by cases h) }
                  injection h with h1 _; subst h1; exact Or.inl h50
              · rw [v6_if_f h50]
                have hup_t : (nh = 50 ∨ nh = 51 ∨ nh = 58 ∨ (hostOf c e4 e6 g4 g6).upper6 nh = true) := by
                  by_cases h58 : nh = 58
                  · exact Or.inr (Or.inr (Or.inl h58))
                  · right; right; right; simp [hostOf, RfcFormIpReading.ipHostOf, h58, h50, h51]
                have hrec_c : (nh = nhIcmpv6 ∨ Ipv6Walk.C.recognizesUpper nh = true) := Or.inr rfl
                rw [v6_if_t hrec_c, v6_if_t hup_t]
                refine
                  { upper := fun pr at_ h => ?_
                    ipsec := fun _ _ h => (by cases h)
                    no_next := fun _ h => (by cases h)
                    fragment := fun _ h => (by cases h)
                    error := fun _ h => (by cases h)
                    fragment_error := fun _ _ h => (by cases h)
                    no_next_error := fun h => (by cases h) }
                injection h with h1; injection h1 with h2 h3; subst h2; subst h3; rfl

theorem walkChain_to_walkFrom_of_limit (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (p : Bytes) (hfit : limit6 p ≤ p.length)
    (hno_mj : ¬ (v6PayloadLength p = 0 ∧ v6NextHeader p = nhHopByHop ∧ v6ValidJumboField p = none))
    (hlim : walkChainOptionLimit Ipv6Walk.C 8 (payloadLength6 p) (byteAt p 6) 6 true 40
      (Ipv6Walk.seg p 40 (limit6 p)) (v6PayloadLength p) = none) :
    let cw := ipv6Walk Ipv6Walk.C p
    let wk := walkFrom (hostOf c e4 e6 g4 g6) p (limit6 p) (byteAt p 6) 40 6 true
    WalkAgrees cw wk := by
  have heq_cw : ipv6Walk Ipv6Walk.C p =
      walkChain Ipv6Walk.C (payloadLength6 p) (byteAt p 6) 6 true 40
        (Ipv6Walk.seg p 40 (limit6 p)) (v6PayloadLength p) := by
    have hpl_eq : v6PacketPayloadLength p = payloadLength6 p := rfl
    have hlim_eq : 40 + v6PacketPayloadLength p = limit6 p := by
      unfold limit6 payloadLength6; rfl
    unfold ipv6Walk v6Payload
    simp only [hno_mj, ↓reduceIte, Ipv6Walk.slice_seg, hpl_eq]
    rfl
  unfold walkFrom
  have hmain := walkChain_eq_walk_aux c e4 e6 g4 g6 p hfit hno_mj (limit6 p + 1) (byteAt p 6) 6 40 true
    (le_refl _) (by unfold limit6; omega) (by unfold limit6; omega) (fun _ => ⟨rfl, rfl⟩) hlim
  rw [heq_cw]
  exact hmain

theorem walkChain_to_walkFrom (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (p : Bytes) (hfit : limit6 p ≤ p.length)
    (hno_mj : ¬ (v6PayloadLength p = 0 ∧ v6NextHeader p = nhHopByHop ∧ v6ValidJumboField p = none))
    (h40 : 40 ≤ p.length) (hv6 : v6Version p = 6)
    (hlim : ipv6OptionLimitAt Ipv6Walk.C 8 p = none) :
    let cw := ipv6Walk Ipv6Walk.C p
    let wk := walkFrom (hostOf c e4 e6 g4 g6) p (limit6 p) (byteAt p 6) 40 6 true
    WalkAgrees cw wk :=
  walkChain_to_walkFrom_of_limit c e4 e6 g4 g6 p hfit hno_mj
    (walkChainOptionLimit_none_of_ipv6OptionLimitAt_none p h40 hv6 hfit hno_mj hlim)

theorem chainUpperAt_bounds :
    ∀ (l : Bytes) (nh pos pr at_ : Nat),
      chainUpperAt nh pos l = some (pr, at_) → pos ≤ at_ ∧ at_ ≤ pos + l.length := by
  intro l
  refine v6_bytes_strong_rec (P := fun l => ∀ nh pos pr at_,
      chainUpperAt nh pos l = some (pr, at_) → pos ≤ at_ ∧ at_ ≤ pos + l.length) (fun l ih => ?_) l
  intro nh pos pr at_ hcu
  rw [chainUpperAt_step] at hcu
  by_cases c1 : nh = nhNoNext ∨ nh = 50
  · rw [v6_if_t c1] at hcu; cases hcu
  rw [v6_if_f c1] at hcu
  by_cases c2 : nh = nhHopByHop ∨ nh = nhRouting ∨ nh = nhDestination ∨ nh = nhFragment ∨ nh = nhAuth
  · rw [v6_if_t c2] at hcu
    by_cases hl2 : l.length < 2
    · rw [v6_if_t hl2] at hcu; cases hcu
    rw [v6_if_f hl2] at hcu
    by_cases hf : nh = nhFragment ∧ be16 l 2 / 8 ≠ 0
    · rw [v6_if_t hf] at hcu; cases hcu
    rw [v6_if_f hf] at hcu
    by_cases ha : nh = nhAuth ∧ (extSize nh (byteAt l 1) < 12 ∨ extSize nh (byteAt l 1) % 8 ≠ 0)
    · rw [v6_if_t ha] at hcu; cases hcu
    rw [v6_if_f ha] at hcu
    by_cases hfit : extSize nh (byteAt l 1) ≤ l.length
    · rw [v6_dif_t hfit] at hcu
      have hpos : 0 < extSize nh (byteAt l 1) := by unfold extSize; split_ifs <;> omega
      obtain ⟨h1, h2⟩ := ih (l.drop (extSize nh (byteAt l 1))) (by simp [List.length_drop]; omega)
        (byteAt l 0) (pos + extSize nh (byteAt l 1)) pr at_ hcu
      simp only [List.length_drop] at h2
      omega
    · rw [v6_dif_f hfit] at hcu; cases hcu
  · rw [v6_if_f c2] at hcu
    simp only [Option.some.injEq, Prod.mk.injEq] at hcu
    obtain ⟨_, rfl⟩ := hcu; omega

theorem chainUpper_of_chainUpperAt :
    ∀ (l : Bytes) (nh pos : Nat),
      chainUpper nh l = (chainUpperAt nh pos l).map Prod.fst := by
  intro l nh pos
  unfold chainUpper
  rw [show chainUpperAt nh pos l = (chainUpperAt nh 0 l).map (fun p => (p.1, p.2 + pos)) from by
    simpa using chainUpperAt_shift nh 0 pos l]
  simp [Option.map_map, Function.comp_def]

/-! ## Exact `v6.has_fragment_header` and `v6.packet_payload_len` specifications -/

private theorem has_fragment_header_loop_spec (payload : Slice U8) :
    ∀ (n : Nat) (nh : U8) (at_ : Usize),
      at_.val ≤ payload.length → payload.length - at_.val ≤ n →
      v6.has_fragment_header_loop payload nh at_ ⦃ b =>
        b = chainHasFragment nh.val ((wire payload.val).drop at_.val) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro nh at_ hle hn
    have heq : at_.val = payload.length := by omega
    rw [v6.has_fragment_header_loop, chainHasFragment.eq_def]
    by_cases h44 : nh = 44#u8
    · subst h44; simp only [nhFragment, ↓reduceIte, WP.spec_ok]; rfl
    · have hne44 : nh.val ≠ nhFragment := fun e => h44 (UScalar.eq_of_val_eq e)
      simp only [h44, hne44, ↓reduceIte]
      have hdrop_len : ((wire payload.val).drop at_.val).length = 0 := by
        rw [List.length_drop, wire_length]; show payload.length - at_.val = 0; omega
      have hsub0 : (Slice.len payload) - at_ = ok 0#usize := by
        obtain ⟨d, hd, hdv⟩ := ok_of_spec (UScalar.sub_spec (x := Slice.len payload) (y := at_) (by scalar_tac))
        rw [hd]; congr 1; exact UScalar.eq_of_val_eq (by rw [hdv.1]; show payload.length - at_.val = 0; omega)
      have hlt2_0 : (0#usize : Usize) < 2#usize := by scalar_tac
      have h0lt2 : (0 : Nat) < 2 := by omega
      by_cases h0 : nh = 0#u8
      · subst h0; have hv : (0#u8 : U8).val = 0 := rfl
        simp only [↓reduceIte, hsub0, bind_ok, hlt2_0, WP.spec_ok, nhHopByHop, hv, hdrop_len, h0lt2, true_or]
      · by_cases h43 : nh = 43#u8
        · subst h43; have hv : (43#u8 : U8).val = 43 := rfl
          simp only [show ¬ (43#u8 : U8) = 0#u8 by decide, ↓reduceIte, hsub0, bind_ok, hlt2_0, WP.spec_ok, nhRouting, hv, hdrop_len, h0lt2, true_or, or_true]
        · by_cases h60 : nh = 60#u8
          · subst h60; have hv : (60#u8 : U8).val = 60 := rfl
            simp only [show ¬ (60#u8 : U8) = 0#u8 by decide, show ¬ (60#u8 : U8) = 43#u8 by decide, ↓reduceIte, hsub0, bind_ok, hlt2_0, WP.spec_ok, nhDestination, hv, hdrop_len, h0lt2, true_or, or_true]
          · by_cases h51 : nh = 51#u8
            · subst h51; have hv : (51#u8 : U8).val = 51 := rfl
              simp only [show ¬ (51#u8 : U8) = 0#u8 by decide, show ¬ (51#u8 : U8) = 43#u8 by decide, show ¬ (51#u8 : U8) = 60#u8 by decide, ↓reduceIte, hsub0, bind_ok, hlt2_0, WP.spec_ok, nhAuth, hv, hdrop_len, h0lt2, or_true]
            · have hnone : ¬ (nh.val = nhHopByHop ∨ nh.val = nhRouting ∨ nh.val = nhDestination ∨ nh.val = nhAuth) := by
                rintro (e | e | e | e)
                · exact h0 (UScalar.eq_of_val_eq e)
                · exact h43 (UScalar.eq_of_val_eq e)
                · exact h60 (UScalar.eq_of_val_eq e)
                · exact h51 (UScalar.eq_of_val_eq e)
              simp only [h0, h43, h60, h51, hnone, ↓reduceIte, WP.spec_ok]
  | succ n ih =>
    intro nh at_ hle hn
    rw [v6.has_fragment_header_loop, chainHasFragment.eq_def]
    by_cases h44 : nh = 44#u8
    · subst h44; simp only [nhFragment, ↓reduceIte, WP.spec_ok]; rfl
    · have hne44 : nh.val ≠ nhFragment := fun e => h44 (UScalar.eq_of_val_eq e)
      simp only [h44, hne44, ↓reduceIte]
      have hstep_branch : (nh.val = nhHopByHop ∨ nh.val = nhRouting ∨ nh.val = nhDestination ∨ nh.val = nhAuth) →
          (do
            let i := Slice.len payload
            let i1 ← i - at_
            if i1 < 2#usize then ok false
            else do
              let step ←
                if nh = 51#u8 then do
                  let i2 ← at_ + 1#usize
                  let i3 ← Slice.index_usize payload i2
                  let i4 ← lift (UScalar.cast .Usize i3)
                  let i5 ← i4 + 2#usize
                  i5 * 4#usize
                else do
                  let i2 ← at_ + 1#usize
                  let i3 ← Slice.index_usize payload i2
                  let i4 ← lift (UScalar.cast .Usize i3)
                  let i5 ← i4 + 1#usize
                  i5 * 8#usize
              let i2 := Slice.len payload
              let i3 ← i2 - at_
              if step > i3 then ok false
              else do
                let nh1 ← Slice.index_usize payload at_
                let at1 ← at_ + step
                v6.has_fragment_header_loop payload nh1 at1) ⦃ b =>
            b = (if ((wire payload.val).drop at_.val).length < 2 then false
                 else if _h : extSize nh.val (byteAt ((wire payload.val).drop at_.val) 1) ≤ ((wire payload.val).drop at_.val).length then
                   chainHasFragment (byteAt ((wire payload.val).drop at_.val) 0)
                     (((wire payload.val).drop at_.val).drop (extSize nh.val (byteAt ((wire payload.val).drop at_.val) 1)))
                 else false) ⦄ := by
        intro hmem
        have hdl : ((wire payload.val).drop at_.val).length = payload.length - at_.val := by
          rw [List.length_drop, wire_length]
        obtain ⟨rem, hrem, hremv⟩ := ok_of_spec (UScalar.sub_spec (x := Slice.len payload) (y := at_) (by scalar_tac))
        dsimp only; rw [hrem, bind_ok]
        have hrem_eq : rem.val = payload.length - at_.val := hremv.1
        by_cases hlt2 : rem < 2#usize
        · have hlt2v : ((wire payload.val).drop at_.val).length < 2 := by rw [hdl, ← hrem_eq]; scalar_tac
          simp only [hlt2, hlt2v, ↓reduceIte, WP.spec_ok]
        · have hge2v : 2 ≤ payload.length - at_.val := by
            have : ¬ rem.val < 2 := by scalar_tac
            omega
          have hnlt2 : ¬ ((wire payload.val).drop at_.val).length < 2 := by rw [hdl]; omega
          simp only [hlt2, hnlt2, ↓reduceIte]
          obtain ⟨at1p, hat1p, hat1pv⟩ := ok_of_spec (UScalar.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
          have hat1p_eq : at1p.val = at_.val + 1 := hat1pv
          obtain ⟨b1, hb1, hb1v⟩ := ok_of_spec (Slice.index_usize_spec payload at1p (by omega))
          have hb1_byte : byteAt ((wire payload.val).drop at_.val) 1 = b1.val := by
            unfold byteAt wire
            rw [List.getElem?_drop, List.getElem?_map, List.getElem?_eq_getElem (by change at_.val + 1 < payload.length; omega)]
            simp only [Option.map_some, Option.getD_some, ← hat1p_eq, hb1v]; rfl
          have hb1_u : (UScalar.cast .Usize b1 : Usize).val = b1.val := U8.cast_Usize_val_eq b1
          have hb1_lt : b1.val < 256 := u8_lt b1
          have hstep_ok : ∃ stepU : Usize,
              (if nh = 51#u8 then do
                let i2 ← at_ + 1#usize
                let i3 ← Slice.index_usize payload i2
                let i4 ← lift (UScalar.cast .Usize i3)
                let i5 ← i4 + 2#usize
                i5 * 4#usize
              else do
                let i2 ← at_ + 1#usize
                let i3 ← Slice.index_usize payload i2
                let i4 ← lift (UScalar.cast .Usize i3)
                let i5 ← i4 + 1#usize
                i5 * 8#usize) = ok stepU ∧
              stepU.val = extSize nh.val (byteAt ((wire payload.val).drop at_.val) 1) := by
            rw [hb1_byte]
            by_cases h51 : nh = 51#u8
            · have h51v : nh.val = nhAuth := by rw [h51]; rfl
              obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec (UScalar.add_spec (x := UScalar.cast .Usize b1) (y := 2#usize) (by clear * - hb1_u hb1_lt; scalar_tac))
              obtain ⟨st, hst, hstv⟩ := ok_of_spec (UScalar.mul_spec (x := i5) (y := 4#usize) (by clear * - hb1_u hb1_lt hi5v; scalar_tac))
              refine ⟨st, ?_, ?_⟩
              · simp only [h51, ↓reduceIte]
                exact v6_step_bind hat1p (v6_step_bind hb1 (by simp only [lift, bind_ok]; exact v6_step_bind hi5 hst))
              · unfold extSize; rw [h51v]; simp only [nhAuth, nhFragment, show ¬ (51 : Nat) = 44 by decide, ↓reduceIte]
                rw [hstv, hi5v, hb1_u]; rfl
            · have hne51 : nh.val ≠ nhAuth := fun e => h51 (UScalar.eq_of_val_eq e)
              obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec (UScalar.add_spec (x := UScalar.cast .Usize b1) (y := 1#usize) (by clear * - hb1_u hb1_lt; scalar_tac))
              obtain ⟨st, hst, hstv⟩ := ok_of_spec (UScalar.mul_spec (x := i5) (y := 8#usize) (by clear * - hb1_u hb1_lt hi5v; scalar_tac))
              refine ⟨st, ?_, ?_⟩
              · simp only [h51, ↓reduceIte]
                exact v6_step_bind hat1p (v6_step_bind hb1 (by simp only [lift, bind_ok]; exact v6_step_bind hi5 hst))
              · unfold extSize; simp only [hne44, hne51, ↓reduceIte]
                rw [hstv, hi5v, hb1_u]; change (b1.val + 1) * 8 = 8 + 8 * b1.val; omega
          obtain ⟨stepU, hstep_eq, hstep_val⟩ := hstep_ok
          rw [hstep_eq, bind_ok, bind_ok]
          by_cases hgt : stepU > rem
          · have hnotfit : ¬ extSize nh.val (byteAt ((wire payload.val).drop at_.val) 1) ≤ ((wire payload.val).drop at_.val).length := by
              rw [hdl, ← hrem_eq, ← hstep_val]; scalar_tac
            simp only [hgt, hnotfit, ↓reduceIte, ↓reduceDIte, WP.spec_ok]
          · have hfit : extSize nh.val (byteAt ((wire payload.val).drop at_.val) 1) ≤ ((wire payload.val).drop at_.val).length := by
              rw [hdl, ← hrem_eq, ← hstep_val]; scalar_tac
            have hstep_pos : 0 < stepU.val := by rw [hstep_val]; exact extSize_pos _ _
            simp only [hgt, hfit, ↓reduceIte, ↓reduceDIte]
            obtain ⟨nh1, hnh1, hnh1v⟩ := ok_of_spec (Slice.index_usize_spec payload at_ (by omega))
            obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (UScalar.add_spec (x := at_) (y := stepU) (by scalar_tac))
            have hnh1_byte : byteAt ((wire payload.val).drop at_.val) 0 = nh1.val := by
              unfold byteAt wire
              rw [List.getElem?_drop, Nat.add_zero, List.getElem?_map,
                List.getElem?_eq_getElem (by change at_.val < payload.length; omega)]
              simp only [Option.map_some, Option.getD_some, hnh1v]; rfl
            rw [hnh1, bind_ok, hat1, bind_ok]
            refine WP.spec_mono (ih nh1 at1 (by omega) (by omega)) ?_
            intro b hb
            rw [hb, hnh1_byte, List.drop_drop, ← hstep_val, ← hat1v]
      by_cases h0 : nh = 0#u8
      · have h0v : nh.val = nhHopByHop := by rw [h0]; rfl
        rw [v6_if_t h0, v6_if_t (Or.inl h0v)]
        exact hstep_branch (Or.inl h0v)
      · by_cases h43 : nh = 43#u8
        · have h43v : nh.val = nhRouting := by rw [h43]; rfl
          rw [v6_if_f h0, v6_if_t h43, v6_if_t (Or.inr (Or.inl h43v))]
          exact hstep_branch (Or.inr (Or.inl h43v))
        · by_cases h60 : nh = 60#u8
          · have h60v : nh.val = nhDestination := by rw [h60]; rfl
            rw [v6_if_f h0, v6_if_f h43, v6_if_t h60, v6_if_t (Or.inr (Or.inr (Or.inl h60v)))]
            exact hstep_branch (Or.inr (Or.inr (Or.inl h60v)))
          · by_cases h51 : nh = 51#u8
            · have h51v : nh.val = nhAuth := by rw [h51]; rfl
              rw [v6_if_f h0, v6_if_f h43, v6_if_f h60, v6_if_t h51, v6_if_t (Or.inr (Or.inr (Or.inr h51v)))]
              exact hstep_branch (Or.inr (Or.inr (Or.inr h51v)))
            · have hnone : ¬ (nh.val = nhHopByHop ∨ nh.val = nhRouting ∨ nh.val = nhDestination ∨ nh.val = nhAuth) := by
                rintro (e | e | e | e)
                · exact h0 (UScalar.eq_of_val_eq e)
                · exact h43 (UScalar.eq_of_val_eq e)
                · exact h60 (UScalar.eq_of_val_eq e)
                · exact h51 (UScalar.eq_of_val_eq e)
              simp only [h0, h43, h60, h51, hnone, ↓reduceIte, WP.spec_ok]

theorem has_fragment_header_spec (first_next : U8) (payload : Slice U8) :
    v6.has_fragment_header first_next payload ⦃ b =>
      b = chainHasFragment first_next.val (wire payload.val) ⦄ := by
  unfold v6.has_fragment_header
  have h := has_fragment_header_loop_spec payload payload.length first_next 0#usize (Nat.zero_le _) (by simp)
  simpa using h

private theorem packet_payload_len_loop_spec (p : Slice U8) (end_ : Usize)
    (hend_le : end_.val ≤ p.length) (hend_sm : end_.val ≤ 2088) :
    ∀ (n : Nat) (at_ : Usize), at_.val ≤ end_.val → end_.val - at_.val ≤ n →
      v6.packet_payload_len_loop p at_ end_ 0#usize false ⦃ pl =>
        pl.val = (((findJumboPayload at_.val (Ipv6Walk.seg (wire p.val) at_.val end_.val)).filter
          (fun j => 65535 < j.2)).map Prod.snd).getD 0 ⦄ := by
  have hdone_true : ∀ (at_ r : Usize), v6.packet_payload_len_loop p at_ end_ r true = ok r := by
    intro at_ r; rw [v6.packet_payload_len_loop]; simp
  intro n
  induction n with
  | zero =>
    intro at_ hle hn
    have heq : at_.val = end_.val := by omega
    rw [v6.packet_payload_len_loop]
    have hge : ¬ at_ < end_ := by scalar_tac
    simp only [hge, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    rw [Ipv6Walk.seg_nil (wire p.val) at_.val end_.val (by omega), findJumboPayload.eq_def]; rfl
  | succ n ih =>
    intro at_ hle hn
    rw [v6.packet_payload_len_loop]
    by_cases hlt : at_ < end_
    · have hltv : at_.val < end_.val := by scalar_tac
      have hcond : ((decide (at_ < end_)) && (decide (¬ false = true))) = true := by
        simp [hlt]
      simp only [hcond, ↓reduceIte]
      have hfitw : end_.val ≤ (wire p.val).length := by rw [wire_length]; exact hend_le
      rw [Ipv6Walk.seg_cons (wire p.val) at_.val end_.val hfitw hltv, findJumboPayload.eq_def]
      obtain ⟨kind, hkind, hkindv⟩ := ok_of_spec (Slice.index_usize_spec p at_ (by omega))
      rw [hkind, bind_ok]
      have hk_eq : ((wire p.val)[at_.val]'(by omega)).toNat = kind.val := by
        unfold wire; simp only [List.getElem_map, hkindv]; rfl
      dsimp only
      rw [hk_eq]
      by_cases hk0 : kind = 0#u8
      · have hk0v : kind.val = 0 := by rw [hk0]; rfl
        simp only [hk0, ↓reduceIte]
        obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (UScalar.add_spec (x := at_) (y := 1#usize) (by clear * - hltv hend_sm; scalar_tac))
        rw [hat1, bind_ok]
        have hat1_eq : at1.val = at_.val + 1 := hat1v
        have hrec := ih at1 (by omega) (by omega)
        simpa [hat1_eq] using hrec
      · have hkn0 : kind.val ≠ 0 := fun e => hk0 (UScalar.eq_of_val_eq e)
        simp only [hk0, hkn0, ↓reduceIte]
        obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.add_spec (x := at_) (y := 1#usize) (by clear * - hltv hend_sm; scalar_tac))
        rw [hi1, bind_ok]
        have hi1_eq : i1.val = at_.val + 1 := hi1v
        by_cases hge1 : i1 >= end_
        · simp only [hge1, ↓reduceIte, hdone_true, WP.spec_ok]
          have : end_.val ≤ at_.val + 1 := by scalar_tac
          rw [Ipv6Walk.seg_nil (wire p.val) (at_.val + 1) end_.val this]; rfl
        · simp only [hge1, ↓reduceIte]
          have hlt1 : at_.val + 1 < end_.val := by scalar_tac
          rw [Ipv6Walk.seg_cons (wire p.val) (at_.val + 1) end_.val hfitw hlt1, show at_.val + 1 + 1 = at_.val + 2 by omega]
          obtain ⟨len8, hlen8, hlen8v⟩ := ok_of_spec (Slice.index_usize_spec p i1 (by omega))
          rw [hlen8, bind_ok]; simp only [lift, bind_ok]
          have hlen_eq : ((wire p.val)[at_.val + 1]'(by omega)).toNat = len8.val := by
            unfold wire; simp only [List.getElem_map, ← hi1_eq, hlen8v]; rfl
          have hlenU_v : (UScalar.cast .Usize len8 : Usize).val = len8.val := U8.cast_Usize_val_eq len8
          have hlen8_lt : len8.val < 256 := u8_lt len8
          obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.add_spec (x := at_) (y := 2#usize) (by clear * - hlt1 hend_sm; scalar_tac))
          obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (UScalar.add_spec (x := i2) (y := UScalar.cast .Usize len8) (by clear * - hlt1 hend_sm hi2v hlenU_v hlen8_lt; scalar_tac))
          rw [hi2, bind_ok, hi3, bind_ok]
          have hi2_eq : i2.val = at_.val + 2 := hi2v
          have hi3_eq : i3.val = at_.val + 2 + len8.val := by rw [hi3v, hi2_eq, hlenU_v]
          have hdata_len : (Ipv6Walk.seg (wire p.val) (at_.val + 2) end_.val).length = end_.val - (at_.val + 2) :=
            Ipv6Walk.seg_length (wire p.val) (at_.val + 2) end_.val hfitw
          rw [hlen_eq]
          by_cases hover : i3 > end_
          · have hoverv : len8.val > (Ipv6Walk.seg (wire p.val) (at_.val + 2) end_.val).length := by
              rw [hdata_len]
              have : end_.val < i3.val := by scalar_tac
              omega
            simp only [hover, hoverv, ↓reduceIte, hdone_true, WP.spec_ok]; rfl
          · have hnoverv : ¬ len8.val > (Ipv6Walk.seg (wire p.val) (at_.val + 2) end_.val).length := by
              rw [hdata_len]
              have : i3.val ≤ end_.val := by scalar_tac
              omega
            have hfit_len : at_.val + 2 + len8.val ≤ end_.val := by rw [hdata_len] at hnoverv; omega
            simp only [hover, hnoverv, ↓reduceIte]
            by_cases hk194 : kind = 194#u8
            · have hk194v : kind.val = 194 := by rw [hk194]; rfl
              rw [hk194v]
              simp only [hk194, ↓reduceIte]
              by_cases hlen4 : UScalar.cast .Usize len8 = 4#usize
              · have hlen4v : len8.val = 4 := by rw [← hlenU_v, hlen4]; rfl
                rw [hlen4v]
                simp only [hlen4, ↓reduceIte]
                obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (Slice.index_usize_spec p i2 (by omega))
                obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec (UScalar.add_spec (x := at_) (y := 3#usize) (by clear * - hfit_len hlen4v hend_sm; scalar_tac))
                have hi5_eq : i5.val = at_.val + 3 := hi5v
                obtain ⟨i6, hi6, hi6v⟩ := ok_of_spec (Slice.index_usize_spec p i5 (by omega))
                obtain ⟨i7, hi7, hi7v⟩ := ok_of_spec (UScalar.add_spec (x := at_) (y := 4#usize) (by clear * - hfit_len hlen4v hend_sm; scalar_tac))
                have hi7_eq : i7.val = at_.val + 4 := hi7v
                obtain ⟨i8, hi8, hi8v⟩ := ok_of_spec (Slice.index_usize_spec p i7 (by omega))
                obtain ⟨i9, hi9, hi9v⟩ := ok_of_spec (UScalar.add_spec (x := at_) (y := 5#usize) (by clear * - hfit_len hlen4v hend_sm; scalar_tac))
                have hi9_eq : i9.val = at_.val + 5 := hi9v
                obtain ⟨i10, hi10, hi10v⟩ := ok_of_spec (Slice.index_usize_spec p i9 (by omega))
                rw [hi4, bind_ok, hi5, bind_ok, hi6, bind_ok, hi7, bind_ok, hi8, bind_ok, hi9, bind_ok, hi10, bind_ok]
                set n32 : U32 := core.num.U32.from_be_bytes (Array.make 4#usize [i4, i6, i8, i10])
                have hn32_val : n32.val = be32 (Ipv6Walk.seg (wire p.val) (at_.val + 2) end_.val) 0 := by
                  rw [u32_from_be_bytes_val]
                  change be32 (wire (Array.make 4#usize [i4, i6, i8, i10]).val) 0 = _
                  rw [Ipv6Walk.be32_eq, Ipv6Walk.be32_eq]
                  have hb_at : ∀ (k : Nat) (hk : k < 4), byteAt (Ipv6Walk.seg (wire p.val) (at_.val + 2) end_.val) k =
                      (p.val[at_.val + 2 + k]'(by show at_.val + 2 + k < p.length; omega)).val := by
                    intro k hk
                    rw [Ipv6Walk.byteAt_seg (wire p.val) (at_.val + 2) end_.val k]
                    simp only [show at_.val + 2 + k < end_.val by omega, ↓reduceIte]
                    unfold byteAt wire
                    rw [List.getElem?_map, List.getElem?_eq_getElem (by show at_.val + 2 + k < p.length; omega)]
                    rfl
                  have hl0 : byteAt (wire (Array.make 4#usize [i4, i6, i8, i10]).val) 0 = i4.val := rfl
                  have hl1 : byteAt (wire (Array.make 4#usize [i4, i6, i8, i10]).val) 1 = i6.val := rfl
                  have hl2 : byteAt (wire (Array.make 4#usize [i4, i6, i8, i10]).val) 2 = i8.val := rfl
                  have hl3 : byteAt (wire (Array.make 4#usize [i4, i6, i8, i10]).val) 3 = i10.val := rfl
                  rw [Nat.zero_add, hl0, hl1, hl2, hl3, hb_at 0 (by omega), hb_at 1 (by omega), hb_at 2 (by omega), hb_at 3 (by omega)]
                  simp only [hi4v, hi6v, hi8v, hi10v, hi2_eq, hi5_eq, hi7_eq, hi9_eq]
                by_cases hgt65 : n32 > 65535#u32
                · have hgt65v : 65535 < be32 (Ipv6Walk.seg (wire p.val) (at_.val + 2) end_.val) 0 := by
                    rw [← hn32_val]; scalar_tac
                  simp only [hgt65, ↓reduceIte, hdone_true, WP.spec_ok, Option.filter_some, hgt65v, decide_true, Option.map_some, Option.getD_some]
                  rw [U32.cast_Usize_val_eq, hn32_val]
                · have hle65v : ¬ 65535 < be32 (Ipv6Walk.seg (wire p.val) (at_.val + 2) end_.val) 0 := by
                    rw [← hn32_val]; scalar_tac
                  simp only [hgt65, ↓reduceIte, hdone_true, WP.spec_ok, Option.filter_some, hle65v, decide_false]; rfl
              · have hlenne4 : len8.val ≠ 4 := fun e => hlen4 (UScalar.eq_of_val_eq (by rw [hlenU_v, e]; rfl))
                simp only [hlen4, hlenne4, ↓reduceIte, hdone_true, WP.spec_ok]; rfl
            · have hk_ne194 : kind.val ≠ 194 := fun e => hk194 (UScalar.eq_of_val_eq e)
              simp only [hk194, hk_ne194, ↓reduceIte]
              obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (UScalar.add_spec (x := 2#usize) (y := UScalar.cast .Usize len8) (by clear * - hlenU_v hlen8_lt; scalar_tac))
              obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (UScalar.add_spec (x := at_) (y := i4) (by clear * - hfit_len hend_sm hi4v hlenU_v; scalar_tac))
              rw [hi4, bind_ok, hat1, bind_ok]
              have hat1_eq : at1.val = at_.val + 2 + len8.val := by rw [hat1v, hi4v, hlenU_v]; omega
              have hdrop_s : (Ipv6Walk.seg (wire p.val) (at_.val + 2) end_.val).drop len8.val =
                  Ipv6Walk.seg (wire p.val) (at_.val + 2 + len8.val) end_.val :=
                Ipv6Walk.seg_drop (wire p.val) (at_.val + 2) end_.val len8.val
              rw [hdrop_s]
              have hrec := ih at1 (by omega) (by omega)
              simpa [hat1_eq] using hrec
    · have hge : end_.val ≤ at_.val := by scalar_tac
      simp only [hlt, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      rw [Ipv6Walk.seg_nil (wire p.val) at_.val end_.val hge, findJumboPayload.eq_def]; rfl

theorem packet_payload_len_spec (p : Slice U8) (fixed_next : U8) (fixed_pl : U16)
    (h40 : 40 ≤ p.length)
    (hnh : fixed_next.val = v6NextHeader (wire p.val))
    (hpl : fixed_pl.val = v6PayloadLength (wire p.val)) :
    v6.packet_payload_len p fixed_next fixed_pl ⦃ pl =>
      pl.val = v6PacketPayloadLength (wire p.val) ∧
      ((fixed_pl = 0#u16 ∧ fixed_next = 0#u8 ∧ pl = 0#usize) ↔
        (v6PayloadLength (wire p.val) = 0 ∧ v6NextHeader (wire p.val) = nhHopByHop ∧
          (v6ValidJumboField (wire p.val)).isNone = true)) ⦄ := by
  have h40_hdr : v6.HEADER = 40#usize := IpEffect.v6_HEADER_eq
  have h48_add : v6.HEADER + 8#usize = ok 48#usize := by
    rw [h40_hdr]; obtain ⟨v, hv, hvv⟩ := ok_of_spec (UScalar.add_spec (x := 40#usize) (y := 8#usize) (by scalar_tac))
    rw [hv, show v = 48#usize from UScalar.eq_of_val_eq hvv]
  have hiff_pl0 : fixed_pl = 0#u16 ↔ v6PayloadLength (wire p.val) = 0 :=
    ⟨fun e => by rw [← hpl, e]; rfl, fun e => UScalar.eq_of_val_eq (by rw [hpl, e]; rfl)⟩
  have hiff_nh0 : fixed_next = 0#u8 ↔ v6NextHeader (wire p.val) = nhHopByHop :=
    ⟨fun e => by rw [← hnh, e]; rfl, fun e => UScalar.eq_of_val_eq (by rw [hnh, e]; rfl)⟩
  unfold v6.packet_payload_len
  rw [h48_add, bind_ok]
  by_cases hfast : (((fixed_pl != 0#u16) || (fixed_next != 0#u8)) || (Slice.len p < 48#usize)) = true
  · simp only [hfast, ↓reduceIte, WP.spec_ok]
    have hcast : (UScalar.cast .Usize fixed_pl : Usize).val = v6PayloadLength (wire p.val) := by
      rw [U16.cast_Usize_val_eq, hpl]
    simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at hfast
    rcases hfast with (hpl_ne | hnh_ne) | hlt48
    · have hpl_nz : v6PayloadLength (wire p.val) ≠ 0 := fun e => hpl_ne (hiff_pl0.mpr e)
      refine ⟨by rw [hcast]; unfold v6PacketPayloadLength; simp [hpl_nz],
        ⟨fun ⟨e, _, _⟩ => absurd e hpl_ne, fun ⟨e, _, _⟩ => absurd e hpl_nz⟩⟩
    · have hnh_nz : v6NextHeader (wire p.val) ≠ nhHopByHop := fun e => hnh_ne (hiff_nh0.mpr e)
      have hvj : v6ValidJumboField (wire p.val) = none := by
        unfold v6ValidJumboField v6JumboField; rw [v6_if_f (fun h => hnh_nz h.1)]; rfl
      refine ⟨by rw [hcast]; unfold v6PacketPayloadLength; by_cases hz : v6PayloadLength (wire p.val) = 0 <;> simp [hz, hvj],
        ⟨fun ⟨_, e, _⟩ => absurd e hnh_ne, fun ⟨_, e, _⟩ => absurd e hnh_nz⟩⟩
    · have hlt48v : p.length < 48 := by scalar_tac
      have hvj : v6ValidJumboField (wire p.val) = none := by
        unfold v6ValidJumboField v6JumboField
        have : ¬ (wire p.val).length ≥ 48 + 8 * byteAt (wire p.val) 41 := by rw [wire_length]; show ¬ p.length ≥ _; omega
        rw [v6_if_f (fun h => this h.2)]; rfl
      refine ⟨by rw [hcast]; unfold v6PacketPayloadLength; by_cases hz : v6PayloadLength (wire p.val) = 0 <;> simp [hz, hvj], ?_⟩
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨hiff_pl0.mp h1, hiff_nh0.mp h2, by simp [hvj]⟩
      · rintro ⟨h1, h2, _⟩
        exact ⟨hiff_pl0.mpr h1, hiff_nh0.mpr h2, UScalar.eq_of_val_eq (by rw [hcast, h1]; rfl)⟩
  · simp only [hfast, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or, not_ne_iff] at hfast
    obtain ⟨⟨hpl0_u, hnh0_u⟩, hge48_n⟩ := hfast
    have hpl0 : v6PayloadLength (wire p.val) = 0 := hiff_pl0.mp hpl0_u
    have hnh0 : v6NextHeader (wire p.val) = nhHopByHop := hiff_nh0.mp hnh0_u
    have hge48 : 48 ≤ p.length := by scalar_tac
    have h41_add : v6.HEADER + 1#usize = ok 41#usize := by
      rw [h40_hdr]; obtain ⟨v, hv, hvv⟩ := ok_of_spec (UScalar.add_spec (x := 40#usize) (y := 1#usize) (by scalar_tac))
      rw [hv, show v = 41#usize from UScalar.eq_of_val_eq hvv]
    rw [h41_add, bind_ok]
    obtain ⟨b41, hb41, hb41v⟩ := ok_of_spec (Slice.index_usize_spec p 41#usize (by change 41 < p.length; omega))
    rw [hb41, bind_ok]; simp only [lift, bind_ok]
    have hb41_byte : byteAt (wire p.val) 41 = b41.val := by
      unfold byteAt wire; rw [List.getElem?_map, List.getElem?_eq_getElem (by show 41 < p.length; omega), hb41v]; rfl
    have hb41_u : (UScalar.cast .Usize b41 : Usize).val = b41.val := U8.cast_Usize_val_eq b41
    have hb41_lt : b41.val < 256 := u8_lt b41
    obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec (UScalar.add_spec (x := UScalar.cast .Usize b41) (y := 1#usize) (by clear * - hb41_u hb41_lt; scalar_tac))
    obtain ⟨hbh_len, hhbh, hhbhv⟩ := ok_of_spec (UScalar.mul_spec (x := i5) (y := 8#usize) (by clear * - hb41_u hb41_lt hi5v; scalar_tac))
    obtain ⟨i7, hi7, hi7v⟩ := ok_of_spec (UScalar.add_spec (x := v6.HEADER) (y := hbh_len) (by rw [h40_hdr]; clear * - hb41_u hb41_lt hi5v hhbhv; scalar_tac))
    rw [hi5, bind_ok, hhbh, bind_ok, hi7, bind_ok]
    have hi7_val : i7.val = 48 + 8 * byteAt (wire p.val) 41 := by
      rw [hi7v, h40_hdr, hhbhv, hi5v, hb41_u, hb41_byte]; change 40 + (b41.val + 1) * 8 = 48 + 8 * b41.val; omega
    by_cases hlt_i7 : Slice.len p < i7
    · simp only [hlt_i7, ↓reduceIte, WP.spec_ok]
      have hlt_v : p.length < 48 + 8 * byteAt (wire p.val) 41 := by rw [← hi7_val]; scalar_tac
      have hvj : v6ValidJumboField (wire p.val) = none := by
        unfold v6ValidJumboField v6JumboField
        have : ¬ (wire p.val).length ≥ 48 + 8 * byteAt (wire p.val) 41 := by rw [wire_length]; show ¬ p.length ≥ _; omega
        rw [v6_if_f (fun h => this h.2)]; rfl
      refine ⟨by unfold v6PacketPayloadLength; simp [hpl0, hvj],
        ⟨fun _ => ⟨hpl0, hnh0, by simp [hvj]⟩, fun _ => ⟨hpl0_u, hnh0_u, trivial⟩⟩⟩
    · simp only [hlt_i7, ↓reduceIte]
      have hge_v : 48 + 8 * byteAt (wire p.val) 41 ≤ p.length := by rw [← hi7_val]; scalar_tac
      have h42_add : v6.HEADER + 2#usize = ok 42#usize := by
        rw [h40_hdr]; obtain ⟨v, hv, hvv⟩ := ok_of_spec (UScalar.add_spec (x := 40#usize) (y := 2#usize) (by scalar_tac))
        rw [hv, show v = 42#usize from UScalar.eq_of_val_eq hvv]
      rw [h42_add, bind_ok]
      refine WP.spec_mono (packet_payload_len_loop_spec p i7 (by omega) (by rw [hi7_val, hb41_byte]; omega)
        (i7.val - 42) 42#usize (by show 42 ≤ i7.val; omega) (by simp)) ?_
      intro pl hpl_loop
      have hvj_eq : v6ValidJumboField (wire p.val) =
          (findJumboPayload 42 (Ipv6Walk.seg (wire p.val) 42 i7.val)).filter (fun j => 65535 < j.2) := by
        unfold v6ValidJumboField v6JumboField
        have hlen_w : (wire p.val).length ≥ 48 + 8 * byteAt (wire p.val) 41 := by rw [wire_length]; exact hge_v
        simp only [hnh0, hlen_w, nhHopByHop, and_self, ↓reduceIte]
        congr 2
        rw [Ipv6Walk.slice_seg, hi7_val]; congr 1; omega
      have hpl_eq : pl.val = v6PacketPayloadLength (wire p.val) := by
        unfold v6PacketPayloadLength; rw [v6_if_t hpl0, hvj_eq]; exact hpl_loop
      refine ⟨hpl_eq, ?_⟩
      constructor
      · rintro ⟨_, _, hplz⟩
        refine ⟨hpl0, hnh0, ?_⟩
        cases hv : v6ValidJumboField (wire p.val) with
        | none => rfl
        | some j =>
          have hj_gt : 65535 < j.2 := by
            unfold v6ValidJumboField at hv
            cases hf : v6JumboField (wire p.val) with
            | none => rw [hf] at hv; cases hv
            | some x =>
              rw [hf] at hv; simp only [Option.filter_some] at hv
              split at hv <;> simp_all
          have h0 : pl.val = 0 := by rw [hplz]; rfl
          rw [hpl_eq] at h0; unfold v6PacketPayloadLength at h0
          rw [v6_if_t hpl0, hv] at h0; simp at h0; omega
      · rintro ⟨_, _, hisn⟩
        have hv : v6ValidJumboField (wire p.val) = none := Option.isNone_iff_eq_none.mp hisn
        refine ⟨hpl0_u, hnh0_u, UScalar.eq_of_val_eq ?_⟩
        rw [hpl_eq]; unfold v6PacketPayloadLength; simp [hpl0, hv]

end IpLayerV6
