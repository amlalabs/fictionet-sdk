import IpLayer.Lemmas.V6.Field.DecodeFragmentProps

/-! # IP layer proofs: V6 Field

This file: `walkOptions_soft_only`, `walkChain_soft_only`, `ipv6HasError_pos_le_limit6`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV6
open scoped Classical

private theorem walkOptions_soft_only (hbh : Bool) (hs base : Nat) :
    ∀ (l : Bytes) (pos0 : Nat) (e : Ipv6Error),
      e ∈ (walkOptions Ipv6Walk.C hbh hs base pos0 l).soft →
        (∃ x, e = .padNonzero x) ∨ (∃ x, e = .optionFormat x) := by
  intro l
  refine v6_bytes_strong_rec (P := fun l => ∀ pos0 e, e ∈ (walkOptions Ipv6Walk.C hbh hs base pos0 l).soft →
      (∃ x, e = .padNonzero x) ∨ (∃ x, e = .optionFormat x)) (fun l ih => ?_) l
  intro pos0 e he
  cases l with
  | nil => rw [walkOptions.eq_def] at he; simp at he
  | cons b0 rest =>
    rw [walkOptions.eq_def] at he; dsimp only at he
    by_cases h0 : b0.toNat = 0
    · rw [v6_if_t h0] at he; exact ih rest (by simp) _ _ he
    rw [v6_if_f h0] at he
    cases rest with
    | nil => simp at he
    | cons b1 tail =>
      dsimp only at he
      by_cases hl : b1.toNat > tail.length
      · rw [v6_if_t hl] at he; simp at he
      rw [v6_if_f hl] at he
      have hlt : (tail.drop b1.toNat).length < (b0 :: b1 :: tail).length := by simp [List.length_drop]; omega
      by_cases h1 : b0.toNat = 1
      · rw [v6_if_t h1] at he
        simp only [List.mem_append, List.mem_map] at he
        rcases he with ⟨_, _, rfl⟩ | hrest
        · exact Or.inl ⟨_, rfl⟩
        · exact ih _ hlt _ _ hrest
      rw [v6_if_f h1] at he
      by_cases h5 : b0.toNat = 5 ∧ hbh = true
      · rw [v6_if_t h5] at he
        by_cases hl2 : b1.toNat ≠ 2
        · rw [v6_if_t hl2] at he; simp at he
        · rw [v6_if_f hl2] at he
          simp only [List.mem_append] at he
          rcases he with hf | hrest
          · split_ifs at hf <;> simp at hf; exact Or.inr ⟨_, hf⟩
          · exact ih _ hlt _ _ hrest
      rw [v6_if_f h5] at he
      by_cases h194 : b0.toNat = 194
      · rw [v6_if_t h194] at he
        by_cases hnhbh : ¬ hbh = true; · rw [v6_if_t hnhbh] at he; simp at he
        rw [v6_if_f hnhbh] at he
        by_cases hl4 : b1.toNat ≠ 4; · rw [v6_if_t hl4] at he; simp at he
        rw [v6_if_f hl4] at he
        by_cases hb0 : base ≠ 0; · rw [v6_if_t hb0] at he; simp at he
        rw [v6_if_f hb0] at he
        by_cases hle65 : be32 (tail.take b1.toNat) 0 ≤ 65535; · rw [v6_if_t hle65] at he; simp at he
        rw [v6_if_f hle65] at he
        simp only [List.mem_append] at he
        rcases he with hf | hrest
        · split_ifs at hf <;> simp at hf; exact Or.inr ⟨_, hf⟩
        · exact ih _ hlt _ _ hrest
      rw [v6_if_f h194] at he
      by_cases hro : Ipv6Walk.C.recognizesOption b0.toNat = true ∨ optionAction b0.toNat = 0
      · rw [v6_if_t hro] at he; exact ih _ hlt _ _ he
      · rw [v6_if_f hro] at he; simp at he

private theorem walkChain_soft_only (pl basePl : Nat) :
    ∀ (l : Bytes) (nh nhPos pos0 : Nat) (fromHdr : Bool) (e : Ipv6Error),
      e ∈ (walkChain Ipv6Walk.C pl nh nhPos fromHdr pos0 l basePl).soft →
        (∃ x, e = .padNonzero x) ∨ (∃ x, e = .optionFormat x) ∨ e = .firstFragmentIncomplete := by
  intro l
  refine v6_bytes_strong_rec (P := fun l => ∀ nh nhPos pos0 fromHdr e,
      e ∈ (walkChain Ipv6Walk.C pl nh nhPos fromHdr pos0 l basePl).soft →
        (∃ x, e = .padNonzero x) ∨ (∃ x, e = .optionFormat x) ∨ e = .firstFragmentIncomplete) (fun l ih => ?_) l
  intro nh nhPos pos0 fromHdr e he
  rw [walkChain.eq_def] at he
  by_cases c1 : nh = nhNoNext; · rw [v6_if_t c1] at he; simp at he
  rw [v6_if_f c1] at he
  by_cases c2 : nh = nhHopByHop ∧ ¬ fromHdr = true; · rw [v6_if_t c2] at he; simp at he
  rw [v6_if_f c2] at he
  by_cases c3 : nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting
  · rw [v6_if_t c3] at he
    by_cases hl2 : l.length < 2; · rw [v6_if_t hl2] at he; simp at he
    rw [v6_if_f hl2] at he
    by_cases hfit : 8 + 8 * byteAt l 1 ≤ l.length
    · rw [v6_dif_t hfit] at he; dsimp only at he
      by_cases h43 : nh = nhRouting
      · rw [v6_if_t h43] at he
        by_cases hsl : byteAt (slice l 2 (8 + 8 * byteAt l 1 - 2)) 1 ≠ 0
        · rw [v6_if_t hsl] at he; simp at he
        · rw [v6_if_f hsl] at he
          exact ih (l.drop (8 + 8 * byteAt l 1)) (by simp [List.length_drop]; omega) _ _ _ _ _ he
      · rw [v6_if_f h43] at he
        cases hws : (walkOptions Ipv6Walk.C (decide (nh = nhHopByHop)) pos0 basePl (pos0 + 2)
            (slice l 2 (8 + 8 * byteAt l 1 - 2))).stop with
        | some _ =>
          rw [hws] at he
          rcases walkOptions_soft_only _ _ _ _ _ _ he with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        | none =>
          rw [hws] at he; simp only [List.mem_append] at he
          rcases he with h1 | h2
          · rcases walkOptions_soft_only _ _ _ _ _ _ h1 with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
          · exact ih (l.drop (8 + 8 * byteAt l 1)) (by simp [List.length_drop]; omega) _ _ _ _ _ h2
    · rw [v6_dif_f hfit] at he; simp at he
  rw [v6_if_f c3] at he
  by_cases c4 : nh = nhFragment
  · rw [v6_if_t c4] at he
    by_cases hpl : pl > 65535; · rw [v6_if_t hpl] at he; simp at he
    rw [v6_if_f hpl] at he
    by_cases hl8 : l.length < 8; · rw [v6_dif_t hl8] at he; simp at he
    rw [v6_dif_f hl8] at he
    by_cases h00 : be16 l 2 / 8 = 0 ∧ byteAt l 0 = nhHopByHop; · rw [v6_if_t h00] at he; simp at he
    rw [v6_if_f h00] at he
    by_cases hatom : be16 l 2 / 8 = 0 ∧ ¬ be16 l 2 % 2 = 1
    · rw [v6_if_t hatom] at he
      exact ih (l.drop 8) (by simp [List.length_drop]; omega) _ _ _ _ _ he
    · rw [v6_if_f hatom] at he; dsimp only at he
      set errs := (if be16 l 2 % 2 = 1 ∧ (l.length - 8) % 8 ≠ 0 then [Ipv6Error.fragmentMisaligned] else []) ++
        (if (pos0 - 40) + 8 * (be16 l 2 / 8) + (l.length - 8) > 65535
         then [Ipv6Error.fragmentTooLong (pos0 + 2)] else [])
      by_cases herrs : errs = [] <;> simp only [herrs, ↓reduceIte] at he <;>
        (split_ifs at he <;> simp at he; exact Or.inr (Or.inr he))
  rw [v6_if_f c4] at he
  by_cases c5 : nh = nhAuth; · rw [v6_if_t c5] at he; split_ifs at he <;> simp at he
  rw [v6_if_f c5] at he
  by_cases c6 : nh = 50; · rw [v6_if_t c6] at he; split_ifs at he <;> simp at he
  rw [v6_if_f c6] at he
  split_ifs at he <;> simp at he

/-- Any IPv6 header error with a byte pointer `pos > U32.max` can only arise on a
>4 GiB jumbogram (`2 ^ 32 ≤ limit6 pkt`). -/
theorem ipv6HasError_pos_le_limit6 (pkt : Bytes) (e : Ipv6Error)
    (he : Ipv6HasError Ipv6Walk.C pkt e) :
    match e with
    | .optionUnrecognized p _ | .hopByHopMisplaced p | .routingUnrecognized p
    | .fragmentTooLong p | .jumboMalformed p =>
      U32.max < p → 2 ^ 32 ≤ limit6 pkt
    | _ => True := by
  have h2100 : (2100 : Nat) ≤ U32.max := by simp [U32.max, U32.numBits]
  have hu32 : U32.max = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]
  have hb41 : byteAt pkt 41 < 256 := by
    unfold byteAt; cases pkt[41]? with | none => simp | some b => simpa using b.toNat_lt
  cases e with
  | optionUnrecognized pos act =>
    intro hgt
    obtain ⟨_, _, hrest⟩ := he
    rcases hrest with hearly | ⟨_, hwalk_e⟩
    · unfold v6EarlyHbhError at hearly
      split_ifs at hearly with hc
      have hstop := (walkOptions_unrec_action Ipv6Walk.C true 40 0 (slice pkt 42 (6 + 8 * byteAt pkt 41)) 42).2 pos act hearly
      have hcl : (slice pkt 42 (6 + 8 * byteAt pkt 41)).length ≤ 6 + 8 * byteAt pkt 41 := by unfold slice; simp [List.length_take]
      omega
    · unfold ipv6Walk at hwalk_e
      by_cases hmj : v6PayloadLength pkt = 0 ∧ v6NextHeader pkt = nhHopByHop ∧ v6ValidJumboField pkt = none
      · rw [v6_if_t hmj] at hwalk_e
        by_cases h48 : pkt.length ≥ 48 + 8 * byteAt pkt 41
        · rw [v6_if_t h48] at hwalk_e; dsimp only at hwalk_e
          cases hws : (walkOptions Ipv6Walk.C true 40 0 42 (slice pkt 42 (6 + 8 * byteAt pkt 41))).stop with
          | some err =>
            rw [hws] at hwalk_e
            rcases hwalk_e with hs | ⟨es, heq, hm⟩
            · exact False.elim ((walkOptions_unrec_action Ipv6Walk.C true 40 0 _ 42).1 _ hs pos act rfl)
            · simp only [Except.error.injEq] at heq; subst heq; simp only [List.mem_singleton] at hm; subst hm
              have hstop := (walkOptions_unrec_action Ipv6Walk.C true 40 0 (slice pkt 42 (6 + 8 * byteAt pkt 41)) 42).2 pos act hws
              have hcl : (slice pkt 42 (6 + 8 * byteAt pkt 41)).length ≤ 6 + 8 * byteAt pkt 41 := by unfold slice; simp [List.length_take]
              omega
          | none =>
            rw [hws] at hwalk_e
            rcases hwalk_e with hs | ⟨es, heq, hm⟩
            · exact False.elim ((walkOptions_unrec_action Ipv6Walk.C true 40 0 _ 42).1 _ hs pos act rfl)
            · simp only [Except.error.injEq] at heq; subst heq; simp at hm
        · rw [v6_if_f h48] at hwalk_e
          rcases hwalk_e with hs | ⟨es, heq, hm⟩
          · simp at hs
          · simp only [Except.error.injEq] at heq; subst heq; simp at hm
      · rw [v6_if_f hmj] at hwalk_e
        obtain ⟨hsoft, hres⟩ := walkChain_unrec_action Ipv6Walk.C (v6PacketPayloadLength pkt) (v6PayloadLength pkt)
          (v6Payload pkt) (v6NextHeader pkt) 6 40 true
        rcases hwalk_e with hs | ⟨es, heq, hm⟩
        · exact False.elim (hsoft pos act hs)
        · obtain ⟨_, hlt, _⟩ := hres es pos act heq hm
          have hpl_l : (v6Payload pkt).length ≤ v6PacketPayloadLength pkt := by unfold v6Payload slice; simp [List.length_take]
          unfold limit6 payloadLength6; omega
  | hopByHopMisplaced pos | routingUnrecognized pos | fragmentTooLong pos | jumboMalformed pos =>
    intro hgt
    obtain ⟨_, _, hrest⟩ := he
    rcases hrest with hearly | ⟨_, hwalk_e⟩
    · unfold v6EarlyHbhError at hearly
      split_ifs at hearly with hc
      have hcl : (slice pkt 42 (6 + 8 * byteAt pkt 41)).length ≤ 6 + 8 * byteAt pkt 41 := by unfold slice; simp [List.length_take]
      first
      | (have hjb := walkOptions_jumbo_pos true 40 0 _ 42 pos (by omega) hearly; omega)
      | (exfalso; obtain ⟨h1, h2, h3⟩ := walkOptions_stop_ne3 true 40 0 _ 42 _ hearly
         first | exact h1 pos rfl | exact h2 pos rfl | exact h3 pos rfl)
    · unfold ipv6Walk at hwalk_e
      by_cases hmj : v6PayloadLength pkt = 0 ∧ v6NextHeader pkt = nhHopByHop ∧ v6ValidJumboField pkt = none
      · rw [v6_if_t hmj] at hwalk_e
        by_cases h48 : pkt.length ≥ 48 + 8 * byteAt pkt 41
        · rw [v6_if_t h48] at hwalk_e; dsimp only at hwalk_e
          cases hws : (walkOptions Ipv6Walk.C true 40 0 42 (slice pkt 42 (6 + 8 * byteAt pkt 41))).stop with
          | some err =>
            rw [hws] at hwalk_e
            rcases hwalk_e with hs | ⟨es, heq, hm⟩
            · rcases walkOptions_soft_only _ _ _ _ _ _ hs with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
            · simp only [Except.error.injEq] at heq; subst heq; simp only [List.mem_singleton] at hm; subst hm
              have hcl : (slice pkt 42 (6 + 8 * byteAt pkt 41)).length ≤ 6 + 8 * byteAt pkt 41 := by unfold slice; simp [List.length_take]
              first
              | (have hjb := walkOptions_jumbo_pos true 40 0 _ 42 pos (by omega) hws; omega)
              | (exfalso; obtain ⟨h1, h2, h3⟩ := walkOptions_stop_ne3 true 40 0 _ 42 _ hws
                 first | exact h1 pos rfl | exact h2 pos rfl | exact h3 pos rfl)
          | none =>
            rw [hws] at hwalk_e
            rcases hwalk_e with hs | ⟨es, heq, hm⟩
            · rcases walkOptions_soft_only _ _ _ _ _ _ hs with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
            · simp only [Except.error.injEq] at heq; subst heq; simp at hm; try (subst hm; omega)
        · rw [v6_if_f h48] at hwalk_e
          rcases hwalk_e with hs | ⟨es, heq, hm⟩
          · simp at hs
          · simp only [Except.error.injEq] at heq; subst heq; simp at hm; try (subst hm; omega)
      · rw [v6_if_f hmj] at hwalk_e
        rcases hwalk_e with hs | ⟨es, heq, hm⟩
        · rcases walkChain_soft_only _ _ _ _ _ _ _ _ hs with ⟨_, h⟩ | ⟨_, h⟩ | h <;> cases h
        · have hb := (walkChain_pos_bounds (v6PacketPayloadLength pkt) (v6PayloadLength pkt)
            (v6Payload pkt) (v6NextHeader pkt) 6 40 true (by omega)).2 es _ heq hm
          have hpl_l : (v6Payload pkt).length ≤ v6PacketPayloadLength pkt := by unfold v6Payload slice; simp [List.length_take]
          dsimp only at hb; unfold limit6 payloadLength6; omega
  | _ => trivial

end IpLayerV6
