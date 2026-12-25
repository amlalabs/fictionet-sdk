import IpLayer.Lemmas.V6.Base.ForUs6Loop

/-! # IPv6 option-limit helpers bridging `walkChain` and `walkFrom`

`walkOptions_ok_iff_optionsRaw_ok`, `walkOptions_ok_iff_options_ok`,
`walkChainOptionLimit_none_of_ipv6OptionLimitAt_none`,
`walk_not_reached_of_walkChainOptionLimit`,
`walkFrom_not_reached_of_optionLimit`, and `ipv6OptionLimitAt_hostOf`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6
open scoped Classical

/-- The RFC walk of a packet reaches an upper-layer header or a Fragment header. -/
def Reached : Walk → Prop
  | .upper _ _ | .fragment _ _ => True
  | _ => False

theorem walkOptions_ok_iff_optionsRaw_ok (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (p : Bytes) (mc isHbh : Bool) (hdrPos basePl : Nat) (hbase : basePl = v6PayloadLength p) :
    ∀ (n pos finish : Nat),
      finish ≤ p.length → pos ≤ finish → finish - pos ≤ n →
      ((walkOptions Ipv6Walk.C isHbh hdrPos basePl pos (Ipv6Walk.seg p pos finish)).stop = none ↔
        optionsRaw (hostOf c e4 e6 g4 g6) p mc isHbh n pos finish = .ok) := by
  intro n
  induction n with
  | zero =>
    intro pos finish hfin hle hn
    have heq : pos = finish := by omega
    subst heq
    rw [Ipv6Walk.seg_nil p pos pos (le_refl _), walkOptions.eq_def]
    simp [optionsRaw]
  | succ n ih =>
    intro pos finish hfin hle hn
    by_cases hdone : finish ≤ pos
    · rw [Ipv6Walk.seg_nil p pos finish hdone, walkOptions.eq_def]
      simp [optionsRaw, hdone]
    · have hlt : pos < finish := by omega
      rw [Ipv6Walk.seg_cons p pos finish hfin hlt, walkOptions.eq_def, optionsRaw]
      simp only [hdone, ↓reduceIte]
      have hbpos : (p[pos]'(by omega)).toNat = byteAt p pos := Ipv6Walk.byteAt_get p pos (by omega)
      rw [hbpos]
      by_cases h0 : byteAt p pos = 0
      · simp only [h0, ↓reduceIte]
        exact ih (pos + 1) finish hfin (by omega) (by omega)
      · simp only [h0, ↓reduceIte]
        have hseglen : (Ipv6Walk.seg p (pos + 1) finish).length = finish - (pos + 1) :=
          Ipv6Walk.seg_length p (pos + 1) finish hfin
        cases hrest : Ipv6Walk.seg p (pos + 1) finish with
        | nil =>
          have hfin_eq : pos + 1 = finish := by rw [hrest] at hseglen; simp at hseglen; omega
          have hover : finish < pos + 2 + byteAt p (pos + 1) := by omega
          simp [hover]
        | cons len data =>
          have hpos1 : pos + 1 < finish := by
            have : (Ipv6Walk.seg p (pos + 1) finish).length ≥ 1 := by rw [hrest]; simp
            omega
          have hlen_eq : len.toNat = byteAt p (pos + 1) := by
            have hb1 := Ipv6Walk.byteAt_seg p (pos + 1) finish 0
            rw [hrest] at hb1
            simpa [byteAt, hpos1] using hb1
          have hdata_len : data.length = finish - (pos + 2) := by
            rw [hrest] at hseglen; simp at hseglen; omega
          by_cases hover : finish < pos + 2 + byteAt p (pos + 1)
          · have hgt_d : len.toNat > data.length := by omega
            simp [hover, hgt_d]
          · have hge2 : pos + 2 + byteAt p (pos + 1) ≤ finish := by omega
            have hge_d : ¬ len.toNat > data.length := by omega
            have hdrop_d : data.drop len.toNat = Ipv6Walk.seg p (pos + 2 + byteAt p (pos + 1)) finish := by
              have h1 := Ipv6Walk.seg_drop p (pos + 1) finish (len.toNat + 1)
              rw [hrest, List.drop_succ_cons] at h1
              rw [h1, hlen_eq]; congr 1; omega
            simp only [hover, hge_d, ↓reduceIte]
            by_cases h1 : byteAt p pos = 1
            · have hne5 : ¬ (byteAt p pos = 5 ∧ isHbh = true) := fun h => by omega
              have hne194 : byteAt p pos ≠ 194 := by omega
              rw [v6_if_t h1, v6_if_f hne5, v6_if_f hne194, v6_if_t (Or.inl h1)]
              dsimp only; rw [hdrop_d, hlen_eq]
              exact ih (pos + 2 + byteAt p (pos + 1)) finish hfin (by omega) (by omega)
            · by_cases h5 : byteAt p pos = 5 ∧ isHbh = true
              · have hne194 : byteAt p pos ≠ 194 := fun h => by omega
                rw [v6_if_f h1, v6_if_t h5, v6_if_t h5]
                by_cases hl2 : len.toNat ≠ 2
                · have hl2' : byteAt p (pos + 1) ≠ 2 := by omega
                  rw [v6_if_t hl2, v6_if_t hl2']; simp
                · have hl2' : ¬ byteAt p (pos + 1) ≠ 2 := by omega
                  rw [v6_if_f hl2, v6_if_f hl2']
                  dsimp only; rw [hdrop_d, hlen_eq]
                  exact ih (pos + 2 + byteAt p (pos + 1)) finish hfin (by omega) (by omega)
              · by_cases h194 : byteAt p pos = 194
                · rw [v6_if_f h1, v6_if_f h5, v6_if_t h194, v6_if_f h5, v6_if_t h194]
                  by_cases hhbh : isHbh = true
                  · have hnh : ¬ (¬ isHbh = true) := not_not.mpr hhbh
                    rw [v6_if_f hnh, v6_if_f hnh]
                    by_cases hl4 : len.toNat ≠ 4
                    · have hl4' : byteAt p (pos + 1) ≠ 4 := by omega
                      rw [v6_if_t hl4, v6_if_t hl4']; simp
                    · have hl4' : ¬ byteAt p (pos + 1) ≠ 4 := by omega
                      rw [v6_if_f hl4, v6_if_f hl4', hbase]
                      by_cases hpl0 : v6PayloadLength p ≠ 0
                      · rw [v6_if_t hpl0, v6_if_t hpl0]; simp
                      · rw [v6_if_f hpl0, v6_if_f hpl0]
                        have hbe32 : be32 (data.take len.toNat) 0 = be32 p (pos + 2) := by
                          have hseg_d : data = Ipv6Walk.seg p (pos + 2) finish := by
                            have h1 := Ipv6Walk.seg_drop p (pos + 1) finish 1
                            rw [hrest, List.drop_succ_cons, List.drop_zero] at h1
                            rw [h1]
                          have htk : data.take len.toNat = Ipv6Walk.seg p (pos + 2) (pos + 2 + len.toNat) := by
                            rw [hseg_d, Ipv6Walk.seg_take p (pos + 2) finish len.toNat (by omega)]
                          rw [htk]
                          simp only [Ipv6Walk.be32_eq, Ipv6Walk.byteAt_seg p (pos + 2) (pos + 2 + len.toNat) _]
                          have h0' : pos + 2 + 0 < pos + 2 + len.toNat := by omega
                          have h1' : pos + 2 + 1 < pos + 2 + len.toNat := by omega
                          have h2' : pos + 2 + 2 < pos + 2 + len.toNat := by omega
                          have h3' : pos + 2 + 3 < pos + 2 + len.toNat := by omega
                          simp only [h0', h1', h2', h3', ↓reduceIte, Nat.add_zero]
                        rw [hbe32]
                        by_cases hj : be32 p (pos + 2) ≤ 65535
                        · rw [v6_if_t hj, v6_if_t hj]; simp
                        · rw [v6_if_f hj, v6_if_f hj]
                          dsimp only; rw [hdrop_d, hlen_eq, ← hbase]
                          exact ih (pos + 2 + byteAt p (pos + 1)) finish hfin (by omega) (by omega)
                  · conv_lhs => rw [v6_if_t hhbh]
                    conv_rhs => rw [v6_if_t hhbh]
                    cases mc <;> simp
                · rw [v6_if_f h1, v6_if_f h5, v6_if_f h194, v6_if_f h5, v6_if_f h194]
                  have hkn_f : (hostOf c e4 e6 g4 g6).knownOption6 (byteAt p pos) = false := rfl
                  have hkn_c : Ipv6Walk.C.recognizesOption (byteAt p pos) = false := rfl
                  have hn1k : ¬ (byteAt p pos = 1 ∨ (hostOf c e4 e6 g4 g6).knownOption6 (byteAt p pos) = true) := by simp [h1, hkn_f]
                  rw [v6_if_f hn1k]
                  unfold optionAction
                  by_cases ha0 : byteAt p pos / 64 = 0
                  · have hc0 : Ipv6Walk.C.recognizesOption (byteAt p pos) = true ∨ byteAt p pos / 64 = 0 := Or.inr ha0
                    rw [v6_if_t hc0, v6_if_t ha0]
                    dsimp only; rw [hdrop_d, hlen_eq]
                    exact ih (pos + 2 + byteAt p (pos + 1)) finish hfin (by omega) (by omega)
                  · have hnc0 : ¬ (Ipv6Walk.C.recognizesOption (byteAt p pos) = true ∨ byteAt p pos / 64 = 0) := by simp [hkn_c, ha0]
                    rw [v6_if_f hnc0, v6_if_f ha0]
                    by_cases ha1 : byteAt p pos / 64 = 1
                    · rw [v6_if_t ha1]; simp
                    · rw [v6_if_f ha1]
                      by_cases ha2 : byteAt p pos / 64 = 2
                      · rw [v6_if_t ha2]; simp
                      · rw [v6_if_f ha2]; cases mc <;> simp

theorem walkOptions_ok_iff_options_ok (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (p : Bytes) (mc isHbh : Bool) (hdrPos basePl : Nat) (hbase : basePl = v6PayloadLength p)
    (n pos finish : Nat) (hfin : finish ≤ p.length) (hle : pos ≤ finish) (hn : finish - pos ≤ n) :
    ((walkOptions Ipv6Walk.C isHbh hdrPos basePl pos (Ipv6Walk.seg p pos finish)).stop = none ∧
      optionLimitStop 8 pos 0 0 (Ipv6Walk.seg p pos finish) = none) ↔
    options (hostOf c e4 e6 g4 g6) p mc isHbh n pos finish = .ok := by
  have hsl : slice p pos (finish - pos) = Ipv6Walk.seg p pos finish := by
    rw [Ipv6Walk.slice_seg]; congr 1; omega
  have hraw := walkOptions_ok_iff_optionsRaw_ok c e4 e6 g4 g6 p mc isHbh hdrPos basePl hbase n pos finish hfin hle hn
  unfold options; rw [hsl]
  cases hlim : optionLimitStop 8 pos 0 0 (Ipv6Walk.seg p pos finish) with
  | none => simpa using hraw
  | some rejected =>
    simp only [Option.some_ne_none, and_false, false_iff]
    cases optionsRaw (hostOf c e4 e6 g4 g6) p mc isHbh n pos finish with
    | ok | discard => intro h; cases h
    | problem ptr _ | malformed ptr => dsimp only; split_ifs <;> (intro h; cases h)


theorem walkChainOptionLimit_none_of_ipv6OptionLimitAt_none (p : Bytes)
    (h40 : 40 ≤ p.length) (hv6 : v6Version p = 6) (hfit : limit6 p ≤ p.length)
    (hno_mj : ¬ (v6PayloadLength p = 0 ∧ v6NextHeader p = nhHopByHop ∧ v6ValidJumboField p = none))
    (hlim : ipv6OptionLimitAt Ipv6Walk.C 8 p = none) :
    walkChainOptionLimit Ipv6Walk.C 8 (payloadLength6 p) (byteAt p 6) 6 true 40
      (Ipv6Walk.seg p 40 (limit6 p)) (v6PayloadLength p) = none := by
  have hnot_bad : ¬ (p.length < 40 ∨ v6Version p ≠ 6) := by omega
  have hseg_eq : v6Payload p = Ipv6Walk.seg p 40 (limit6 p) := by
    unfold v6Payload; rw [Ipv6Walk.slice_seg]; rfl
  unfold ipv6OptionLimitAt at hlim
  rw [v6_if_f hnot_bad] at hlim
  cases hearly_lim : v6EarlyHbhLimit Ipv6Walk.C 8 p with
  | some at' => rw [hearly_lim] at hlim; cases hlim
  | none =>
    rw [hearly_lim] at hlim; dsimp only at hlim
    by_cases hearly_err : v6EarlyHbhError Ipv6Walk.C p = none
    · have hnot_stop : ¬ (v6EarlyHbhError Ipv6Walk.C p ≠ none ∨ p.length < 40 + v6PacketPayloadLength p) := by
        unfold limit6 payloadLength6 at hfit; simp [hearly_err]; omega
      rw [v6_if_f hnot_stop, v6_if_f hno_mj, hseg_eq] at hlim
      exact hlim
    · cases he : v6EarlyHbhError Ipv6Walk.C p with
      | none => exact absurd he hearly_err
      | some err =>
        unfold v6EarlyHbhError at he
        by_cases hc : v6PayloadLength p = 0 ∧ v6NextHeader p = nhHopByHop ∧ p.length ≥ 48 + 8 * byteAt p 41
        · rw [v6_if_t hc] at he
          unfold v6EarlyHbhLimit at hearly_lim
          rw [v6_if_t hc] at hearly_lim
          have hvj_some : ∃ j, v6ValidJumboField p = some j := by
            cases hvj : v6ValidJumboField p with
            | none => exact absurd ⟨hc.1, hc.2.1, hvj⟩ hno_mj
            | some j => exact ⟨j, rfl⟩
          obtain ⟨j, hvj⟩ := hvj_some
          have hj_gt : 65535 < j.2 := by
            unfold v6ValidJumboField at hvj
            cases h1 : v6JumboField p with
            | none => rw [h1] at hvj; simp at hvj
            | some j0 =>
              rw [h1] at hvj; simp only [Option.filter] at hvj
              split at hvj
              · rename_i hg; simp only [Option.some.injEq] at hvj; subst hvj; exact of_decide_eq_true hg
              · simp at hvj
          have hpl_gt : 65535 < payloadLength6 p := by
            unfold payloadLength6 v6PacketPayloadLength; rw [hc.1, hvj]; simp; omega
          have hb41_lt : byteAt p 41 < 256 := by
            unfold byteAt; cases p[41]? with | none => decide | some b => exact b.toNat_lt
          have hseglen : (Ipv6Walk.seg p 40 (limit6 p)).length = payloadLength6 p := by
            rw [Ipv6Walk.seg_length p 40 (limit6 p) hfit]; unfold limit6; omega
          have hb41_seg : byteAt (Ipv6Walk.seg p 40 (limit6 p)) 1 = byteAt p 41 := by
            rw [Ipv6Walk.byteAt_seg p 40 (limit6 p) 1]; simp [show 40 + 1 < limit6 p by unfold limit6; omega]
          have hcontent : slice (Ipv6Walk.seg p 40 (limit6 p)) 2 (8 + 8 * byteAt p 41 - 2) =
              slice p 42 (6 + 8 * byteAt p 41) := by
            rw [Ipv6Walk.slice_seg]; unfold Ipv6Walk.seg slice
            rw [List.take_drop, List.drop_drop, List.take_take,
              show min (40 + (2 + (8 + 8 * byteAt p 41 - 2))) (limit6 p) = 42 + (6 + 8 * byteAt p 41) by unfold limit6; omega,
              ← List.take_drop]
          have hnh0 : byteAt p 6 = nhHopByHop := hc.2.1
          rw [walkChainOptionLimit.eq_def, hnh0,
            v6_if_f (by decide : ¬ nhHopByHop = nhNoNext),
            v6_if_f (by decide : ¬ (nhHopByHop = nhHopByHop ∧ ¬ true = true)),
            v6_if_t (Or.inl rfl : nhHopByHop = nhHopByHop ∨ nhHopByHop = nhDestination ∨ nhHopByHop = nhRouting),
            v6_if_f (by omega : ¬ (Ipv6Walk.seg p 40 (limit6 p)).length < 2),
            v6_dif_t (by rw [hb41_seg, hseglen]; omega)]
          dsimp only
          rw [hb41_seg, v6_if_f (by decide : ¬ nhHopByHop = nhRouting), hcontent, hc.1,
            show decide (nhHopByHop = nhHopByHop) = true from rfl, he]
          cases hopt_lim : optionLimitStop 8 42 0 0 (slice p 42 (6 + 8 * byteAt p 41)) with
          | none => rfl
          | some at' =>
            dsimp only at hearly_lim
            rw [hopt_lim, he] at hearly_lim
            dsimp only at hearly_lim ⊢
            by_cases hob : optionErrorBefore at' (some err) = true
            · rw [v6_if_t hob]
            · rw [v6_if_f hob] at hearly_lim; cases hearly_lim
        · rw [v6_if_f hc] at he; cases he


theorem walk_not_reached_of_walkChainOptionLimit (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (p : Bytes) (hfit : limit6 p ≤ p.length)
    (hno_mj : ¬ (v6PayloadLength p = 0 ∧ v6NextHeader p = nhHopByHop ∧ v6ValidJumboField p = none)) :
    ∀ (fuel nh nhPos pos : Nat) (first : Bool) (q : Nat),
      40 ≤ pos → pos ≤ limit6 p → limit6 p - pos < fuel →
      (first = true → nh = v6NextHeader p ∧ pos = 40) →
      walkChainOptionLimit Ipv6Walk.C 8 (payloadLength6 p) nh nhPos first pos
        (Ipv6Walk.seg p pos (limit6 p)) (v6PayloadLength p) = some q →
      ¬ Reached (walk (hostOf c e4 e6 g4 g6) p (limit6 p) (multicast6 (destination6 p)) fuel nh pos nhPos first) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ h _ _; omega
  | succ f ih =>
    intro nh nhPos pos first q hpos40 hposle hfuel hfirst hlim hwk
    have hseglen : (Ipv6Walk.seg p pos (limit6 p)).length = limit6 p - pos :=
      Ipv6Walk.seg_length p pos (limit6 p) hfit
    have hseg_b : ∀ k, pos + k < limit6 p → byteAt (Ipv6Walk.seg p pos (limit6 p)) k = byteAt p (pos + k) :=
      fun k hk => by rw [Ipv6Walk.byteAt_seg p pos (limit6 p) k]; simp [hk]
    rw [walkChainOptionLimit.eq_def] at hlim
    rw [walk] at hwk
    by_cases h59 : nh = 59
    · rw [v6_if_t (show nh = nhNoNext from h59)] at hlim; cases hlim
    have hne59 : nh ≠ nhNoNext := h59
    rw [v6_if_f hne59] at hlim; rw [v6_if_f h59] at hwk
    by_cases h0f : nh = 0 ∧ first = false
    · have hc : nh = nhHopByHop ∧ ¬ first = true := ⟨h0f.1, by simp [h0f.2]⟩
      rw [v6_if_t hc] at hlim; cases hlim
    have hnc0f : ¬ (nh = nhHopByHop ∧ ¬ first = true) := by
      intro ⟨a, b⟩; exact h0f ⟨a, Bool.eq_false_iff.mpr b⟩
    rw [v6_if_f hnc0f] at hlim; rw [v6_if_f h0f] at hwk
    by_cases h44 : nh = 44
    · have hc44 : nh = nhFragment := h44
      have hne_ext : ¬ (nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting) := by
        unfold nhHopByHop nhDestination nhRouting; omega
      rw [v6_if_f hne_ext, v6_if_t hc44] at hlim; rw [v6_if_t h44] at hwk
      by_cases hpl : payloadLength6 p > 65535
      · rw [v6_if_t hpl] at hlim; cases hlim
      rw [v6_if_f hpl] at hlim hwk
      by_cases hlt8 : (Ipv6Walk.seg p pos (limit6 p)).length < 8
      · rw [v6_dif_t hlt8] at hlim; cases hlim
      have hge8 : ¬ limit6 p < pos + 8 := by omega
      have hbe2 : be16 (Ipv6Walk.seg p pos (limit6 p)) 2 = be16 p (pos + 2) := by
        rw [Ipv6Walk.be16_eq, Ipv6Walk.be16_eq, hseg_b 2 (by omega), hseg_b 3 (by omega)]
      have hb0 : byteAt (Ipv6Walk.seg p pos (limit6 p)) 0 = byteAt p pos := hseg_b 0 (by omega)
      rw [v6_dif_f hlt8] at hlim; rw [v6_if_f hge8] at hwk; dsimp only at hlim hwk; rw [hbe2, hb0] at hlim
      by_cases h00 : be16 p (pos + 2) / 8 = 0 ∧ byteAt p pos = 0
      · rw [v6_if_t (show be16 p (pos + 2) / 8 = 0 ∧ byteAt p pos = nhHopByHop from h00)] at hlim; cases hlim
      rw [v6_if_f (show ¬ (be16 p (pos + 2) / 8 = 0 ∧ byteAt p pos = nhHopByHop) from h00)] at hlim
      rw [v6_if_f h00] at hwk
      by_cases hatom : be16 p (pos + 2) / 8 = 0 ∧ ¬ (be16 p (pos + 2) % 2 = 1)
      · have hatom_w : be16 p (pos + 2) / 8 = 0 ∧ be16 p (pos + 2) % 2 = 0 := ⟨hatom.1, by omega⟩
        rw [v6_if_t hatom, Ipv6Walk.seg_drop] at hlim; rw [v6_if_t hatom_w] at hwk
        exact ih (byteAt p pos) pos (pos + 8) false q (by omega) (by omega) (by omega) (fun h => by cases h) hlim hwk
      · rw [v6_if_f hatom] at hlim; cases hlim
    rw [v6_if_f h44] at hwk
    by_cases hext : nh = 0 ∨ nh = 60 ∨ nh = 43
    · have hcext : nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting := by
        unfold nhHopByHop nhDestination nhRouting; omega
      have hmj_f : ¬ (first = true ∧ nh = 0 ∧ v6PayloadLength p = 0 ∧ (validJumbo6 p).isNone = true) := by
        intro ⟨hf1, hnh0, hpl0, hvj⟩
        have hvj' : v6ValidJumboField p = none := by
          unfold validJumbo6 at hvj; cases hv : v6ValidJumboField p with | none => rfl | some _ => simp [hv] at hvj
        exact hno_mj ⟨hpl0, by rw [← (hfirst hf1).1, hnh0]; rfl, hvj'⟩
      have hmj_b : (first && (nh == 0) && (v6PayloadLength p == 0) && (validJumbo6 p).isNone) = false :=
        Bool.eq_false_iff.mpr (fun h => by
          simp only [Bool.and_eq_true, beq_iff_eq] at h; exact hmj_f ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩)
      rw [v6_if_t hcext] at hlim; rw [v6_if_t hext] at hwk
      simp only [hmj_b, Bool.false_eq_true, ↓reduceIte] at hwk
      by_cases hl2 : (Ipv6Walk.seg p pos (limit6 p)).length < 2
      · rw [v6_if_t hl2] at hlim; cases hlim
      rw [v6_if_f hl2] at hlim
      have hb1 : byteAt (Ipv6Walk.seg p pos (limit6 p)) 1 = byteAt p (pos + 1) := hseg_b 1 (by omega)
      by_cases hfit8 : 8 + 8 * byteAt (Ipv6Walk.seg p pos (limit6 p)) 1 ≤ (Ipv6Walk.seg p pos (limit6 p)).length
      · have hge8 : ¬ limit6 p < pos + (8 + 8 * byteAt p (pos + 1)) := by rw [hb1, hseglen] at hfit8; omega
        have hb0 : byteAt (Ipv6Walk.seg p pos (limit6 p)) 0 = byteAt p pos := hseg_b 0 (by omega)
        have hdrop_eq : (Ipv6Walk.seg p pos (limit6 p)).drop (8 + 8 * byteAt p (pos + 1)) =
            Ipv6Walk.seg p (pos + (8 + 8 * byteAt p (pos + 1))) (limit6 p) :=
          Ipv6Walk.seg_drop p pos (limit6 p) (8 + 8 * byteAt p (pos + 1))
        rw [v6_dif_t hfit8] at hlim; rw [v6_if_f hge8] at hwk; dsimp only at hlim hwk
        rw [hb1, hb0, hdrop_eq] at hlim
        by_cases h43 : nh = 43
        · have h43r : nh = nhRouting := h43
          rw [v6_if_t h43r] at hlim; rw [v6_if_t h43] at hwk
          have hsegL : byteAt (slice (Ipv6Walk.seg p pos (limit6 p)) 2 (8 + 8 * byteAt p (pos + 1) - 2)) 1 =
              byteAt p (pos + 3) := by
            rw [Ipv6Walk.slice_seg]; unfold Ipv6Walk.seg
            rw [List.take_drop, List.drop_drop, List.take_take,
              show min (pos + (2 + (8 + 8 * byteAt p (pos + 1) - 2))) (limit6 p) =
                pos + (8 + 8 * byteAt p (pos + 1)) by omega]
            have := Ipv6Walk.byteAt_seg p (pos + 2) (pos + (8 + 8 * byteAt p (pos + 1))) 1
            unfold Ipv6Walk.seg at this
            rw [this]; simp [show pos + 2 + 1 < pos + (8 + 8 * byteAt p (pos + 1)) by omega]
          rw [hsegL] at hlim
          by_cases hsl0 : byteAt p (pos + 3) = 0
          · have hne0 : ¬ byteAt p (pos + 3) ≠ 0 := not_not.mpr hsl0
            rw [v6_if_f hne0] at hlim; rw [v6_if_t hsl0] at hwk
            exact ih (byteAt p pos) pos (pos + (8 + 8 * byteAt p (pos + 1))) false q
              (by omega) (by omega) (by omega) (fun h => by cases h) hlim hwk
          · rw [v6_if_t hsl0] at hlim; cases hlim
        · have hne43 : nh ≠ nhRouting := h43
          rw [v6_if_f hne43] at hlim; rw [v6_if_f h43] at hwk
          have hcontent : slice (Ipv6Walk.seg p pos (limit6 p)) 2 (8 + 8 * byteAt p (pos + 1) - 2) =
              Ipv6Walk.seg p (pos + 2) (pos + (8 + 8 * byteAt p (pos + 1))) := by
            rw [Ipv6Walk.slice_seg]; unfold Ipv6Walk.seg
            rw [List.take_drop, List.drop_drop, List.take_take]; congr 1; congr 1; omega
          rw [hcontent] at hlim
          have hbeqh : decide (nh = nhHopByHop) = (nh == 0) := by
            unfold nhHopByHop; cases h : (nh == 0) <;> simp_all
          rw [hbeqh] at hlim
          have hopt_iff := walkOptions_ok_iff_options_ok c e4 e6 g4 g6 p (multicast6 (destination6 p)) (nh == 0)
            pos (v6PayloadLength p) rfl (8 + 8 * byteAt p (pos + 1) - 2) (pos + 2)
            (pos + (8 + 8 * byteAt p (pos + 1))) (by omega) (by omega) (by omega)
          cases hopt_lim : optionLimitStop 8 (pos + 2) 0 0
              (Ipv6Walk.seg p (pos + 2) (pos + (8 + 8 * byteAt p (pos + 1)))) with
          | some at' =>
            have hnok : options (hostOf c e4 e6 g4 g6) p (multicast6 (destination6 p)) (nh == 0)
                (8 + 8 * byteAt p (pos + 1) - 2) (pos + 2) (pos + (8 + 8 * byteAt p (pos + 1))) ≠ .ok :=
              fun h => by rw [(hopt_iff.mpr h).2] at hopt_lim; cases hopt_lim
            cases ho : options (hostOf c e4 e6 g4 g6) p (multicast6 (destination6 p)) (nh == 0)
                (8 + 8 * byteAt p (pos + 1) - 2) (pos + 2) (pos + (8 + 8 * byteAt p (pos + 1))) with
            | ok => exact absurd ho hnok
            | discard | problem _ _ | malformed _ => rw [ho] at hwk; cases hwk
          | none =>
            rw [hopt_lim] at hlim; dsimp only at hlim
            cases hws : (walkOptions Ipv6Walk.C (nh == 0) pos (v6PayloadLength p) (pos + 2)
                (Ipv6Walk.seg p (pos + 2) (pos + (8 + 8 * byteAt p (pos + 1))))).stop with
            | some _ => rw [hws] at hlim; cases hlim
            | none =>
              rw [hws] at hlim
              rw [hopt_iff.mp ⟨hws, hopt_lim⟩] at hwk; dsimp only at hwk
              exact ih (byteAt p pos) pos (pos + (8 + 8 * byteAt p (pos + 1))) false q
                (by omega) (by omega) (by omega) (fun h => by cases h) hlim hwk
      · rw [v6_dif_f hfit8] at hlim; cases hlim
    · have hncext : ¬ (nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting) := by
        unfold nhHopByHop nhDestination nhRouting; omega
      rw [v6_if_f hncext, v6_if_f (show nh ≠ nhFragment from h44)] at hlim; cases hlim

theorem walkFrom_not_reached_of_optionLimit (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (p : Bytes) (hfit : limit6 p ≤ p.length)
    (h40 : 40 ≤ p.length) (hv6 : v6Version p = 6)
    {q : Nat} (hlim : ipv6OptionLimitAt Ipv6Walk.C 8 p = some q) :
    ¬ Reached (walkFrom (hostOf c e4 e6 g4 g6) p (limit6 p) (byteAt p 6) 40 6 true) := by
  intro hwk
  have hnot_bad : ¬ (p.length < 40 ∨ v6Version p ≠ 6) := by omega
  unfold ipv6OptionLimitAt at hlim
  rw [v6_if_f hnot_bad] at hlim
  cases hearly : v6EarlyHbhLimit Ipv6Walk.C 8 p with
  | some at' =>
    unfold v6EarlyHbhLimit at hearly
    by_cases hc : v6PayloadLength p = 0 ∧ v6NextHeader p = nhHopByHop ∧ p.length ≥ 48 + 8 * byteAt p 41
    · rw [v6_if_t hc] at hearly
      cases hopt_lim : optionLimitStop 8 42 0 0 (slice p 42 (6 + 8 * byteAt p 41)) with
      | none => dsimp only at hearly; rw [hopt_lim] at hearly; cases hearly
      | some at'' =>
        unfold walkFrom at hwk; rw [walk] at hwk
        have hnh0 : byteAt p 6 = 0 := hc.2.1
        rw [v6_if_f (by omega : ¬ byteAt p 6 = 59),
          v6_if_f (show ¬ (byteAt p 6 = 0 ∧ true = false) from fun ⟨_, h⟩ => by cases h),
          v6_if_f (by omega : ¬ byteAt p 6 = 44),
          v6_if_t (Or.inl hnh0 : byteAt p 6 = 0 ∨ byteAt p 6 = 60 ∨ byteAt p 6 = 43)] at hwk
        by_cases hmj : (validJumbo6 p).isNone = true
        · have hmj_t : (true && (byteAt p 6 == 0) && (v6PayloadLength p == 0) && (validJumbo6 p).isNone) = true := by
            simp [hnh0, hc.1, hmj]
          rw [hmj_t] at hwk; dsimp only at hwk; rw [v6_if_t rfl] at hwk
          by_cases h48 : p.length < 40 + (8 + 8 * byteAt p (40 + 1))
          · rw [v6_if_t h48] at hwk; split at hwk <;> cases hwk
          · rw [v6_if_f h48, v6_if_f (by omega : ¬ byteAt p 6 = 43)] at hwk
            cases ho : options (hostOf c e4 e6 g4 g6) p (multicast6 (destination6 p))
                (byteAt p 6 == 0) (8 + 8 * byteAt p (40 + 1) - 2) (40 + 2)
                (40 + (8 + 8 * byteAt p (40 + 1))) <;> (rw [ho] at hwk; cases hwk)
        · have hmj_f : (true && (byteAt p 6 == 0) && (v6PayloadLength p == 0) && (validJumbo6 p).isNone) = false :=
            Bool.eq_false_iff.mpr (fun h => by simp only [Bool.and_eq_true] at h; exact hmj h.2)
          simp only [hmj_f, Bool.false_eq_true, ↓reduceIte] at hwk
          by_cases hlt : limit6 p < 40 + (8 + 8 * byteAt p (40 + 1))
          · rw [v6_if_t hlt] at hwk; split at hwk <;> cases hwk
          · rw [v6_if_f hlt, v6_if_f (by omega : ¬ byteAt p 6 = 43)] at hwk
            have hopt_iff := walkOptions_ok_iff_options_ok c e4 e6 g4 g6 p (multicast6 (destination6 p))
              (byteAt p 6 == 0) 40 (v6PayloadLength p) rfl (8 + 8 * byteAt p (40 + 1) - 2) (40 + 2)
              (40 + (8 + 8 * byteAt p (40 + 1))) (by omega) (by omega) (by omega)
            have hseg_eq : Ipv6Walk.seg p (40 + 2) (40 + (8 + 8 * byteAt p (40 + 1))) =
                slice p 42 (6 + 8 * byteAt p 41) := by
              rw [Ipv6Walk.slice_seg, show (40 + 1 : Nat) = 41 from rfl]; congr 1; omega
            have hnok : options (hostOf c e4 e6 g4 g6) p (multicast6 (destination6 p))
                (byteAt p 6 == 0) (8 + 8 * byteAt p (40 + 1) - 2) (40 + 2)
                (40 + (8 + 8 * byteAt p (40 + 1))) ≠ .ok := fun h => by
              have h2 := (hopt_iff.mpr h).2
              rw [hseg_eq, hopt_lim] at h2; cases h2
            cases ho : options (hostOf c e4 e6 g4 g6) p (multicast6 (destination6 p))
                (byteAt p 6 == 0) (8 + 8 * byteAt p (40 + 1) - 2) (40 + 2)
                (40 + (8 + 8 * byteAt p (40 + 1))) with
            | ok => exact absurd ho hnok
            | discard | problem _ _ | malformed _ => rw [ho] at hwk; cases hwk
    · rw [v6_if_f hc] at hearly; cases hearly
  | none =>
    rw [hearly] at hlim; dsimp only at hlim
    by_cases hstop : v6EarlyHbhError Ipv6Walk.C p ≠ none ∨ p.length < 40 + v6PacketPayloadLength p
    · rw [v6_if_t hstop] at hlim; cases hlim
    rw [v6_if_f hstop] at hlim
    by_cases hmj : v6PayloadLength p = 0 ∧ v6NextHeader p = nhHopByHop ∧ v6ValidJumboField p = none
    · unfold walkFrom at hwk; rw [walk] at hwk
      have hnh0 : byteAt p 6 = 0 := hmj.2.1
      have hmj_t : (true && (byteAt p 6 == 0) && (v6PayloadLength p == 0) && (validJumbo6 p).isNone) = true := by
        simp [hnh0, hmj.1, validJumbo6, hmj.2.2]
      rw [v6_if_f (by omega : ¬ byteAt p 6 = 59),
        v6_if_f (show ¬ (byteAt p 6 = 0 ∧ true = false) from fun ⟨_, h⟩ => by cases h),
        v6_if_f (by omega : ¬ byteAt p 6 = 44),
        v6_if_t (Or.inl hnh0 : byteAt p 6 = 0 ∨ byteAt p 6 = 60 ∨ byteAt p 6 = 43)] at hwk
      rw [hmj_t] at hwk; dsimp only at hwk; rw [v6_if_t rfl] at hwk
      by_cases h48 : p.length < 40 + (8 + 8 * byteAt p (40 + 1))
      · rw [v6_if_t h48] at hwk; split at hwk <;> cases hwk
      · rw [v6_if_f h48, v6_if_f (by omega : ¬ byteAt p 6 = 43)] at hwk
        cases ho : options (hostOf c e4 e6 g4 g6) p (multicast6 (destination6 p))
            (byteAt p 6 == 0) (8 + 8 * byteAt p (40 + 1) - 2) (40 + 2)
            (40 + (8 + 8 * byteAt p (40 + 1))) <;> (rw [ho] at hwk; cases hwk)
    rw [v6_if_f hmj] at hlim
    have hseg_eq : v6Payload p = Ipv6Walk.seg p 40 (limit6 p) := by
      unfold v6Payload; rw [Ipv6Walk.slice_seg]; rfl
    rw [hseg_eq] at hlim
    exact walk_not_reached_of_walkChainOptionLimit c e4 e6 g4 g6 p hfit hmj
      (limit6 p + 1) (byteAt p 6) 6 40 true q (le_refl _) (by unfold limit6; omega)
      (by unfold limit6; omega) (fun _ => ⟨rfl, rfl⟩) hlim hwk

/-! ## The limits do not depend on the host -/

theorem walkChainOptionLimit_hostOf (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (most pl nh nhPos : Nat) (fromHdr : Bool) (pos : Nat) (l : Bytes) (basePl : Nat) :
    walkChainOptionLimit (protocolConfig6 (hostOf c e4 e6 g4 g6)) most pl nh nhPos fromHdr pos l basePl =
      walkChainOptionLimit Ipv6Walk.C most pl nh nhPos fromHdr pos l basePl := by
  refine v6_bytes_strong_rec (P := fun l => ∀ nh nhPos fromHdr pos,
    walkChainOptionLimit (protocolConfig6 (hostOf c e4 e6 g4 g6)) most pl nh nhPos fromHdr pos l basePl =
      walkChainOptionLimit Ipv6Walk.C most pl nh nhPos fromHdr pos l basePl) (fun l ih => ?_) l nh nhPos fromHdr pos
  intro nh nhPos fromHdr pos
  conv_lhs => rw [walkChainOptionLimit.eq_def]
  conv_rhs => rw [walkChainOptionLimit.eq_def]
  by_cases h2 : l.length < 2
  · have h8 : l.length < 8 := by omega
    simp only [h2, h8, ↓reduceIte, ↓reduceDIte]
  · have header := ih (l.drop (8 + 8 * byteAt l 1)) (by simp [List.length_drop]; omega)
      (byteAt l 0) pos false (pos + (8 + 8 * byteAt l 1))
    have fragment := ih (l.drop 8) (by simp [List.length_drop]; omega) (byteAt l 0) pos false (pos + 8)
    simp only [header, fragment, walkOptions_hostOf]

theorem ipv6OptionLimitAt_hostOf (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (most : Nat) (b : Bytes) :
    ipv6OptionLimitAt (protocolConfig6 (hostOf c e4 e6 g4 g6)) most b = ipv6OptionLimitAt Ipv6Walk.C most b := by
  simp only [ipv6OptionLimitAt, v6EarlyHbhLimit, earlyHbhError_hostOf, walkOptions_hostOf, walkChainOptionLimit_hostOf]

end IpLayerV6
