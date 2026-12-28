import FictionetRouter.Groups.options_RECORD
import RouterProofs.Effect.Options.EndOf
import RouterProofs.Effect.Options.Stamp

/-! # Recording route and timestamp IPv4 options

`options.record` walks the IPv4 options area of a well-formed header, writing
the router address into Record Route and stamping Internet Timestamp, while
preserving header length and `SourceRoutesOk` for the subsequent `follow_route`. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Options

theorem optionsOkFrom_congr (h1 h2 : Slice U8) (j : Nat)
    (hlen : h1.length = h2.length)
    (heq : ∀ idx, j ≤ idx → idx < h1.length → h1.val[idx]! = h2.val[idx]!)
    (hok : OptionsOkFrom h1 j) : OptionsOkFrom h2 j := by
  generalize hk : h1.length - j = k
  induction k using Nat.strong_induction_on generalizing j with
  | _ k ih =>
    subst hk
    unfold OptionsOkFrom at hok ⊢
    by_cases hj : j < h1.length
    · have hj2 : j < h2.length := by omega
      simp only [hj, ↓reduceDIte] at hok
      simp only [hj2, ↓reduceDIte]
      have hkj : h1.val[j]! = h2.val[j]! := heq j (Nat.le_refl _) hj
      rw [← hkj]
      split at hok <;> rename_i hk0
      · simp only [hk0, ↓reduceIte]
      · simp only [hk0, ↓reduceIte]
        split at hok <;> rename_i hk1
        · simp only [hk1, ↓reduceIte]
          exact ih (h1.length - (j + 1)) (by omega) (j + 1)
            (fun idx hge hlt => heq idx (by omega) hlt) hok rfl
        · simp only [hk1, ↓reduceIte]
          obtain ⟨h1lt, h2sz, hle, hrt, hts, hrest⟩ := hok
          have hsz : h1.val[j + 1]! = h2.val[j + 1]! := heq (j + 1) (by omega) h1lt
          rw [← hsz]
          refine ⟨by omega, h2sz, by omega, fun hrk => ?_, fun htk => ?_, fun _ => ?_⟩
          · have hrt' := hrt hrk
            have h2lt : j + 2 < h1.length := by have := hrt'.1; omega
            rw [← heq (j + 2) (by omega) h2lt]
            exact hrt'
          · have hts' := hts htk
            have h2lt : j + 2 < h1.length := by have := hts'.1; omega
            have h3lt : j + 3 < h1.length := by have := hts'.1; omega
            rw [← heq (j + 2) (by omega) h2lt, ← heq (j + 3) (by omega) h3lt]
            exact hts'
          · exact ih (h1.length - (j + h1.val[j + 1]!.val)) (by omega) _
              (fun idx hge hlt => heq idx (by omega) hlt) (hrest h2sz) rfl
    · have hj2 : ¬ j < h2.length := by omega
      simp only [hj2, ↓reduceDIte]

theorem record_loop_spec {D : Type} (hOwns : OwnsTotal D)
    (header : Slice U8) (ports : Slice (interface.Port D))
    (orig : rules.Origin) (me : Array U8 4#usize) (clock : U32) (j : Usize)
    (h20 : 20 ≤ header.length) (h60 : header.length ≤ 60)
    (hj20 : 20 ≤ j.val)
    (hok : OptionsOkFrom header j.val) :
    options.record_loop header ports orig me clock j ⦃ header' =>
      header'.length = header.length ∧
      (∀ idx, idx < j.val → header'.val[idx]! = header.val[idx]!) ∧
      SourceRoutesOkFrom header' j.val ⦄ := by
  generalize hk : header.length - j.val = k
  induction k using Nat.strong_induction_on generalizing header j with
  | _ k ih =>
    subst hk
    have hfit : header.length + 256 ≤ Usize.max := by scalar_tac
    rw [options.record_loop]
    by_cases hlt : j < Slice.len header
    · simp only [hlt, ↓reduceIte]
      have hj : j.val < header.length := by scalar_tac
      step with end_of_spec header j hj hfit as ⟨e, hlt_e, hle_e, he0, he1, he2⟩
      step as ⟨kind, hkind⟩
      have hkind_eq : kind = header.val[j.val]! := by
        rw [hkind, getElem!_pos header.val j.val hj]
      unfold OptionsOkFrom at hok
      simp only [hj, ↓reduceDIte] at hok
      by_cases hrec : kind = options.RECORD
      · simp only [hrec, ↓reduceIte]
        have hplen : header.val.length = header.length := rfl
        have hkval : header.val[j.val]!.val = 7 := by rw [← hkind_eq, hrec]; unfold options.RECORD; rfl
        have hk0 : header.val[j.val]!.val ≠ 0 := by omega
        have hk1 : header.val[j.val]!.val ≠ 1 := by omega
        simp only [hk0, hk1, ↓reduceIte] at hok
        obtain ⟨h1lt, h2sz, hfit_e, hrt, _, hrest⟩ := hok
        have hrt7 : RouteOptOk header.val[j.val + 1]!.val header.val[j.val + 2]!.val :=
          hrt (Or.inl hkval)
        have hsz3 : 3 ≤ header.val[j.val + 1]!.val := hrt7.1
        have he_eq : e.val = j.val + header.val[j.val + 1]!.val :=
          he2 (fun hc => hk0 (congrArg UScalar.val hc))
              (fun hc => hk1 (congrArg UScalar.val hc)) h1lt h2sz hfit_e
        step as ⟨i2, hi2⟩
        step as ⟨ptr, hptr⟩
        have hptr_eq : ptr = header.val[j.val + 2]! := by
          rw [hptr, ← getElem!_pos header.val i2.val (by omega), hi2]
        step as ⟨i4, hi4⟩
        step as ⟨sz, hsz⟩
        have hsz_eq : sz = header.val[j.val + 1]! := by
          rw [hsz, ← getElem!_pos header.val i4.val (by omega), hi4]
        by_cases hle : ptr <= sz
        · simp only [hle, ↓reduceIte]
          have hple : header.val[j.val + 2]!.val ≤ header.val[j.val + 1]!.val := by
            have : ptr.val ≤ sz.val := by scalar_tac
            rw [hptr_eq, hsz_eq] at this; exact this
          obtain ⟨_, hroom⟩ := hrt7.2.2.2 hple
          have hp4 : 4 ≤ header.val[j.val + 2]!.val := hrt7.2.2.1
          step as ⟨i6, hi6⟩
          have hi6_eq : i6 = header.val[j.val + 2]! := by
            rw [hi6, ← getElem!_pos header.val i2.val (by omega), hi2]
          step as ⟨i7, hi7⟩
          have hi7_val : i7.val = header.val[j.val + 2]!.val := by
            rw [hi7, U8.cast_Usize_val_eq, hi6_eq]
          step as ⟨i8, hi8⟩
          step as ⟨slot, hslot⟩
          have hslot_ge : j.val + 3 ≤ slot.val := by omega
          have hslot_le : slot.val + 4 ≤ e.val := by omega
          step as ⟨i9, hi9⟩
          step as ⟨s, back, hs, hsl, hback⟩
          simp only [lift, bind_ok]
          step with core.slice.Slice.copy_from_slice.step_spec _ s (Array.to_slice me)
            (by simp [hsl, hi9, Array.to_slice, Slice.length]) as ⟨s2, hs2⟩
          have hlen1 : (back s2).length = header.length := by
            show (back s2).val.length = header.val.length
            rw [hback, Slice.setSlice!_val]; simp [List.length_setSlice!]
          have hblen : (back s2).val.length = (back s2).length := rfl
          have hpre1 : ∀ idx, idx < slot.val → (back s2).val[idx]! = header.val[idx]! := by
            intro idx hidx
            rw [hback, Slice.setSlice!_val]
            simp only [List.getElem!_eq_getElem?_getD,
              List.setSlice!_getElem?_prefix header.val s2.val slot.val idx hidx]
          have hpost1 : ∀ idx, e.val ≤ idx → idx < header.length →
              (back s2).val[idx]! = header.val[idx]! := by
            intro idx hidx _
            rw [hback, Slice.setSlice!_val]
            have hls2 : s2.val.length = 4 := by rw [hs2]; simp [Array.to_slice]
            simp only [List.getElem!_eq_getElem?_getD,
              List.setSlice!_getElem?_suffix header.val s2.val slot.val idx (by omega)]
          step as ⟨i10, hi10⟩
          have hi10_eq : i10 = header.val[j.val + 2]! := by
            have : i10 = (back s2).val[j.val + 2]! := by
              rw [hi10, ← getElem!_pos (back s2).val i2.val (by omega), hi2]
            rw [this, hpre1 (j.val + 2) (by omega)]
          have hi10_le : i10.val + 4 < 256 := by rw [hi10_eq]; omega
          step as ⟨i11, hi11⟩
          step as ⟨s3, hs3⟩
          have hlen3 : s3.length = header.length := by
            show s3.val.length = header.val.length
            rw [hs3, Slice.set_val_eq, List.length_set]
            exact hlen1
          have hpre3 : ∀ idx, idx < j.val + 2 → s3.val[idx]! = header.val[idx]! := by
            intro idx hidx
            rw [hs3, Slice.set_val_eq, ← hpre1 idx (by omega)]
            have hne : i2.val ≠ idx := by omega
            simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne hne]
          have hpost3 : ∀ idx, e.val ≤ idx → idx < header.length →
              s3.val[idx]! = header.val[idx]! := by
            intro idx hidx hlt'
            rw [hs3, Slice.set_val_eq, ← hpost1 idx hidx hlt']
            have hne : i2.val ≠ idx := by omega
            simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne hne]
          have hrest3 : OptionsOkFrom s3 e.val :=
            optionsOkFrom_congr header s3 e.val hlen3.symm
              (fun idx hge hlt' => (hpost3 idx hge hlt').symm) (by rw [he_eq]; exact hrest h2sz)
          apply WP.spec_mono (ih (s3.length - e.val) (by omega) s3 e (by omega) (by omega)
            (by omega) hrest3 rfl)
          rintro header' ⟨hlen', hpre', hsr'⟩
          refine ⟨hlen'.trans hlen3, fun idx hidx => ?_, ?_⟩
          · rw [hpre' idx (by omega), hpre3 idx (by omega)]
          · unfold SourceRoutesOkFrom
            have hj' : j.val < header'.length := by omega
            simp only [hj', ↓reduceDIte]
            have hk' : header'.val[j.val]! = header.val[j.val]! := by
              rw [hpre' j.val (by omega), hpre3 j.val (by omega)]
            have hsz' : header'.val[j.val + 1]! = header.val[j.val + 1]! := by
              rw [hpre' (j.val + 1) (by omega), hpre3 (j.val + 1) (by omega)]
            rw [hk', hsz']
            simp only [hk0, hk1, ↓reduceIte]
            refine ⟨by omega, h2sz, by omega, fun h => by omega, fun _ => ?_⟩
            rw [← he_eq]; exact hsr'
        · simp only [hle, ↓reduceIte]
          have hrest_e : OptionsOkFrom header e.val := by rw [he_eq]; exact hrest h2sz
          apply WP.spec_mono (ih (header.length - e.val) (by omega) header e h20 h60
            (by omega) hrest_e rfl)
          rintro header' ⟨hlen', hpre', hsr'⟩
          refine ⟨hlen', fun idx hidx => hpre' idx (by omega), ?_⟩
          unfold SourceRoutesOkFrom
          have hj' : j.val < header'.length := by omega
          simp only [hj', ↓reduceDIte]
          have hk' : header'.val[j.val]! = header.val[j.val]! := hpre' j.val (by omega)
          have hsz' : header'.val[j.val + 1]! = header.val[j.val + 1]! := hpre' (j.val + 1) (by omega)
          rw [hk', hsz']
          simp only [hk0, hk1, ↓reduceIte]
          refine ⟨by omega, h2sz, by omega, fun h => by omega, fun _ => ?_⟩
          rw [← he_eq]; exact hsr'
      · simp only [hrec, ↓reduceIte]
        by_cases hts : kind = options.TIMESTAMP
        · simp only [hts, ↓reduceIte]
          have hkval : header.val[j.val]!.val = 68 := by rw [← hkind_eq, hts]; unfold options.TIMESTAMP; rfl
          have hk0 : header.val[j.val]!.val ≠ 0 := by omega
          have hk1 : header.val[j.val]!.val ≠ 1 := by omega
          simp only [hk0, hk1, ↓reduceIte] at hok
          obtain ⟨h1lt, h2sz, hfit_e, _, htsOk, hrest⟩ := hok
          have hts68 := htsOk hkval
          have he_eq : e.val = j.val + header.val[j.val + 1]!.val :=
            he2 (fun hc => hk0 (congrArg UScalar.val hc))
                (fun hc => hk1 (congrArg UScalar.val hc)) h1lt h2sz hfit_e
          step as ⟨s, back, hs, hsl, hback⟩
          have hsl_eq : s.length = header.val[j.val + 1]!.val := by
            rw [hsl, he_eq]; omega
          have hs_get : ∀ off, off < s.length → s.val[off]! = header.val[j.val + off]! := by
            intro off hoff
            have hplen : header.val.length = header.length := rfl
            rw [hs]
            simp only [List.getElem!_eq_getElem?_getD,
              List.getElem?_slice j.val e.val off header.val ⟨by omega, by omega⟩]
          have hs1 : s.val[1]!.val = s.length := by
            rw [hs_get 1 (by have := hts68.1; omega), hsl_eq]
          have hsOk : TimestampOptOk s.val[1]!.val s.val[2]!.val s.val[3]!.val := by
            have h4 : 4 ≤ s.length := by have := hts68.1; omega
            rw [hs_get 1 (by omega), hs_get 2 (by omega), hs_get 3 (by omega)]
            exact hts68
          step with stamp_spec hOwns s ports orig me clock (by omega) hs1 hsOk
            as ⟨s1, hs1_len, hs1_b0, hs1_b1⟩
          have hlen1 : (back s1).length = header.length := by
            show (back s1).val.length = header.val.length
            rw [hback, Slice.setSlice!_val]
            simp [List.length_setSlice!]
          have hpre1 : ∀ idx, idx < j.val → (back s1).val[idx]! = header.val[idx]! := by
            intro idx hidx
            rw [hback, Slice.setSlice!_val]
            simp only [List.getElem!_eq_getElem?_getD,
              List.setSlice!_getElem?_prefix header.val s1.val j.val idx hidx]
          have hpost1 : ∀ idx, e.val ≤ idx → idx < header.length →
              (back s1).val[idx]! = header.val[idx]! := by
            intro idx hidx _
            rw [hback, Slice.setSlice!_val]
            have hls1 : s1.val.length = e.val - j.val := by
              show s1.length = e.val - j.val; rw [hs1_len, hsl]
            simp only [List.getElem!_eq_getElem?_getD,
              List.setSlice!_getElem?_suffix header.val s1.val j.val idx (by omega)]
          have hmid1 : ∀ off, off < s1.length → (back s1).val[j.val + off]! = s1.val[off]! := by
            intro off hoff
            have hplen : header.val.length = header.length := rfl
            rw [hback, Slice.setSlice!_val]
            have hls1 : s1.val.length = e.val - j.val := by
              show s1.length = e.val - j.val; rw [hs1_len, hsl]
            simp only [List.getElem!_eq_getElem?_getD,
              List.setSlice!_getElem?_middle header.val s1.val j.val (j.val + off)
                ⟨Nat.le_add_right _ _, by omega, by omega⟩,
              Nat.add_sub_cancel_left]
          have hrest1 : OptionsOkFrom (back s1) e.val :=
            optionsOkFrom_congr header (back s1) e.val hlen1.symm
              (fun idx hge hlt' => (hpost1 idx hge hlt').symm) (by rw [he_eq]; exact hrest h2sz)
          apply WP.spec_mono (ih ((back s1).length - e.val) (by omega) (back s1) e
            (by omega) (by omega) (by omega) hrest1 rfl)
          rintro header' ⟨hlen', hpre', hsr'⟩
          refine ⟨hlen'.trans hlen1, fun idx hidx => ?_, ?_⟩
          · rw [hpre' idx (by omega), hpre1 idx hidx]
          · unfold SourceRoutesOkFrom
            have hj' : j.val < header'.length := by omega
            simp only [hj', ↓reduceDIte]
            have hk' : header'.val[j.val]! = header.val[j.val]! := by
              rw [hpre' j.val (by omega)]
              have h0lt : 0 < s1.length := by have := hts68.1; omega
              simpa using (hmid1 0 h0lt).trans (hs1_b0.trans (hs_get 0 (by omega)))
            have hsz' : header'.val[j.val + 1]! = header.val[j.val + 1]! := by
              rw [hpre' (j.val + 1) (by omega)]
              have h1lt' : 1 < s1.length := by have := hts68.1; omega
              exact (hmid1 1 h1lt').trans (hs1_b1.trans (hs_get 1 (by omega)))
            rw [hk', hsz']
            simp only [hk0, hk1, ↓reduceIte]
            refine ⟨by omega, h2sz, by omega, fun h => by omega, fun _ => ?_⟩
            rw [← he_eq]; exact hsr'
        · simp only [hts, ↓reduceIte]
          by_cases hk0 : header.val[j.val]!.val = 0
          · have he_end : e.val = header.length := he0 (UScalar.eq_of_val_eq hk0)
            have hrest_e : OptionsOkFrom header e.val := by
              unfold OptionsOkFrom
              have hnot : ¬ e.val < header.length := by omega
              simp only [hnot, ↓reduceDIte]
            apply WP.spec_mono (ih (header.length - e.val) (by omega) header e h20 h60
              (by omega) hrest_e rfl)
            rintro header' ⟨hlen', hpre', _⟩
            refine ⟨hlen', fun idx hidx => hpre' idx (by omega), ?_⟩
            unfold SourceRoutesOkFrom
            have hj' : j.val < header'.length := by omega
            simp only [hj', ↓reduceDIte]
            rw [hpre' j.val (by omega)]
            simp only [hk0, ↓reduceIte]
          · simp only [hk0, ↓reduceIte] at hok
            by_cases hk1 : header.val[j.val]!.val = 1
            · simp only [hk1, ↓reduceIte] at hok
              have he_1 : e.val = j.val + 1 := he1 (UScalar.eq_of_val_eq hk1)
              have hrest_e : OptionsOkFrom header e.val := by rw [he_1]; exact hok
              apply WP.spec_mono (ih (header.length - e.val) (by omega) header e h20 h60
                (by omega) hrest_e rfl)
              rintro header' ⟨hlen', hpre', hsr'⟩
              refine ⟨hlen', fun idx hidx => hpre' idx (by omega), ?_⟩
              unfold SourceRoutesOkFrom
              have hj' : j.val < header'.length := by omega
              simp only [hj', ↓reduceDIte]
              rw [hpre' j.val (by omega)]
              simp only [hk1, ↓reduceIte]
              rw [← he_1]; exact hsr'
            · simp only [hk1, ↓reduceIte] at hok
              obtain ⟨h1lt, h2sz, hfit_e, hrt, _, hrest⟩ := hok
              have he_eq : e.val = j.val + header.val[j.val + 1]!.val :=
                he2 (fun hc => hk0 (congrArg UScalar.val hc))
                    (fun hc => hk1 (congrArg UScalar.val hc)) h1lt h2sz hfit_e
              have hrest_e : OptionsOkFrom header e.val := by rw [he_eq]; exact hrest h2sz
              apply WP.spec_mono (ih (header.length - e.val) (by omega) header e h20 h60
                (by omega) hrest_e rfl)
              rintro header' ⟨hlen', hpre', hsr'⟩
              refine ⟨hlen', fun idx hidx => hpre' idx (by omega), ?_⟩
              unfold SourceRoutesOkFrom
              have hj' : j.val < header'.length := by omega
              simp only [hj', ↓reduceDIte]
              have hk' : header'.val[j.val]! = header.val[j.val]! := hpre' j.val (by omega)
              have hsz' : header'.val[j.val + 1]! = header.val[j.val + 1]! := hpre' (j.val + 1) (by omega)
              rw [hk', hsz']
              simp only [hk0, hk1, ↓reduceIte]
              refine ⟨by omega, h2sz, by omega, fun hsrk => ?_, fun _ => ?_⟩
              · have hrt' := hrt (Or.inr hsrk)
                have h2lt : j.val + 2 < e.val := by have := hrt'.1; omega
                rw [hpre' (j.val + 2) h2lt]
                exact hrt'
              · rw [← he_eq]; exact hsr'
    · rw [ite_eq_right hlt, WP.spec_ok]
      refine ⟨rfl, fun _ _ => rfl, ?_⟩
      unfold SourceRoutesOkFrom
      have hnot : ¬ j.val < header.length := by scalar_tac
      simp only [hnot, ↓reduceDIte]

theorem record_spec {D : Type} (hOwns : OwnsTotal D)
    (header : Slice U8) (ports : Slice (interface.Port D))
    (orig : rules.Origin) (me : Array U8 4#usize) (clock : U32)
    (hok : OptionsOk header) :
    options.record header ports orig me clock ⦃ header' =>
      header'.length = header.length ∧ SourceRoutesOk header' ⦄ := by
  apply WP.spec_mono (record_loop_spec hOwns header ports orig me clock 20#usize hok.1 hok.2.1
    (by decide) hok.2.2)
  rintro header' ⟨hlen, _, hsr⟩
  exact ⟨hlen, by rw [hlen]; exact hok.1, by rw [hlen]; exact hok.2.1, hsr⟩

end RouterProofs.Effect.Options
