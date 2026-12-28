import FictionetRouter.Groups.options_fault_loop
import Library
import Ipv4Options
import RouterProofs.Effect.Options.EndOf
import RouterProofs.Effect.Options.OnceBit
import RouterProofs.Effect.Options.FaultIn
import RouterProofs.Effect.Options.Valid

/-! # Checking IPv4 header options for router faults

`options.fault` terminates on every slice of at most 60 octets, and when it
returns `none` on a header of 20..60 octets, every option in the header
satisfies `OptionsOk`. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Options

private theorem optBad_false_to_route (sz ptr fl : Nat) (k : Nat)
    (hk : k = 7 ∨ k = 131 ∨ k = 137)
    (h : Ipv4Options.optBadD (Ipv4Options.snd .Receive) (Ipv4Options.dlv .Receive) k sz ptr fl = false) :
    RouteOptOk sz ptr := by
  have hk68 : k ≠ 68 := by omega
  have hrb : Ipv4Options.routeBad sz ptr = false := by
    unfold Ipv4Options.optBadD Ipv4Options.optBad Ipv4Options.openBad Ipv4Options.dlv at h
    simp only [Bool.false_and, Bool.or_false, hk68, ↓reduceIte] at h
    have hdisj : k = 131 ∨ k = 137 ∨ k = 7 := by omega
    simp only [hdisj, ↓reduceIte] at h
    exact h
  unfold Ipv4Options.routeBad at hrb
  simp only [decide_eq_false_iff_not, not_or, not_and, not_lt] at hrb
  obtain ⟨h3, hmod, h4, hstep⟩ := hrb
  refine ⟨h3, by omega, h4, fun hle => ?_⟩
  have := hstep hle
  omega

private theorem optBad_false_to_ts_u8 (sz ptr : Nat) (fl : U8)
    (h : Ipv4Options.optBadD (Ipv4Options.snd .Receive) (Ipv4Options.dlv .Receive) 68 sz ptr fl.val = false) :
    TimestampOptOk sz ptr fl.val := by
  have hfl_lt : fl.val < 256 := fl.hBounds
  have htb : Ipv4Options.tsBad false sz ptr fl.val = false := by
    unfold Ipv4Options.optBadD Ipv4Options.optBad Ipv4Options.openBad
      Ipv4Options.snd Ipv4Options.dlv at h
    simpa using h
  unfold Ipv4Options.tsBad at htb
  simp only [decide_eq_false_iff_not, not_or, not_and, not_lt, true_and] at htb
  obtain ⟨h4, h5, hfl, hovf, hstep⟩ := htb
  refine ⟨h4, h5, by tauto, fun hlt => ?_, fun hle => ?_⟩
  · have hne : fl.val / 16 ≠ 15 := hovf hlt
    omega
  · have := hstep hle
    exact ⟨by omega, by omega⟩

/-- If `ip.check_v4_option_contents_loop copy L .Receive pos seen = ok (.Ok ())`
and `copy` matches `header` on `0..L` with `L = header.length ≤ 60`, then
`OptionsOkFrom header pos.val`. -/
private theorem check_loop_ok_to_optionsOkFrom (header : Slice U8) (copy : Array U8 60#usize)
    (L : Usize) (hL : L.val = header.length) (h60 : header.length ≤ 60)
    (hcopy : ∀ idx, idx < header.length → copy.val[idx]! = header.val[idx]!) :
    ∀ (k : Nat) (pos : Usize) (seen : U8), L.val - pos.val ≤ k →
      fictionet_proto_ip.ip.check_v4_option_contents_loop copy L .Receive pos seen = ok (.Ok ()) →
      OptionsOkFrom header pos.val := by
  intro k
  induction k with
  | zero =>
    intro pos seen hk _
    unfold OptionsOkFrom
    have hnot : ¬ pos.val < header.length := by omega
    simp only [hnot, ↓reduceDIte]
  | succ k ih =>
    intro pos seen hk hok
    by_cases hlt : pos.val < header.length
    · have hltL : pos.val < L.val := by omega
      have hlt' : pos < L := by scalar_tac
      rw [fictionet_proto_ip.ip.check_v4_option_contents_loop] at hok
      simp only [hlt', ↓reduceIte] at hok
      obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
      obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
      obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
      obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
      obtain ⟨c, _, hok⟩ := Library.bind_ok_inv hok
      obtain ⟨cf, hcf, hok⟩ := Library.bind_ok_inv hok
      cases cf with
      | Break residual =>
        cases residual with
        | Ok x => cases x
        | Err _ =>
          simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at hok
          obtain ⟨_, _, hok'⟩ := Library.bind_ok_inv hok
          cases Library.ok_inj hok'
      | Continue x =>
        obtain ⟨nr, hnr, hok⟩ := Library.bind_ok_inv hok
        obtain ⟨cf1, hcf1, hok⟩ := Library.bind_ok_inv hok
        cases cf1 with
        | Break residual =>
          cases residual with
          | Ok x => cases x
          | Err _ =>
            simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from] at hok
            obtain ⟨_, _, hok'⟩ := Library.bind_ok_inv hok
            cases Library.ok_inj hok'
        | Continue q =>
          have hnr_ok : nr = .Ok q := by
            cases nr with
            | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf1
            | Ok q' =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq,
                core.ops.control_flow.ControlFlow.Continue.injEq] at hcf1
              rw [hcf1]
          have hns := Ipv4Options.next_spec copy pos L .Receive hltL (by omega)
          rw [hnr, hnr_ok, WP.spec_ok] at hns
          have hoct : ∀ idx, idx < header.length → Ipv4Options.oct copy idx = header.val[idx]!.val := by
            intro idx hidx
            unfold Ipv4Options.oct
            have h60' : idx < 60 := by omega
            simp only [h60', ↓reduceIte, hcopy idx hidx]
          unfold OptionsOkFrom
          simp only [hlt, ↓reduceDIte]
          rcases hns with ⟨hk0, hq⟩ | ⟨hk1, q', hq, hqval⟩ | ⟨_, _, hbad⟩ |
              ⟨_, _, _, _, _, hbad⟩ | ⟨hk2, hp1, hsz2, hfit, hgood, q', hq, hqval⟩
          · rw [hoct pos.val hlt] at hk0
            simp only [hk0, ↓reduceIte]
          · rw [hoct pos.val hlt] at hk1
            simp only [hk1, ↓reduceIte]
            cases hq
            have hrest := ih q x (by omega) hok
            rw [← hqval]; exact hrest
          · cases hbad
          · cases hbad
          · rw [hoct pos.val hlt] at hk2
            have hn0 : header.val[pos.val]!.val ≠ 0 := by omega
            have hn1 : header.val[pos.val]!.val ≠ 1 := by omega
            have hp1h : pos.val + 1 < header.length := by omega
            have hsz_eq : Ipv4Options.oct copy (pos.val + 1) = header.val[pos.val + 1]!.val :=
              hoct (pos.val + 1) hp1h
            rw [hsz_eq] at hsz2 hfit hgood hqval
            simp only [hn0, hn1, ↓reduceIte]
            cases hq
            refine ⟨hp1h, hsz2, by omega, fun hrk => ?_, fun htk => ?_, fun _ => ?_⟩
            · have h2lt : pos.val + 2 < header.length := by
                have hrt : Ipv4Options.routeBad header.val[pos.val + 1]!.val
                    (Ipv4Options.oct copy (pos.val + 2)) = false := by
                  unfold Ipv4Options.optBadD Ipv4Options.optBad Ipv4Options.openBad
                    Ipv4Options.dlv at hgood
                  have hk68 : header.val[pos.val]!.val ≠ 68 := by omega
                  have hdisj : header.val[pos.val]!.val = 131 ∨ header.val[pos.val]!.val = 137 ∨
                      header.val[pos.val]!.val = 7 := by omega
                  rw [hoct pos.val hlt] at hgood
                  simp only [Bool.false_and, Bool.or_false, hk68, hdisj, ↓reduceIte] at hgood
                  exact hgood
                unfold Ipv4Options.routeBad at hrt
                simp only [decide_eq_false_iff_not, not_or] at hrt
                omega
              rw [hoct pos.val hlt, hoct (pos.val + 2) h2lt] at hgood
              exact optBad_false_to_route _ _ _ _ hrk hgood
            · have h3lt : pos.val + 3 < header.length := by
                have htb : Ipv4Options.tsBad false header.val[pos.val + 1]!.val
                    (Ipv4Options.oct copy (pos.val + 2)) (Ipv4Options.oct copy (pos.val + 3)) = false := by
                  unfold Ipv4Options.optBadD Ipv4Options.optBad Ipv4Options.openBad
                    Ipv4Options.snd Ipv4Options.dlv at hgood
                  rw [hoct pos.val hlt, htk] at hgood
                  simpa using hgood
                unfold Ipv4Options.tsBad at htb
                simp only [decide_eq_false_iff_not, not_or] at htb
                omega
              rw [hoct pos.val hlt, htk, hoct (pos.val + 2) (by omega), hoct (pos.val + 3) h3lt] at hgood
              exact optBad_false_to_ts_u8 _ _ _ hgood
            · have hrest := ih q x (by omega) hok
              rw [← hqval]; exact hrest
    · unfold OptionsOkFrom
      simp only [hlt, ↓reduceDIte]

theorem fault_loop_spec (header : Slice U8) (copy : Array U8 60#usize)
    (seen : U8) (j : Usize) (h60 : header.length ≤ 60) :
    options.fault_loop header copy seen j ⦃ r =>
      r = none →
      j.val ≥ header.length ∨
      fictionet_proto_ip.ip.check_v4_option_contents copy (Slice.len header) .Receive = ok (.Ok ()) ⦄ := by
  have hfit : header.length + 256 ≤ Usize.max := by scalar_tac
  generalize hk : header.length - j.val = k
  induction k using Nat.strong_induction_on generalizing seen j with
  | _ k ih =>
    subst hk
    rw [options.fault_loop]
    by_cases hlt : j < Slice.len header
    · simp only [hlt, ↓reduceIte]
      have hj : j.val < header.length := by scalar_tac
      step as ⟨b, _⟩
      step with once_bit_spec b as ⟨once, _⟩
      simp only [lift, bind_ok]
      by_cases hdup : (seen &&& once) != 0#u8
      · simp only [hdup, ↓reduceIte, WP.spec_ok]
        intro h; cases h
      · simp only [hdup, Bool.false_eq_true, ↓reduceIte]
        step with end_of_progress header j hj hfit as ⟨e, hlt_e, hle_e⟩
        obtain ⟨cr, hcr_eq, _⟩ := Library.ok_of_spec (Ipv4Options.contents_total copy e .Receive (by omega))
        rw [hcr_eq, bind_ok]
        cases cr with
        | Ok u =>
          apply WP.spec_mono (ih (header.length - e.val) (by omega) (seen ||| once) e rfl)
          intro r hr hr_none
          rcases hr hr_none with hge | hfull
          · right
            have he_len : e = Slice.len header := UScalar.eq_of_val_eq (by scalar_tac)
            rw [← he_len]
            exact hcr_eq
          · exact Or.inr hfull
        | Err _ =>
          step as ⟨s, _⟩
          step with fault_in_spec s as ⟨off, hoff⟩
          step as ⟨j4, _⟩
          intro h; cases h
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      intro _
      left; scalar_tac

theorem fault_total (header : Slice U8) (h60 : header.length ≤ 60) :
    options.fault header ⦃ _ => True ⦄ := by
  unfold options.fault
  step as ⟨s, back, hs, hsl, hback⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s header
    (by simp [hsl, Slice.length]) as ⟨s1, _⟩
  apply WP.spec_mono (fault_loop_spec header (back s1) 0#u8 20#usize h60)
  intro _ _; trivial

theorem fault_spec (header : Slice U8) (h20 : 20 ≤ header.length) (h60 : header.length ≤ 60) :
    options.fault header ⦃ r => r = none → OptionsOk header ⦄ := by
  unfold options.fault
  step as ⟨s, back, hs, hsl, hback⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s header
    (by simp [hsl, Slice.length]) as ⟨s1, hs1⟩
  have hcopy : ∀ idx, idx < header.length → (back s1).val[idx]! = header.val[idx]! := by
    intro idx hidx
    have h60a : (Array.repeat 60#usize 0#u8).val.length = 60 := (Array.repeat 60#usize 0#u8).property
    have hhl : header.val.length = header.length := rfl
    rw [hback, hs1]
    simp only [List.getElem!_eq_getElem?_getD,
      List.setSlice!_getElem?_middle (Array.repeat 60#usize 0#u8).val header.val 0 idx
        ⟨Nat.zero_le idx, by omega, by omega⟩,
      Nat.sub_zero]
  apply WP.spec_mono (fault_loop_spec header (back s1) 0#u8 20#usize h60)
  intro r hr hr_none
  refine ⟨h20, h60, ?_⟩
  rcases hr hr_none with hge | hfull
  · unfold OptionsOkFrom
    have hnot : ¬ 20 < header.length := by scalar_tac
    simp only [hnot, ↓reduceDIte]
  · exact check_loop_ok_to_optionsOkFrom header (back s1) (Slice.len header)
      (by scalar_tac) h60 hcopy header.length 20#usize 0#u8 (by scalar_tac) hfull

end RouterProofs.Effect.Options
