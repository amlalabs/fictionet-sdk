import LinkLayer.Lemmas.Progress.Deadline
import LinkLayer.Top.Form.Agree

/-! # A deadline missed in the form is not made up by later events, settings included -/

open Aeneas Aeneas.Std Result
open LinkLayerState LinkDriven
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerForm

/-- Once `missedDeadline = true`, no `linkConfigRfc c₀` extension can reach `Done`. -/
theorem linkConfig_missedDeadline_not_finishable {c₀ : _root_.Link.Calls.Config}
    {cs : LinkConfigState} (hm : cs.state.nd.missedDeadline = true) :
    ∀ ext cs', Machines.Rfc.Runs (fun x => x = cs) (LinkConfigStep c₀) ext cs' →
      ¬ _root_.Link.Calls.Done (effectiveConfig c₀ cs') cs'.state := by
  intro ext cs' hruns
  have hm' : cs'.state.nd.missedDeadline = true := by
    induction hruns with
    | nil h0 => subst h0; exact hm
    | @snoc _ _ _ ev _ hstep ih =>
      cases ev with
      | normal _ | directAddress4 _ | directRequest6 _ _ _ _ =>
        exact LinkLayerProgress.step_missedDeadline_mono hstep.1 ih
      | directSetIpv4Broadcasts _ | directSetAddress _ => rw [hstep]; exact ih
      | directLearn4 _ _ _ => rw [hstep.2]; exact ih
  intro hdone
  have hf := hdone.2.2.1
  rw [hm'] at hf
  cases hf

/-- A `linkConfigRfc c₀` log reaching `missedDeadline = true` is never recoverable. -/
theorem linkConfig_missedDeadline_not_recoverable {c₀ : _root_.Link.Calls.Config}
    {l : List LinkConfigEv} {cs : LinkConfigState}
    (hrun : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    (hm : cs.state.nd.missedDeadline = true) :
    ∀ t, ¬ (linkConfigRfc c₀).Recoverable l t := by
  rintro t ⟨ext, -, -, cs_fin, hrun_all, hdone⟩
  obtain ⟨cs₁, hrun₁, hrun_ext⟩ := LinkLayerProgress.runs_split_append hrun_all
  obtain ⟨-, hag⟩ := linkConfigRuns_agree hrun hrun₁
  have hm₁ : cs₁.state.nd.missedDeadline = true := by rw [← hag.missedDeadline_eq]; exact hm
  exact linkConfig_missedDeadline_not_finishable hm₁ ext cs_fin hrun_ext hdone

/-- Once overdue with no deferral at or after `t`, no `Own` `From t` extension
in `linkConfigRfc c₀` can reach `Done`. -/
theorem linkConfig_overdue_not_finishable {c₀ : _root_.Link.Calls.Config}
    {cs : LinkConfigState} {t : Nat}
    (hod : cs.state.nd.Overdue (effectiveConfig c₀ cs) t)
    (hnd : ∀ x, t ≤ x → cs.state.nd.deferrals x = none) :
    ∀ ext cs', Machines.Rfc.Runs (fun x => x = cs) (LinkConfigStep c₀) ext cs' →
      (∀ e ∈ ext, (linkConfigRfc c₀).Own e) →
      (linkConfigRfc c₀).From t ext →
      ¬ _root_.Link.Calls.Done (effectiveConfig c₀ cs') cs'.state := by
  intro ext
  induction ext generalizing cs with
  | nil =>
    intro cs' hruns _ _
    have hcs : cs' = cs := LinkLayerProgress.runs_nil_eq hruns
    subst hcs
    exact LinkLayerProgress.overdue_not_done hod
  | cons ev rest ih =>
    intro cs' hruns hown hfrom hdone
    obtain ⟨cs₁, hstep, hruns₁⟩ := LinkLayerProgress.runs_cons_split hruns
    have hown_ev := hown ev (by simp)
    have hrest_own : ∀ e ∈ rest, (linkConfigRfc c₀).Own e := fun x hx => hown x (by simp [hx])
    have hrest_from : (linkConfigRfc c₀).From t rest := fun x hx t' ht' => hfrom x (by simp [hx]) t' ht'
    cases ev with
    | normal e =>
      have hown_e : (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).Own e := hown_ev
      cases htime : (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).time e with
      | none =>
        have hod₁ : cs₁.state.nd.Overdue (effectiveConfig c₀ cs₁) t := by
          have h := LinkLayerProgress.untimed_own_preserves_overdue hstep.1 hown_e htime hod
          simpa [effectiveConfig, hstep.2] using h
        have hnd₁ : ∀ x, t ≤ x → cs₁.state.nd.deferrals x = none := by
          rw [LinkLayerProgress.untimed_own_keeps_deferrals hstep.1 hown_e htime]; exact hnd
        exact ih hod₁ hnd₁ cs' hruns₁ hrest_own hrest_from hdone
      | some t' =>
        have hle : t ≤ t' := hfrom (.normal e) (by simp) t' htime
        have hod' := LinkLayerProgress.overdue_mono hod hle hnd
        have hm₁ := LinkLayerProgress.timed_step_sets_missed hstep.1 htime hod'
        exact linkConfig_missedDeadline_not_finishable hm₁ rest cs' hruns₁ hdone
    | directAddress4 rq =>
      have hnd_eq : cs₁.state.nd = cs.state.nd := by
        have hs := hstep.1
        cases rq with
        | install _ => simp [_root_.Link.Calls.Step] at hs; rw [hs]; split <;> rfl
        | withdraw _ => simp [_root_.Link.Calls.Step] at hs; rw [hs]
      have hod₁ : cs₁.state.nd.Overdue (effectiveConfig c₀ cs₁) t := by
        simpa [effectiveConfig, hstep.2, hnd_eq] using hod
      have hnd₁ : ∀ x, t ≤ x → cs₁.state.nd.deferrals x = none := by
        rw [hnd_eq]; exact hnd
      exact ih hod₁ hnd₁ cs' hruns₁ hrest_own hrest_from hdone
    | directSetIpv4Broadcasts bs =>
      have hnd_eq : cs₁.state.nd = cs.state.nd := by rw [hstep]; rfl
      have hod₁ : cs₁.state.nd.Overdue (effectiveConfig c₀ cs₁) t := by
        rw [hnd_eq]; exact hod
      have hnd₁ : ∀ x, t ≤ x → cs₁.state.nd.deferrals x = none := by
        rw [hnd_eq]; exact hnd
      exact ih hod₁ hnd₁ cs' hruns₁ hrest_own hrest_from hdone
    | directSetAddress address =>
      have hnd_eq : cs₁.state.nd = cs.state.nd := by rw [hstep]; rfl
      exact ih (by rw [hnd_eq]; exact hod) (by rw [hnd_eq]; exact hnd) cs' hruns₁ hrest_own hrest_from hdone
    | directLearn4 address mac clock =>
      have hnd_eq : cs₁.state.nd = cs.state.nd := by rw [hstep.2]; rfl
      exact ih (by rw [hnd_eq]; exact hod) (by rw [hnd_eq]; exact hnd) cs' hruns₁ hrest_own hrest_from hdone
    | directRequest6 t' rq own' reports =>
      have hle : t ≤ t' := hfrom (.directRequest6 t' rq own' reports) (by simp) t' rfl
      have hod' := LinkLayerProgress.overdue_mono hod hle hnd
      have hm₁ := LinkLayerProgress.timed_step_sets_missed hstep.1 rfl hod'
      exact linkConfig_missedDeadline_not_finishable hm₁ rest cs' hruns₁ hdone

/-- An overdue `linkConfigRfc c₀` state with no deferrals at or after `t` is not recoverable at `t`. -/
theorem linkConfig_overdue_not_recoverable {c₀ : _root_.Link.Calls.Config}
    {l : List LinkConfigEv} {cs : LinkConfigState} {t : Nat}
    (hrun : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    (hod : cs.state.nd.Overdue (effectiveConfig c₀ cs) t)
    (hnd : ∀ x, t ≤ x → cs.state.nd.deferrals x = none) :
    ¬ (linkConfigRfc c₀).Recoverable l t := by
  rintro ⟨ext, hown, hfrom, cs_fin, hrun_all, hdone⟩
  obtain ⟨cs₁, hrun₁, hrun_ext⟩ := LinkLayerProgress.runs_split_append hrun_all
  obtain ⟨hb_eq, hag⟩ := linkConfigRuns_agree hrun hrun₁
  have hod₁ : cs₁.state.nd.Overdue (effectiveConfig c₀ cs₁) t := by
    have h := (hag.overdue_iff (c := effectiveConfig c₀ cs) t).mp hod
    simpa [effectiveConfig, hb_eq] using h
  have hnd₁ : ∀ x, t ≤ x → cs₁.state.nd.deferrals x = none := by
    rw [← hag.deferrals_eq]; exact hnd
  exact linkConfig_overdue_not_finishable hod₁ hnd₁ ext cs_fin hrun_ext hown hfrom hdone

end LinkLayerForm
