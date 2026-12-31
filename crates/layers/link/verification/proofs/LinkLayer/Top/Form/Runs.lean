import LinkLayer.Lemmas.Progress.NsKind
import LinkLayer.Lemmas.Progress.OwnNodup
import LinkLayer.Top.Deps.Clock
import LinkLayer.Top.Form.Rule

/-! # What every run of the form keeps: its clock, its solicitations, its addresses -/

open Aeneas Aeneas.Std Result
open LinkLayerState LinkLayerTop LinkDriven

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

theorem linkConfigRuns_clock_eq_latest {c₀ : _root_.Link.Calls.Config}
    {l : List LinkConfigEv} {cs : LinkConfigState}
    (hrun : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs) :
    cs.state.arp.clock = (linkConfigRfc c₀).latest l := by
  induction hrun with
  | nil h0 => subst h0; rfl
  | @snoc log cs₁ cs₂ ev _ hstep ih =>
    rw [Machines.Calls.latest_append]
    cases ev with
    | normal e =>
      have hc := step_clock hstep.1
      have htime : (linkConfigRfc c₀).time (.normal e) =
          (_root_.Link.Calls.rfc (effectiveConfig c₀ cs₁)).time e := rfl
      cases ht : (_root_.Link.Calls.rfc (effectiveConfig c₀ cs₁)).time e with
      | none =>
        rw [ht] at hc
        simp only [Machines.Rfc.latest, htime, ht, Option.getD_none, Nat.max_zero]
        omega
      | some t =>
        rw [ht] at hc
        simp only [Machines.Rfc.latest, htime, ht, Option.getD_some, Nat.max_zero]
        omega
    | directAddress4 rq =>
      have hc : cs₂.state.arp.clock = cs₁.state.arp.clock := by
        have h := step_clock hstep.1
        simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using h
      have hlat : (linkConfigRfc c₀).latest [.directAddress4 rq] = 0 := by
        simp [Machines.Rfc.latest, linkConfigRfc, Machines.Rfc.ofSteps]
      rw [hlat, ← ih]; omega
    | directSetIpv4Broadcasts bs =>
      have hclk : cs₂.state.arp.clock = cs₁.state.arp.clock := by rw [hstep]; rfl
      have hlat : (linkConfigRfc c₀).latest [.directSetIpv4Broadcasts bs] = 0 := by
        simp [Machines.Rfc.latest, linkConfigRfc, Machines.Rfc.ofSteps]
      rw [hlat, ← ih]; omega
    | directSetAddress address =>
      have hclk : cs₂.state.arp.clock = cs₁.state.arp.clock := by rw [hstep]; rfl
      have hlat : (linkConfigRfc c₀).latest [.directSetAddress address] = 0 := by
        simp [Machines.Rfc.latest, linkConfigRfc, Machines.Rfc.ofSteps]
      rw [hlat, ← ih]; omega
    | directLearn4 address mac clock =>
      have hclk : cs₂.state.arp.clock = cs₁.state.arp.clock := by rw [hstep.2]; rfl
      have hlat : (linkConfigRfc c₀).latest [.directLearn4 address mac clock] = 0 := by
        simp [Machines.Rfc.latest, linkConfigRfc, Machines.Rfc.ofSteps]
      rw [hlat, ← ih]; omega
    | directRequest6 t rq own' reports =>
      have hc : cs₁.state.arp.clock ≤ t ∧ cs₂.state.arp.clock = t := by
        have h := step_clock hstep.1
        simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using h
      have hlat : (linkConfigRfc c₀).latest [.directRequest6 t rq own' reports] = t := by
        simp [Machines.Rfc.latest, linkConfigRfc, Machines.Rfc.ofSteps]
      rw [hlat, ← ih]; omega

/-- The last event of the log is at Link's clock. -/
theorem linkConfigRuns_latest {c₀ c : _root_.Link.Calls.Config} {l : List LinkConfigEv} {cs : LinkConfigState}
    {s : lm.State} (runs : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    (inv : StateInv c s cs.state) : (linkConfigRfc c₀).latest l = s.now.val := by
  rw [← linkConfigRuns_clock_eq_latest runs]
  exact inv.clock_eq

theorem linkConfigRuns_nsKind {c₀ : _root_.Link.Calls.Config}
    {l : List LinkConfigEv} {cs : LinkConfigState}
    (hrun : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs) :
    LinkLayerProgress.NsKind cs.state.nd := by
  induction hrun with
  | nil h0 => subst h0; exact LinkLayerProgress.nsKind_init rfl (fun _ => rfl)
  | @snoc _ _ _ ev _ hstep ih =>
    cases ev with
    | normal _ | directAddress4 _ | directRequest6 _ _ _ _ =>
      exact LinkLayerProgress.step_nsKind hstep.1 ih
    | directSetIpv4Broadcasts _ | directSetAddress _ => rw [hstep]; exact ih
    | directLearn4 _ _ _ => rw [hstep.2]; exact ih

theorem linkConfigRuns_ownNodup {c₀ : _root_.Link.Calls.Config}
    {l : List LinkConfigEv} {cs : LinkConfigState}
    (hrun : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs) :
    (cs.state.nd.own.map (·.address)).Nodup := by
  induction hrun with
  | nil h0 => subst h0; exact List.nodup_nil
  | @snoc _ _ _ ev _ hstep ih =>
    cases ev with
    | normal _ | directAddress4 _ | directRequest6 _ _ _ _ =>
      exact LinkLayerProgress.step_ownNodup hstep.1 ih
    | directSetIpv4Broadcasts _ | directSetAddress _ => rw [hstep]; exact ih
    | directLearn4 _ _ _ => rw [hstep.2]; exact ih

end LinkLayerForm
