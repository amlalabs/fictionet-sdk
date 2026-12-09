import LinkLayer.Inv.State.Quiet
import LinkLayer.Lemmas.Progress.Deadline
import LinkLayer.Top.Deps.Macros

/-! # `Quiet` across a call that keeps the link's "later" times

A call that keeps the link's two "later" times and moves its time on or
keeps it keeps `Quiet`: at a later time the RFC state records no deferral
there; at the same time a "later" recorded now was recorded before the call,
so nothing was overdue then, the RFC state owed no dropped advertisement,
and the call's `CleanAt` step keeps nothing overdue. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

theorem Quiet.of_clean {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q q' : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev}
    (hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (inv : StateInv c s q) (inv' : StateInv c s' q') (quiet : Quiet c s q)
    (hnow : s.now.val ≤ s'.now.val)
    (hlast : s'.last_deferral = s.last_deferral) (hprior : s'.prior_deferral = s.prior_deferral)
    (hclean : CleanAt c s q s'.now.val → CleanAt c s' q' s'.now.val) :
    Quiet c s' q' := by
  intro hsome hm'
  have hm : q.nd.missedDeadline = false := by
    cases h : q.nd.missedDeadline
    · rfl
    · rw [LinkLayerProgress.runs_missedDeadline_mono hrun_es h] at hm'; cases hm'
  have hrel' := inv'.deferrals_rel s'.now.val (by omega)
  rw [hsome, hlast, hprior] at hrel'
  by_cases heq : s'.now.val = s.now.val
  · have hrel := inv.deferrals_rel s.now.val (by omega)
    rw [← heq, ← hrel'] at hrel
    have hsome0 : (q.nd.deferrals s.now.val).isSome := by rw [← heq]; exact hrel
    have hnod := quiet hsome0 hm
    obtain ⟨live, hperm, hlive⟩ := inv.no_dropped_of_deferral hsome0 hm
    have hcl : CleanAt c s q s'.now.val := ⟨hm, heq ▸ hnod, live, hperm, hlive⟩
    exact (hclean hcl).2.1
  · exfalso
    have hlt : s.now.val < s'.now.val := by omega
    have hr := hrel'.symm
    simp only [Bool.or_eq_true] at hr
    rcases hr with hl | hp
    · cases hld : s.last_deferral with
      | Never => rw [hld] at hl; cases hl
      | At u =>
        rw [hld] at hl
        simp only [LinkEffect.whenAt, decide_eq_true_eq] at hl
        have := inv.last_deferral_le u hld
        omega
    · cases hpd : s.prior_deferral with
      | Never => rw [hpd] at hp; cases hp
      | At u =>
        rw [hpd] at hp
        simp only [LinkEffect.whenAt, decide_eq_true_eq] at hp
        obtain ⟨v, hv, huv⟩ := inv.prior_deferral_lt u hpd
        have := inv.last_deferral_le v hv
        omega

end LinkLayerTop
