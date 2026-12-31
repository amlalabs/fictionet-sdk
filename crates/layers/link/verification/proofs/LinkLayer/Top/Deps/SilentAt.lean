import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Top.Deps.Clock
import LinkLayer.Top.Deps.SilentAt.Station
import LinkLayer.Top.Deps.SilentAt.Small
import LinkLayer.Top.Deps.SilentAt.Collect
import LinkLayer.Top.Deps.SilentAt.DropNa
import LinkLayer.Top.Deps.SilentAt.NsUnsendable
import LinkLayer.Top.Deps.SilentAt.DadEnd
import LinkLayer.Top.Deps.SilentAt.Nud
import LinkLayer.Top.Deps.SilentAt.Resolve
import LinkLayer.Top.Deps.SilentAt.Age
import LinkLayer.Effect.Constants

/-! # Top-level RFC refinement proof for `Link<Arrays>`

This file: `silentAt_step_preserves_not_overdue`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerTop

/-- Every `SilentAt c t` step preserves `missedDeadline = false ∧ ¬ Overdue c t ∧
(q.nd.own.map (·.address)).Nodup ∧ OwedNsMatchesCache q.nd`. -/
theorem silentAt_step_preserves_not_overdue {c : _root_.Link.Calls.Config} {t : Nat}
    {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (hstep : _root_.Link.Calls.Step c q e q')
    (hsil : LinkLayerNdCore.SilentAt c t e)
    (hnm : q.nd.missedDeadline = false) (hnod : ¬ Late c q.nd t)
    (hnd_own : (q.nd.own.map (·.address)).Nodup)
    (hmatch : OwedNsMatchesCache q.nd) :
    q'.nd.missedDeadline = false ∧ ¬ Late c q'.nd t ∧
      (q'.nd.own.map (·.address)).Nodup ∧ OwedNsMatchesCache q'.nd := by
  cases e with
  | station se =>
    exact silentAt_step_preserves_not_overdue_station hstep hsil hnm hnod hnd_own hmatch
  | tick t0 =>
    exact silentAt_step_preserves_not_overdue_tick hstep hsil hnm hnod hnd_own hmatch
  | arpResolutionFailed _ =>
    exact silentAt_step_preserves_not_overdue_arpResolutionFailed hstep hsil hnm hnod hnd_own hmatch
  | collectDest d =>
    exact silentAt_step_preserves_not_overdue_collectDest hstep hsil hnm hnod hnd_own hmatch
  | collect t0 a =>
    exact silentAt_step_preserves_not_overdue_collect hstep hsil hnm hnod hnd_own hmatch
  | evict t0 cl a =>
    exact silentAt_step_preserves_not_overdue_evict hstep hsil hnm hnod hnd_own hmatch
  | retargetNa sol mac =>
    exact silentAt_step_preserves_not_overdue_retargetNa hstep hsil hnm hnod hnd_own hmatch
  | collectRouter t0 a =>
    exact silentAt_step_preserves_not_overdue_collectRouter hstep hsil hnm hnod hnd_own hmatch
  | routerExpires t0 a =>
    exact silentAt_step_preserves_not_overdue_routerExpires hstep hsil hnm hnod hnd_own hmatch
  | dropUnresolvedNa t0 sol =>
    exact silentAt_step_preserves_not_overdue_dropUnresolvedNa hstep hsil hnm hnod hnd_own hmatch
  | expireUnresolvedAnycastNa t0 sol =>
    exact silentAt_step_preserves_not_overdue_expireUnresolvedAnycastNa hstep hsil hnm hnod hnd_own hmatch
  | nsUnsendable t0 target act =>
    exact silentAt_step_preserves_not_overdue_nsUnsendable hstep hsil hnm hnod hnd_own hmatch
  | nsEnds t0 target =>
    have clock : t0 = t := by
      rcases hsil.time_eq with untimed | timed
      · cases untimed
      · exact Option.some.inj timed
    subst t0
    obtain ⟨m, en, step⟩ := LinkStep.nsEnds_iff.mp hstep
    have missed := silentAt_step_preserves_not_overdue_missed hnm hnod m step.missed
    obtain rfl := step.next
    refine ⟨missed, fun late => hnod (overdue_after_collect (m := m) late), hnd_own, ?_, ?_⟩
    · intro a act owed
      simp only [_root_.Link.Calls.NdState.setEntry, List.mem_filter] at owed
      obtain ⟨entry, row, matching⟩ := hmatch.1 a act owed.1
      have other : a ≠ target := by
        rintro rfl
        simp at owed
      exact ⟨entry, by simpa [_root_.Link.Calls.NdState.setEntry, other] using row, matching⟩
    · intro a en hca hr hnm' hnu'
      by_cases hat : a = target
      · subst hat; simp [_root_.Link.Calls.NdState.setEntry] at hca
      · simp only [_root_.Link.Calls.NdState.setEntry, _root_.Link.Calls.NdState.unsendableBase, hat,
          false_and, ↓reduceIte] at hca ⊢
        exact hmatch.2 a en hca hr
          (fun h => hnm' (List.mem_filter.mpr ⟨h, by simp [hat]⟩))
          (fun h => hnu' (List.mem_filter.mpr ⟨h, by simp [hat]⟩))
  | dadEnd t0 a =>
    exact silentAt_step_preserves_not_overdue_dadEnd hstep hsil hnm hnod hnd_own hmatch
  | nud t0 a ev _ =>
    exact silentAt_step_preserves_not_overdue_nud hstep hsil hnm hnod hnd_own hmatch
  | resolve t0 a =>
    exact silentAt_step_preserves_not_overdue_resolve hstep hsil hnm hnod hnd_own hmatch
  | age t0 own' reports =>
    exact silentAt_step_preserves_not_overdue_age hstep hsil hnm hnod hnd_own hmatch
  | ipv6DisabledDrop _ _ | nd _ _ _ _ _ _ _ _ | deviceRefusedSend _ _ _ | deviceRefusedOwn _ _ | bareIpIn _ _
  | deferred _ =>
    cases hsil.below_nil
  | send6 _ _ _ _ _ | address4 _ | request _ _ _ _ | confirm _ _ | queryReport _ _
  | queryParameters _ | sendRefused _ _ _ =>
    cases hsil.above_nil
  | up _ _ =>
    cases hsil.up_nil
  | na _ _ _ _ _ _ _ _ | ns _ _ _ _ _ _ _ _ | dadNs _ _ _ _ _ _ _ | rs _ _ _ _ _ _ | bareIpOut _ =>
    cases hsil.down_nil

end LinkLayerTop
