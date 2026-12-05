import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Top.Deps.Macros
import LinkLayer.Top.Deps.SilentAt.Missed
import LinkLayer.Record.Clause.Calls

/-! # `silentAt_step_preserves_not_overdue`: station events -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerTop

/-- A silent station event keeps the four facts. -/
theorem silentAt_step_preserves_not_overdue_station {c : _root_.Link.Calls.Config} {t : Nat}
    {q q' : _root_.Link.Calls.State} {se : _root_.Link.Station.Ev}
    (hstep : _root_.Link.Calls.Step c q (_root_.Link.Calls.Ev.station se) q')
    (hsil : LinkLayerNdCore.SilentAt c t (_root_.Link.Calls.Ev.station se))
    (hnm : q.nd.missedDeadline = false) (hnod : ¬ q.nd.Overdue c t)
    (hnd_own : (q.nd.own.map (·.address)).Nodup)
    (hmatch : OwedNsMatchesCache q.nd) :
    q'.nd.missedDeadline = false ∧ ¬ q'.nd.Overdue c t ∧
      (q'.nd.own.map (·.address)).Nodup ∧ OwedNsMatchesCache q'.nd := by
  have hb := hsil.below_nil
  have ha := hsil.above_nil
  have hu := hsil.up_nil
  have hd := hsil.down_nil
  have ht := hsil.time_eq
  have hm_false : ∀ m, _root_.Link.Calls.missedAt c q.nd t m → m = false :=
    silentAt_step_preserves_not_overdue_missed hnm hnod
  cases se with
  | flush t0 e0 a0 =>
    have ht0 : t0 = t := by
      rcases ht with h | h <;> simp [_root_.Link.Calls.rfc, _root_.Link.Station.rfc, Machines.Rfc.ofSteps] at h
      exact h
    subst t0
    replace hstep := LinkStep.station_iff.mp hstep
    obtain ⟨_, m, hstep⟩ := hstep
    have hm := hstep.missed
    obtain rfl := hstep.next
    exact ⟨hm_false m hm, hnod, hnd_own, hmatch⟩
  | bad _ _ | ip _ _ _ | arpBad _ _ _ | arpIgnored _ _ | arp _ _ _ _ _ | reply _ _ | send _ _ | request _ _ _ _ _ | taken =>
    simp [_root_.Link.Calls.rfc, _root_.Link.Station.rfc, Machines.Rfc.ofSteps] at hb ha hu hd
  | holdBack | forget _ _ =>
    replace hstep := LinkStep.station_iff.mp hstep
    obtain ⟨_, m, hstep⟩ := hstep
    have hm := hstep.missed
    obtain rfl := hstep.next
    subst hm
    exact ⟨hnm, hnod, hnd_own, hmatch⟩

end LinkLayerTop
