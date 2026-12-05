import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Top.Deps.Macros
import LinkLayer.Top.Deps.SilentAt.Missed
import LinkLayer.Record.Clause.Calls

/-! # `silentAt_step_preserves_not_overdue`: clock, ARP failure, Destination Cache and router events -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerTop

/-- The clock tick. -/
theorem silentAt_step_preserves_not_overdue_tick {c : _root_.Link.Calls.Config} {t : Nat}
    {q q' : _root_.Link.Calls.State} {t0 : Nat}
    (hstep : _root_.Link.Calls.Step c q (_root_.Link.Calls.Ev.tick t0) q')
    (hsil : LinkLayerNdCore.SilentAt c t (_root_.Link.Calls.Ev.tick t0))
    (hnm : q.nd.missedDeadline = false) (hnod : ¬ q.nd.Overdue c t)
    (hnd_own : (q.nd.own.map (·.address)).Nodup)
    (hmatch : OwedNsMatchesCache q.nd) :
    q'.nd.missedDeadline = false ∧ ¬ q'.nd.Overdue c t ∧
      (q'.nd.own.map (·.address)).Nodup ∧ OwedNsMatchesCache q'.nd := by
  have ht := hsil.time_eq
  have hm_false : ∀ m, _root_.Link.Calls.missedAt c q.nd t m → m = false :=
    silentAt_step_preserves_not_overdue_missed hnm hnod
  have ht0 : t0 = t := by
    rcases ht with h | h <;> simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at h
    exact h
  subst t0
  obtain ⟨-, m, hm, rfl⟩ := hstep
  exact ⟨hm_false m hm, hnod, hnd_own, hmatch⟩

/-- A failed ARP resolution. -/
theorem silentAt_step_preserves_not_overdue_arpResolutionFailed {c : _root_.Link.Calls.Config} {t : Nat}
    {q q' : _root_.Link.Calls.State} {nh}
    (hstep : _root_.Link.Calls.Step c q (_root_.Link.Calls.Ev.arpResolutionFailed nh) q')
    (hsil : LinkLayerNdCore.SilentAt c t (_root_.Link.Calls.Ev.arpResolutionFailed nh))
    (hnm : q.nd.missedDeadline = false) (hnod : ¬ q.nd.Overdue c t)
    (hnd_own : (q.nd.own.map (·.address)).Nodup)
    (hmatch : OwedNsMatchesCache q.nd) :
    q'.nd.missedDeadline = false ∧ ¬ q'.nd.Overdue c t ∧
      (q'.nd.own.map (·.address)).Nodup ∧ OwedNsMatchesCache q'.nd := by
  have hm_false : ∀ m, _root_.Link.Calls.missedAt c q.nd t m → m = false :=
    silentAt_step_preserves_not_overdue_missed hnm hnod
  replace hstep := LinkStep.arpResolutionFailed_iff.mp hstep
  obtain rfl := hstep.next
  exact ⟨hnm, hnod, hnd_own, hmatch⟩

/-- Collecting a Destination Cache entry. -/
theorem silentAt_step_preserves_not_overdue_collectDest {c : _root_.Link.Calls.Config} {t : Nat}
    {q q' : _root_.Link.Calls.State} {d : Ip6}
    (hstep : _root_.Link.Calls.Step c q (_root_.Link.Calls.Ev.collectDest d) q')
    (hsil : LinkLayerNdCore.SilentAt c t (_root_.Link.Calls.Ev.collectDest d))
    (hnm : q.nd.missedDeadline = false) (hnod : ¬ q.nd.Overdue c t)
    (hnd_own : (q.nd.own.map (·.address)).Nodup)
    (hmatch : OwedNsMatchesCache q.nd) :
    q'.nd.missedDeadline = false ∧ ¬ q'.nd.Overdue c t ∧
      (q'.nd.own.map (·.address)).Nodup ∧ OwedNsMatchesCache q'.nd := by
  have hm_false : ∀ m, _root_.Link.Calls.missedAt c q.nd t m → m = false :=
    silentAt_step_preserves_not_overdue_missed hnm hnod
  subst hstep; exact ⟨hnm, hnod, hnd_own, hmatch⟩

/-- Collecting a router. -/
theorem silentAt_step_preserves_not_overdue_collectRouter {c : _root_.Link.Calls.Config} {t : Nat}
    {q q' : _root_.Link.Calls.State} {t0 : Nat} {a : Ip6}
    (hstep : _root_.Link.Calls.Step c q (_root_.Link.Calls.Ev.collectRouter t0 a) q')
    (hsil : LinkLayerNdCore.SilentAt c t (_root_.Link.Calls.Ev.collectRouter t0 a))
    (hnm : q.nd.missedDeadline = false) (hnod : ¬ q.nd.Overdue c t)
    (hnd_own : (q.nd.own.map (·.address)).Nodup)
    (hmatch : OwedNsMatchesCache q.nd) :
    q'.nd.missedDeadline = false ∧ ¬ q'.nd.Overdue c t ∧
      (q'.nd.own.map (·.address)).Nodup ∧ OwedNsMatchesCache q'.nd := by
  have ht := hsil.time_eq
  have hm_false : ∀ m, _root_.Link.Calls.missedAt c q.nd t m → m = false :=
    silentAt_step_preserves_not_overdue_missed hnm hnod
  have ht0 : t0 = t := by
    rcases ht with h | h <;> simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at h
    exact h
  subst t0
  replace hstep := LinkStep.collectRouter_iff.mp hstep
  obtain ⟨m, hstep⟩ := hstep
  have hm := hstep.missed
  obtain rfl := hstep.next
  exact ⟨hm_false m hm, fun h => hnod (_root_.Link.Calls.overdue_of_routers_sub c q.nd t (fun x => if x = a then none else q.nd.routers x) (q.nd.dest.dropRouter a) (fun x dd h => by split at h <;> first | exact h | cases h) h), hnd_own, hmatch⟩

/-- A router's lifetime ending. -/
theorem silentAt_step_preserves_not_overdue_routerExpires {c : _root_.Link.Calls.Config} {t : Nat}
    {q q' : _root_.Link.Calls.State} {t0 : Nat} {a : Ip6}
    (hstep : _root_.Link.Calls.Step c q (_root_.Link.Calls.Ev.routerExpires t0 a) q')
    (hsil : LinkLayerNdCore.SilentAt c t (_root_.Link.Calls.Ev.routerExpires t0 a))
    (hnm : q.nd.missedDeadline = false) (hnod : ¬ q.nd.Overdue c t)
    (hnd_own : (q.nd.own.map (·.address)).Nodup)
    (hmatch : OwedNsMatchesCache q.nd) :
    q'.nd.missedDeadline = false ∧ ¬ q'.nd.Overdue c t ∧
      (q'.nd.own.map (·.address)).Nodup ∧ OwedNsMatchesCache q'.nd := by
  have ht := hsil.time_eq
  have hm_false : ∀ m, _root_.Link.Calls.missedAt c q.nd t m → m = false :=
    silentAt_step_preserves_not_overdue_missed hnm hnod
  have ht0 : t0 = t := by
    rcases ht with h | h <;> simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at h
    exact h
  subst t0
  replace hstep := LinkStep.routerExpires_iff.mp hstep
  obtain ⟨_, m, hstep⟩ := hstep
  have hm := hstep.missed
  obtain rfl := hstep.next
  exact ⟨hm_false m hm, fun h => hnod (_root_.Link.Calls.overdue_of_routers_sub c q.nd t (fun x => if x = a then none else q.nd.routers x) (q.nd.dest.dropRouter a) (fun x dd h => by split at h <;> first | exact h | cases h) h), hnd_own, hmatch⟩

end LinkLayerTop
