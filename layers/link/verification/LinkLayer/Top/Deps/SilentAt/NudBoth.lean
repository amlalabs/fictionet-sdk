import LinkLayer.Top.Deps.SilentAt.NudSame
import LinkLayer.Top.Deps.SilentAt.NudReachable
import LinkLayer.Top.Deps.SilentAt.NudDelay
import LinkLayer.Top.Deps.SilentAt.NudIncomplete
import LinkLayer.Top.Deps.SilentAt.NudProbe

/-! # `silentAt_step_preserves_not_overdue`: a neighbor timer creates no overdue timer -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerTop

/-- A neighbor timer the step allows creates no overdue timer and keeps owed
solicitations matching the cache. -/
theorem silentAt_step_preserves_not_overdue_nud_both
    {c : _root_.Link.Calls.Config} {t : Nat} {q : _root_.Link.Calls.State} {a : Ip6} {ev : Event}
    (hev : ev = .reachableTimeout ∨ ev = .delayTimeout ∨
      (ev = .retransTimeout (q.nd.sent a) ∧
        (q.nd.cache a).any (fun en => en.reach == .incomplete || en.reach == .probe) = true ∧
        (a, .multicastNs) ∉ q.nd.owedNs ∧ (a, .unicastNs) ∉ q.nd.owedNs))
    (hnod : ¬ q.nd.Overdue c t) (hmatch : OwedNsMatchesCache q.nd) :
    let r := _root_.Link.Nd.Host.nudStep (q.nd.cache a) ev
    let n1 := (q.nd.setEntry t a r.1 false).act a r.2 c.maxOwedUp
    let n2 := match ev with
      | .retransTimeout _ => { n1 with since := fun x => if x = a then t else n1.since x }
      | _ => n1
    ¬ n2.Overdue c t ∧ OwedNsMatchesCache n2 := by
  intro r n1 n2
  -- Handle actual state transitions
  cases hc0 : q.nd.cache a with
  | none =>
    rcases hev with rfl | rfl | ⟨rfl, -, -⟩
    · exact silentAt_step_preserves_not_overdue_nud_same (a := a) (ev := .reachableTimeout) hnod hmatch
        (by simp [hc0, _root_.Link.Nd.Host.nudStep])
    · exact silentAt_step_preserves_not_overdue_nud_same (a := a) (ev := .delayTimeout) hnod hmatch
        (by simp [hc0, _root_.Link.Nd.Host.nudStep])
    · exact silentAt_step_preserves_not_overdue_nud_same (a := a) (ev := .retransTimeout (q.nd.sent a))
        hnod hmatch (by simp [hc0, _root_.Link.Nd.Host.nudStep])
  | some en0 =>
    rcases hev with rfl | rfl | ⟨rfl, -, -⟩
    · -- `reachableTimeout`: only `reachable → stale` changes state
      cases hr0 : en0.reach with
      | reachable =>
        exact silentAt_step_preserves_not_overdue_nud_reachable hnod hmatch hc0 hr0
      | incomplete | stale | delay | probe =>
        exact silentAt_step_preserves_not_overdue_nud_same (a := a) (ev := .reachableTimeout)
          hnod hmatch (by simp [hc0, hr0, _root_.Link.Nd.Host.nudStep])
    · -- `delayTimeout`: only `delay → (probe, [unicastNs])` changes state
      cases hr0 : en0.reach with
      | delay =>
        exact silentAt_step_preserves_not_overdue_nud_delay hnod hmatch hc0 hr0
      | incomplete | reachable | stale | probe =>
        exact silentAt_step_preserves_not_overdue_nud_same (a := a) (ev := .delayTimeout)
          hnod hmatch (by simp [hc0, hr0, _root_.Link.Nd.Host.nudStep])
    · -- `retransTimeout`: only `incomplete` or `probe` changes state (re-solicit or delete)
      cases hr0 : en0.reach with
      | incomplete =>
        by_cases hlt3 : q.nd.sent a < _root_.Link.Nd.Host.maxMulticastSolicit
        · exact silentAt_step_preserves_not_overdue_nud_incomplete_resend hnod hmatch hc0 hr0 hlt3
        · exact silentAt_step_preserves_not_overdue_nud_incomplete_fail hnod hmatch hc0 hr0 hlt3
      | probe =>
        by_cases hlt3 : q.nd.sent a < _root_.Link.Nd.Host.maxUnicastSolicit
        · exact silentAt_step_preserves_not_overdue_nud_probe_resend hnod hmatch hc0 hr0 hlt3
        · exact silentAt_step_preserves_not_overdue_nud_probe_drop hnod hmatch hc0 hr0 hlt3
      | reachable | stale | delay =>
        exact silentAt_step_preserves_not_overdue_nud_same (a := a) (ev := .retransTimeout (q.nd.sent a))
          hnod hmatch (by simp [hc0, hr0, _root_.Link.Nd.Host.nudStep])

end LinkLayerTop
