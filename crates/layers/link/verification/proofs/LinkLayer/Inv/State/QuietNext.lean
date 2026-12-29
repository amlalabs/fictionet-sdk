import LinkLayer.Inv.State.Quiet
import LinkLayer.Lemmas.Progress.KeepsDeferrals
import LinkLayer.Lemmas.Progress.OverdueNext

/-! # `QuietNext` across a call that records no deferral

A call whose events record no deferral keeps `QuietNext`: at a later time
the RFC state records no deferral there; at the same time its steps make
nothing overdue the time after that was not already, when it puts off what waits for an address test (`runs_overdue_next_back`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkLayerState

variable {lm : _root_.Link.Calls.LinkMemory}

theorem QuietNext.of_runs {c : _root_.Link.Calls.Config} {s s' : lm.State}
    {q q' : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev}
    {l : List _root_.Link.Calls.Ev}
    (hrun : Machines.Rfc.Runs (fun q₀ => q₀ = _root_.Link.Calls.State.initial c)
      (_root_.Link.Calls.Step c) l q)
    (hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (inv : StateInv c s q) (inv' : StateInv c s' q') (qn : QuietNext c s q)
    (hnow : s.now.val ≤ s'.now.val)
    (hnodef : ∀ e ∈ es, ∀ t, e ≠ .deferred t)
    {t : Nat} (puts : LinkLayerProgress.PutsOff t q.nd es) :
    QuietNext c s' q' := by
  intro hsome hod
  rw [LinkLayerProgress.runs_keeps_deferrals hrun_es hnodef] at hsome
  have heq := inv.deferral_at_now hnow hsome
  rw [heq] at hsome hod
  refine qn hsome (LinkLayerProgress.runs_overdue_next_back hrun_es hnodef puts
    (by rw [inv.timerSlack_eq]; decide) inv.clock_eq ?_ hsome
    (LinkLayerProgress.runs_nsKind hrun) (LinkLayerProgress.runs_ownNodup hrun) hod)
  rw [inv'.clock_eq, heq]

end LinkLayerState
