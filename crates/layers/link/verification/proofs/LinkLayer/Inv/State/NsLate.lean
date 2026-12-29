import LinkLayer.Inv.State.Quiet
import LinkLayer.Lemmas.Progress.NsDue
import LinkLayer.Lemmas.Progress.KeepsDeferrals

/-! # A "later" with no address assigned leaves no solicitation due

When the layer below answered "later" at the link's time while no address
was assigned (the RFC state records the deferral with `false`), no owed
solicitation was due then: without a source the timers had dropped every
due one (`discovery.rs`, `timers`), and one owed since is new, or its
deadline was stamped at the link's time (`NsLate`). A call whose events
record no deferral, and that puts off what waits for an address test, keeps this (`NsLate.of_runs`): its steps owe no
solicitation due before the clock (`runs_nsDue`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkLayerState

variable {lm : _root_.Link.Calls.LinkMemory}

/-- With a "later" recorded at the link's time while no address was
assigned, every owed solicitation waits for an address test or is due no earlier than the link's time. -/
def NsLate (s : lm.State) (q : _root_.Link.Calls.State) : Prop :=
  q.nd.deferrals s.now.val = some false → ¬ q.nd.AwaitsTest →
    ∀ p ∈ q.nd.owedNs, s.now.val ≤ LinkLayerProgress.nsDue q.nd p.1

theorem nsLate_of_no_deferral {s : lm.State} {q : _root_.Link.Calls.State}
    (h : q.nd.deferrals s.now.val = none) : NsLate s q := by
  intro hd
  rw [h] at hd
  cases hd

theorem NsLate.of_runs {c : _root_.Link.Calls.Config} {s s' : lm.State}
    {q q' : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev}
    (hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (inv : StateInv c s q) (late : NsLate s q)
    (hnow : s.now.val ≤ s'.now.val)
    (hnodef : ∀ e ∈ es, ∀ t, e ≠ .deferred t)
    {t : Nat} (puts : LinkLayerProgress.PutsOff t q.nd es) :
    NsLate s' q' := by
  intro hd _ p hp
  rw [LinkLayerProgress.runs_keeps_deferrals hrun_es hnodef] at hd
  have heq := inv.deferral_at_now hnow (by rw [hd]; rfl)
  rw [heq] at hd ⊢
  by_cases waits : q.nd.AwaitsTest
  · exact inv.clock_eq ▸ puts.due hrun_es hnodef waits p hp
  rcases LinkLayerProgress.runs_nsDue hrun_es hnodef p hp with h | ⟨hp0, hle⟩
  · rw [inv.clock_eq] at h; exact h
  · exact Nat.le_trans (late hd waits p hp0) hle

end LinkLayerState
