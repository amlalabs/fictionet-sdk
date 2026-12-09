import LinkLayer.Lemmas.Progress.KeepsDeferrals

/-! # When an owed solicitation is due, across a step

`nsDue n a` is the deadline `Overdue`'s third disjunct reads for the
solicitation owed for `a`, without the slack. A step either leaves an owed
solicitation as it was with its deadline no earlier, or its deadline is no
earlier than the clock before the step: a step that owes a new solicitation,
sends one, moves the entry's state or changes RetransTimer stamps the step's
time. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerProgress

/-- The deadline of the solicitation owed for `a` (`Overdue`, without the slack). -/
def nsDue (n : _root_.Link.Calls.NdState) (a : Ip6) : Nat :=
  max (max ((n.nsTimes a).getLast?.getD 0) (n.since a) + n.vars.retransTimer) n.retransChangedAt

theorem step_nsDue {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (hstep : _root_.Link.Calls.Step c q e q') (hne : ∀ t, e ≠ .deferred t) :
    ∀ p ∈ q'.nd.owedNs, q.arp.clock ≤ nsDue q'.nd p.1 ∨
      (p ∈ q.nd.owedNs ∧ nsDue q.nd p.1 ≤ nsDue q'.nd p.1) := by
  sorry

theorem runs_nsDue {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev}
    (hruns : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (hne : ∀ e ∈ es, ∀ t, e ≠ .deferred t) :
    ∀ p ∈ q'.nd.owedNs, q.arp.clock ≤ nsDue q'.nd p.1 ∨
      (p ∈ q.nd.owedNs ∧ nsDue q.nd p.1 ≤ nsDue q'.nd p.1) := by
  sorry

end LinkLayerProgress
