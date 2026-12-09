import LinkLayer.Record.Clause.Calls
import LinkLayer.Record.Clause.Own
import LinkLayer.Record.Clause.Station

/-! # A step at the clock makes nothing overdue the time after

A step at the RFC state's clock `T` (other than a deferral) makes nothing
overdue at `T + 1` that was not already: every timer it starts, restarts or
stamps runs from `T`, plus RetransTimer or a fixed delay, plus the slack; and
it moves no frame back from a deferral (`NdState.Moved` reads only the
recorded deferrals, which it keeps). -/

open Machines Aeneas.Std
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerProgress

/-- An owed solicitation matches its entry: multicast for INCOMPLETE, unicast
for PROBE. -/
def NsKind (n : _root_.Link.Calls.NdState) : Prop :=
  ∀ a act, (a, act) ∈ n.owedNs →
    (act = .multicastNs ∧ (n.cache a).any (·.reach == .incomplete)) ∨
    (act = .unicastNs ∧ (n.cache a).any (·.reach == .probe))

theorem runs_nsKind {c : _root_.Link.Calls.Config} {l : List _root_.Link.Calls.Ev}
    {q : _root_.Link.Calls.State}
    (hruns : Machines.Rfc.Runs (fun q₀ => q₀ = _root_.Link.Calls.State.initial c)
      (_root_.Link.Calls.Step c) l q) : NsKind q.nd := by
  sorry

theorem runs_ownNodup {c : _root_.Link.Calls.Config} {l : List _root_.Link.Calls.Ev}
    {q : _root_.Link.Calls.State}
    (hruns : Machines.Rfc.Runs (fun q₀ => q₀ = _root_.Link.Calls.State.initial c)
      (_root_.Link.Calls.Step c) l q) : (q.nd.own.map (·.address)).Nodup := by
  sorry

theorem step_overdue_next_back {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (hstep : _root_.Link.Calls.Step c q e q') (hne : ∀ t, e ≠ .deferred t)
    (hslack : 1 ≤ c.timerSlack) {T : Nat} (hT : q.arp.clock = T) (hT' : q'.arp.clock = T)
    (hdef : (q.nd.deferrals T).isSome) (hkind : NsKind q.nd)
    (hnodup : (q.nd.own.map (·.address)).Nodup)
    (hod : q'.nd.Overdue c (T + 1)) : q.nd.Overdue c (T + 1) := by
  sorry

theorem runs_overdue_next_back {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev}
    (hruns : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (hne : ∀ e ∈ es, ∀ t, e ≠ .deferred t)
    (hslack : 1 ≤ c.timerSlack) {T : Nat} (hT : q.arp.clock = T) (hT' : q'.arp.clock = T)
    (hdef : (q.nd.deferrals T).isSome) (hkind : NsKind q.nd)
    (hnodup : (q.nd.own.map (·.address)).Nodup)
    (hod : q'.nd.Overdue c (T + 1)) : q.nd.Overdue c (T + 1) := by
  sorry

end LinkLayerProgress
