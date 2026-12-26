import RfcFormLinkCalls.Events

/-! # `NdState.Overdue` without the wait for an address test

While an own address is under test and none is assigned, an owed solicitation is
never overdue (`NdState.AwaitsTest`). The test may end inside a call, so a call
keeps more: nothing is late, a waiting solicitation included (`Late`). At its
start a call puts the time of every waiting solicitation to its clock
(`Ev.nsUnsendable`), and what was not overdue is not late from there on. -/

open _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerState

/-- `NdState.Overdue`, a solicitation that waits for an address test included. -/
def Late (c : _root_.Link.Calls.Config) (n : _root_.Link.Calls.NdState) (t : Nat) : Prop :=
  n.ipv6Disabled = false ∧ (
    (∃ a d, n.test a = some d ∧
      ((d.sent < c.transmits ∧
        max (max (match (n.dadTimes a).getLast? with
          | none => n.started a
          | some prev => prev + n.vars.retransTimer) (n.dadRetryAt a)) n.retransChangedAt +
          c.timerSlack < t ∧
        ¬ n.Moved t (max (max (match (n.dadTimes a).getLast? with
          | none => n.started a
          | some prev => prev + n.vars.retransTimer) (n.dadRetryAt a)) n.retransChangedAt +
          c.timerSlack) (fun _ => True)) ∨
       (d.sent = c.transmits ∧
        max ((n.dadTimes a).getLast?.getD 0 + n.vars.retransTimer) n.retransChangedAt + c.timerSlack < t))) ∨
    (∃ a en, n.cache a = some en ∧
      ((en.reach = .delay ∧ n.since a + delayFirstProbeTime + c.timerSlack < t) ∨
       ((en.reach = .incomplete ∨ en.reach = .probe) ∧
        (a, .multicastNs) ∉ n.owedNs ∧ (a, .unicastNs) ∉ n.owedNs ∧
        max (n.since a + n.vars.retransTimer) n.retransChangedAt + c.timerSlack < t))) ∨
    (∃ a act, (a, act) ∈ n.owedNs ∧
      max (max ((n.nsTimes a).getLast?.getD 0) (n.since a) + n.vars.retransTimer) n.retransChangedAt +
        c.timerSlack < t ∧
      ¬ n.Moved t (max (max ((n.nsTimes a).getLast?.getD 0) (n.since a) + n.vars.retransTimer)
        n.retransChangedAt + c.timerSlack) (· = true)) ∨
    (∃ s ∈ n.owedNa, (n.own.any fun o => o.address == s.target && o.anycast) = true ∧
      (isUnspecified s.ip.src = true ∨ (n.cache s.ip.src).any (·.reach != .incomplete) = true) ∧
      s.received + maxAnycastDelayTime < t ∧
      ¬ n.Moved t (s.received + maxAnycastDelayTime) (fun _ => True)) ∨
    (∃ a d, n.routers a = some d ∧ d + c.timerSlack < t))

/-- What is overdue is late. -/
theorem Late.of_overdue {c : _root_.Link.Calls.Config} {n : _root_.Link.Calls.NdState} {t : Nat}
    (over : n.Overdue c t) : Late c n t :=
  ⟨over.1, over.2.imp_right (Or.imp_right (Or.imp_left fun ⟨a, act, owed, _, late⟩ => ⟨a, act, owed, late⟩))⟩

/-- A state that awaits no test has nothing late that is not overdue. -/
theorem Late.overdue {c : _root_.Link.Calls.Config} {n : _root_.Link.Calls.NdState} {t : Nat}
    (late : Late c n t) (sends : ¬ n.AwaitsTest) : n.Overdue c t :=
  ⟨late.1, late.2.imp_right (Or.imp_right (Or.imp_left fun ⟨a, act, owed, late⟩ => ⟨a, act, owed, sends, late⟩))⟩

/-- Where nothing is late, an event marks no missed deadline. -/
theorem missedAt_of_not_late {c : _root_.Link.Calls.Config} {n : _root_.Link.Calls.NdState} {t : Nat}
    (missed : n.missedDeadline = false) (none_ : ¬ Late c n t) : _root_.Link.Calls.missedAt c n t false := by
  have settled : ¬ n.Overdue c t := fun over => none_ (.of_overdue over)
  simp [_root_.Link.Calls.missedAt, missed, settled]

end LinkLayerState
