import RfcFormLinkCalls

/-! # The deadlines of Neighbor Discovery that passed, whatever was put off

`Overdue` leaves out a deadline that a deferral moved, and adds the slack of the configuration. `TimerPassed`
and `AnswerPassed` do neither. So a state for which both are false is not `Overdue` under any slack and any
deferrals. `AnswerPassed` is the late answer for an anycast address; `TimerPassed` is all the rest. -/

open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerProgress

/-- A test of an address, a neighbor, a solicitation or a default router was due before `t`. -/
def TimerPassed (c : _root_.Link.Calls.Config) (n : _root_.Link.Calls.NdState) (t : Nat) : Prop :=
  (∃ a d, n.test a = some d ∧
    ((d.sent < c.transmits ∧
      max (max (match (n.dadTimes a).getLast? with
        | none => n.started a
        | some prev => prev + n.vars.retransTimer) (n.dadRetryAt a)) n.retransChangedAt < t) ∨
     (d.sent = c.transmits ∧
      max ((n.dadTimes a).getLast?.getD 0 + n.vars.retransTimer) n.retransChangedAt < t))) ∨
  (∃ a en, n.cache a = some en ∧
    ((en.reach = .delay ∧ n.since a + delayFirstProbeTime < t) ∨
     ((en.reach = .incomplete ∨ en.reach = .probe) ∧
      (a, .multicastNs) ∉ n.owedNs ∧ (a, .unicastNs) ∉ n.owedNs ∧
      max (n.since a + n.vars.retransTimer) n.retransChangedAt < t))) ∨
  (∃ a act, (a, act) ∈ n.owedNs ∧
    ((¬ n.AwaitsTest ∧
      max (max ((n.nsTimes a).getLast?.getD 0) (n.since a) + n.vars.retransTimer) n.retransChangedAt < t) ∨
     max (max (n.unsendableBase a + maxMulticastSolicit * n.vars.retransTimer)
       ((n.nsTimes a).getLast?.getD 0 + n.vars.retransTimer)) n.retransChangedAt < t)) ∨
  (∃ a d, n.routers a = some d ∧ d < t)

/-- An answer for an anycast address was due before `t`. -/
def AnswerPassed (n : _root_.Link.Calls.NdState) (t : Nat) : Prop :=
  ∃ s ∈ n.owedNa, (n.own.any fun o => o.address == s.target && o.anycast) = true ∧
    (isUnspecified s.ip.src = true ∨ (n.cache s.ip.src).any (·.reach != .incomplete) = true) ∧
    s.received + maxAnycastDelayTime < t

variable {c : _root_.Link.Calls.Config} {n : _root_.Link.Calls.NdState} {t : Nat}

/-- What is overdue has passed. -/
theorem passed_of_overdue (overdue : n.Overdue c t) : TimerPassed c n t ∨ AnswerPassed n t := by
  obtain ⟨-, ⟨a, d, test, late⟩ | ⟨a, en, found, late⟩ | ⟨a, act, owed, hns⟩ |
    ⟨s, owed, any, ready, late, -⟩ | ⟨a, d, router, late⟩⟩ := overdue
  · refine .inl (.inl ⟨a, d, test, ?_⟩)
    rcases late with ⟨left, late, -⟩ | ⟨sent, late⟩
    · exact .inl ⟨left, Nat.lt_of_le_of_lt (Nat.le_add_right _ _) late⟩
    · exact .inr ⟨sent, Nat.lt_of_le_of_lt (Nat.le_add_right _ _) late⟩
  · refine .inl (.inr (.inl ⟨a, en, found, ?_⟩))
    rcases late with ⟨reach, late⟩ | ⟨reach, many, one, late⟩
    · exact .inl ⟨reach, Nat.lt_of_le_of_lt (Nat.le_add_right _ _) late⟩
    · exact .inr ⟨reach, many, one, Nat.lt_of_le_of_lt (Nat.le_add_right _ _) late⟩
  · refine .inl (.inr (.inr (.inl ⟨a, act, owed, ?_⟩)))
    rcases hns with ⟨sends, late, -⟩ | ⟨late, -⟩
    · exact .inl ⟨sends, Nat.lt_of_le_of_lt (Nat.le_add_right _ _) late⟩
    · exact .inr (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) late)
  · exact .inr ⟨s, owed, any, ready, late⟩
  · exact .inl (.inr (.inr (.inr ⟨a, d, router, Nat.lt_of_le_of_lt (Nat.le_add_right _ _) late⟩)))

/-- The same whatever the slack and the deferrals are. -/
theorem passed_of_overdue_under {slack : Nat} {deferrals : Nat → Option Bool}
    (overdue : ({ n with deferrals } : _root_.Link.Calls.NdState).Overdue { c with timerSlack := slack } t) :
    TimerPassed c n t ∨ AnswerPassed n t :=
  passed_of_overdue (c := { c with timerSlack := slack }) (n := { n with deferrals }) overdue

/-- An interface with no anycast address owes no such answer. -/
theorem no_answer_of_no_anycast (none_ : ∀ o ∈ n.own, o.anycast = false) : ¬ AnswerPassed n t := by
  rintro ⟨s, -, any, -⟩
  obtain ⟨o, member, read⟩ := List.any_eq_true.mp any
  rw [none_ o member, Bool.and_false] at read
  cases read

end LinkLayerProgress
