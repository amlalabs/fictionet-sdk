import IpEngineSpec

namespace IpSpec.Ttl

def Valid (s : Machine) : Prop := 0 < s.ttl ∧ s.ttl ≤ 255

theorem report_ttl (s : Machine) (allowed : Bool) (report : Report) :
    (s.report allowed report).ttl = s.ttl := by
  cases allowed <;> rfl

theorem dispatch4_ttl {cfg header payload fragmented reportable invoking s after}
    (h : Dispatch4 cfg header payload fragmented reportable invoking s after) :
    after.ttl = s.ttl := by
  cases h <;> first | rfl | simp [Machine.drop, report_ttl]

theorem dispatch6_ttl {cfg packet limit protocol position fragmented multicast s after}
    (h : Dispatch6 cfg packet limit protocol position fragmented multicast s after) :
    after.ttl = s.ttl := by
  cases h <;> rfl

theorem receive4_ttl {cfg s packet broadcast after} (h : Receive4 cfg s packet broadcast after) :
    after.ttl = s.ttl := by
  cases h with
  | whole =>
    rename_i dispatch
    rw [dispatch4_ttl dispatch]
    rcases ‹_ = _ ∨ (_ ∧ _ = _)› with same | ⟨_, same⟩ <;> subst same <;> rfl
  | finish =>
    rename_i dispatch
    simpa only [Machine.put] using dispatch4_ttl dispatch
  | _ => first | rfl | simp [Machine.drop, report_ttl]

theorem receive6_ttl {cfg s packet limit next position field first multicast fragmented after}
    (h : Receive6 cfg s packet limit next position field first multicast fragmented after) :
    after.ttl = s.ttl := by
  induction h with
  | upper => rename_i dispatch; exact dispatch6_ttl dispatch
  | atomic => rename_i ih; exact ih
  | finish => rename_i ih; simpa only [Machine.put] using ih
  | _ => first | rfl | simp [Machine.drop, report_ttl]

theorem drain_ttl {cfg s after} (h : IcmpDrain cfg s after) : after.ttl = s.ttl := by
  induction h with
  | done => rfl
  | control => rename_i ih; exact ih
  | error => rename_i ih; exact ih

theorem of_ttl_eq {s after : Machine} (same : after.ttl = s.ttl) (before : Valid s) :
    Valid after := by
  simpa only [Valid, same] using before

/-- The IPv4 TTL remains a positive wire octet. The only setting operation
requires that bound; packet processing, timers and drains preserve it. -/
theorem transition_valid {cfg s message after} (h : Transition cfg s message after)
    (before : Valid s) : Valid after := by
  cases h with
  | packet4 =>
    rename_i receive drain
    exact of_ttl_eq ((drain_ttl drain).trans (receive4_ttl receive)) before
  | packet6 =>
    rename_i receive drain
    exact of_ttl_eq ((drain_ttl drain).trans (receive6_ttl receive)) before
  | tick =>
    rename_i later drain
    have same := drain_ttl drain
    simpa only [Valid, same, Machine.tick] using before
  | portUnreachable4 =>
    rename_i handled
    have same := drain_ttl handled
    simpa only [Valid, same, report_ttl, Machine.forgetDelivery] using before
  | portUnreachable6 =>
    rename_i handled
    have same := drain_ttl handled
    simpa only [Valid, same, report_ttl, Machine.forgetDelivery] using before
  | setTtl => exact ‹0 < _ ∧ _ ≤ 255›
  | _ => exact before

theorem admitted_valid {cfg s message after} (h : Admitted cfg s message after)
    (before : Valid s) : Valid after := by
  cases h with
  | accept action => exact transition_valid action before
  | congested => exact before

theorem run_valid {cfg s after} (h : Run cfg s after) (before : Valid s) : Valid after := by
  induction h with
  | refl => exact before
  | step message first next ih => exact transition_valid next ih

theorem initial_valid {cfg s} (initial : Initial cfg s) : Valid s := by
  rw [Interface.initial_eq_start initial]
  exact initial.1.ttl

end Ttl

namespace Interface

/-- Every reachable implementation state, including resource drops, has a
positive IPv4 TTL no larger than its wire field. -/
theorem Obligations.ttl_valid {State : Type} {engine : Engine State}
    (obligations : Obligations engine) (cfg : Config) (s : State)
    (reachable : engine.Reachable cfg s) : Ttl.Valid (engine.view s) := by
  induction reachable with
  | initial now state valid created =>
    exact Ttl.initial_valid (obligations.initial cfg now state valid created).1
  | step before after message reachable stepped ih =>
    exact Ttl.admitted_valid (obligations.step_sound cfg before message after reachable stepped) ih

end Interface

#print axioms Ttl.transition_valid
#print axioms Interface.Obligations.ttl_valid

end IpSpec
