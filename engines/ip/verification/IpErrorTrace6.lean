import IpErrorActions6

namespace IpSpec.Interface

open FictionetSpec.Ip

theorem reports6_dispatch4 {cfg : Config} {s after : Machine} {header payload invoking : Bytes}
    {fragmented reportable : Bool}
    (step : Dispatch4 cfg header payload fragmented reportable invoking s after)
    (old : Reports6 cfg s) : Reports6 cfg after := by
  cases step with
  | unknown => exact reports6_report old _ _ (fun impossible => by cases impossible)
  | _ => exact old

/-- IPv4 reception cannot forge an IPv6 error cause. -/
theorem reports6_receive4 {cfg : Config} {s after : Machine} {p : Bytes} {b : LinkCast}
    (step : Receive4 cfg s p b after) (old : Reports6 cfg s) : Reports6 cfg after := by
  cases step with
  | whole =>
    rename_i middle wf clean whole flush addressed dispatch
    apply reports6_dispatch4 dispatch
    rcases flush with same | ⟨_, same⟩ <;> subst same <;> exact old
  | finish =>
    rename_i dispatch
    exact reports6_dispatch4 dispatch old
  | badOption | sourceRouteFailed =>
    exact reports6_report old _ _ (fun impossible => by cases impossible)
  | _ => exact old

theorem drain_causes6 {cfg : Config} {s after : Machine} (step : IcmpDrain cfg s after)
    (reports : Reports6 cfg s) (outgoing : OutgoingCauses6 cfg s) :
    OutgoingCauses6 cfg after ∧ after.controls = [] ∧ after.errors = [] :=
  ⟨icmpDrain_causes6 step reports outgoing, icmpDrain_clear step⟩

theorem reports6_tick_of_saved {cfg : Config} {s : Machine} (old : Reports6 cfg s)
    (saved : ∀ source destination ident r,
      (Key.v6 source destination ident, r) ∈ s.slots →
      ∀ z, r.zero = some z → ReportCause6 cfg (timeExceeded (.v6 source destination ident) z))
    (now : Nat) : Reports6 cfg (s.tick cfg now) := by
  intro report member family
  simp only [Machine.tick, List.mem_append] at member
  rcases member with prior | new
  · exact old report prior family
  · obtain ⟨e, among, made⟩ := List.mem_filterMap.mp new
    have member := (List.mem_filter.mp among).1
    obtain ⟨key, r⟩ := e
    cases key with
    | v4 source destination protocol ident =>
      unfold expiryReport at made
      cases abandoned : r.abandoned with
      | true => simp only [abandoned, ite_true] at made; cases made
      | false =>
        simp only [abandoned, Bool.false_eq_true, ite_false] at made
        cases zero : r.zero with
        | none => rw [zero] at made; cases made
        | some z =>
          rw [zero] at made
          dsimp only at made
          cases permitted : z.reportable with
          | true => simp only [permitted, ite_true] at made; cases made; cases family
          | false => simp only [permitted, Bool.false_eq_true, ite_false] at made; cases made
    | v6 source destination ident =>
      unfold expiryReport at made
      cases abandoned : r.abandoned with
      | true => simp only [abandoned, ite_true] at made; cases made
      | false =>
        simp only [abandoned, Bool.false_eq_true, ite_false] at made
        cases zero : r.zero with
        | none => rw [zero] at made; cases made
        | some z =>
          rw [zero] at made
          dsimp only at made
          cases permitted : z.reportable with
          | true =>
            simp only [permitted, ite_true] at made
            cases made
            exact saved source destination ident r member z zero
          | false => simp only [permitted, Bool.false_eq_true, ite_false] at made; cases made

/-- Separate the receive/expiry provenance proof from the common transition
and ICMP-drain bookkeeping. The all-run theorem discharges both callbacks
from the saved parsed-header invariant. -/
theorem transition_causes6_of_reports {cfg : Config} {s after : Machine} {message : Message}
    (step : Transition cfg s message after) (outgoing : OutgoingCauses6 cfg s)
    (clear : s.controls = [] ∧ s.errors = [])
    (incoming : ∀ p lm middle, WellFormed6 p →
      Receive6 cfg s p (40 + payloadLength6 p) (byteAt p 6) 40 6 true lm false middle →
      Reports6 cfg middle)
    (expired : ∀ now, Reports6 cfg (s.tick cfg now)) :
    OutgoingCauses6 cfg after ∧ after.controls = [] ∧ after.errors = [] := by
  have reports : Reports6 cfg s := reports6_empty clear.2
  cases step with
  | packet4 middle after p b receive handled =>
    apply drain_causes6 handled (reports6_receive4 receive reports)
    intro o member
    rw [receive4_outgoing receive] at member
    exact outgoing o member
  | packet6 middle after p lm wf addressed receive handled =>
    apply drain_causes6 handled (incoming p lm middle wf receive)
    intro o member
    rw [receive6_outgoing receive] at member
    exact outgoing o member
  | tick after now later handled =>
    exact drain_causes6 handled (expired now) outgoing
  | portUnreachable4 after p b d wf context handled =>
    apply drain_causes6 handled
      (reports6_report (s := s.forgetDelivery d) reports d.reportable
        ⟨false, 3, 3, 0, d.invoking⟩ (fun impossible => by cases impossible))
    simpa only [OutgoingCauses6, Machine.forgetDelivery, report_icmpTransmitted] using outgoing
  | portUnreachable6 after p lm d wf context handled =>
    apply drain_causes6 handled
      (reports6_report (s := s.forgetDelivery d) reports d.reportable
        ⟨true, 1, 4, 0, d.invoking⟩ (fun _ => reportCause6_port cfg d.invoking))
    simpa only [OutgoingCauses6, Machine.forgetDelivery, report_icmpTransmitted] using outgoing
  | _ =>
    refine ⟨?_, clear⟩
    intro o member
    apply outgoing o
    first
    | exact member
    | simp_all only [Machine.emit, OutgoingCauses6, List.mem_cons, or_true]

#print axioms reports6_receive4
#print axioms drain_causes6
#print axioms reports6_tick_of_saved
#print axioms transition_causes6_of_reports

end IpSpec.Interface
