import IpErrorActions6
import IpSavedPrefix6
import IpReceivedCauses6
import IpReceiveTrace6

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
  simp only [Machine.tick_eq, List.mem_append] at member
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

theorem SavedPrefix6.timeout_reportCause {cfg : Config} {z : Zero} (saved : SavedPrefix6 cfg z)
    (source destination : Bytes) (ident : Nat) :
    ReportCause6 cfg (timeExceeded (.v6 source destination ident) z) := by
  obtain ⟨p, limit, fp, field, lm, first, same, parsed, wf, declared, named, inside,
    ordinary, zero, more, next, queueable⟩ := saved
  rw [same]
  exact parsed.timeout_cause declared named inside ordinary zero more next queueable lm source destination ident

theorem reports6_tick {cfg : Config} {s : Machine} (saved : SlotPrefixes6 cfg s)
    (old : Reports6 cfg s) (now : Nat) : Reports6 cfg (s.tick cfg now) := by
  apply reports6_tick_of_saved old
  intro source destination ident r member z zero
  exact (saved _ r member ⟨source, destination, ident, rfl⟩ z zero).timeout_reportCause
    source destination ident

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
  | portUnreachable4 after p b d i wf context handled =>
    apply drain_causes6 handled
      (reports6_report (s := s.forgetDelivery i) reports d.reportable
        ⟨false, 3, 3, 0, d.invoking⟩ (fun impossible => by cases impossible))
    simpa only [OutgoingCauses6, Machine.forgetDelivery, report_icmpTransmitted] using outgoing
  | portUnreachable6 after p lm d i wf context handled =>
    apply drain_causes6 handled
      (reports6_report (s := s.forgetDelivery i) reports d.reportable
        ⟨true, 1, 4, 0, d.invoking⟩ (fun _ => reportCause6_port cfg d.invoking))
    simpa only [OutgoingCauses6, Machine.forgetDelivery, report_icmpTransmitted] using outgoing
  | _ =>
    refine ⟨?_, clear⟩
    intro o member
    apply outgoing o
    first
    | exact member
    | simp_all only [Machine.emit, OutgoingCauses6, List.mem_cons, or_true]

/-- Administrative transitions retain the saved fragment-zero provenance;
only actual IPv6 reception needs the receiver's prefix-preservation proof. -/
theorem transition_slotPrefixes6_of_arrival {cfg : Config} {s after : Machine} {message : Message}
    (step : Transition cfg s message after) (saved : SlotPrefixes6 cfg s)
    (incoming : ∀ p lm middle, WellFormed6 p →
      Receive6 cfg s p (40 + payloadLength6 p) (byteAt p 6) 40 6 true lm false middle →
      SlotPrefixes6 cfg middle) : SlotPrefixes6 cfg after := by
  cases step with
  | packet4 middle after p b receive handled =>
    exact slotPrefixes6_of_slots (Reassembly6.icmpDrain_slots handled)
      (slotPrefixes6_receive4 receive saved)
  | packet6 middle after p lm wf addressed receive handled =>
    exact slotPrefixes6_of_slots (Reassembly6.icmpDrain_slots handled)
      (incoming p lm middle wf receive)
  | tick after now later handled =>
    exact slotPrefixes6_of_slots (Reassembly6.icmpDrain_slots handled)
      (slotPrefixes6_tick now saved)
  | tickFull => exact slotPrefixes6_expire _ saved
  | finishFull4 => exact slotPrefixes6_drop _ _ (slotPrefixes6_put_none _ saved)
  | portUnreachable4 after p b d i wf context handled =>
    apply slotPrefixes6_of_slots (Reassembly6.icmpDrain_slots handled)
    exact slotPrefixes6_report _ _ saved
  | portUnreachable6 after p lm d i wf context handled =>
    apply slotPrefixes6_of_slots (Reassembly6.icmpDrain_slots handled)
    exact slotPrefixes6_report _ _ saved
  | _ => exact saved

/-- Every actual engine step preserves both saved IPv6 packet provenance and
the cause, quote and return destination of every queued IPv6 ICMP error. -/
theorem transition_causes6 {cfg : Config} {s after : Machine} {message : Message}
    (step : Transition cfg s message after) (saved : SlotPrefixes6 cfg s)
    (outgoing : OutgoingCauses6 cfg s) (clear : s.controls = [] ∧ s.errors = []) :
    SlotPrefixes6 cfg after ∧ OutgoingCauses6 cfg after ∧
      after.controls = [] ∧ after.errors = [] := by
  have reports : Reports6 cfg s := reports6_empty clear.2
  refine ⟨transition_slotPrefixes6_of_arrival step saved ?_,
    transition_causes6_of_reports step outgoing clear ?_ (reports6_tick saved reports)⟩
  · intro p lm middle ok received
    exact (receive6_initial_preserves received ok saved reports).1
  · intro p lm middle ok received
    exact (receive6_initial_preserves received ok saved reports).2

theorem run_causes6 {cfg : Config} {s after : Machine} (initial : Initial cfg s)
    (run : Run cfg s after) :
    SlotPrefixes6 cfg after ∧ OutgoingCauses6 cfg after ∧
      after.controls = [] ∧ after.errors = [] := by
  have quiet : s.slots = [] ∧ s.icmpTransmitted = [] ∧ s.controls = [] ∧ s.errors = [] := by
    rw [initial_eq_start initial]
    exact ⟨rfl, rfl, rfl, rfl⟩
  induction run with
  | refl =>
    refine ⟨?_, ?_, quiet.2.2⟩
    · intro k r member
      rw [quiet.1] at member
      cases member
    · intro o member
      rw [quiet.2.1] at member
      cases member
  | step message first next ih =>
    exact transition_causes6 next ih.1 ih.2.1 ih.2.2

/-- The input sequence and received bytes are arbitrary. The implementation's
ordinary step obligations supply the actual IPv6 error cause in every
reachable state, with no packet-validity or transition-enabling premise. -/
theorem Obligations.error_causes6 {State : Type} {e : Engine State} (o : Obligations e)
    (cfg : Config) {s : State} (reachable : e.Reachable cfg s) :
    OutgoingCauses6 cfg (e.view s) := by
  obtain ⟨start, initial, run⟩ := o.initial_run cfg reachable
  exact (run_causes6 initial run).2.1

#print axioms reports6_receive4
#print axioms drain_causes6
#print axioms reports6_tick_of_saved
#print axioms reports6_tick
#print axioms transition_causes6_of_reports
#print axioms transition_slotPrefixes6_of_arrival
#print axioms transition_causes6
#print axioms run_causes6
#print axioms Obligations.error_causes6

end IpSpec.Interface
