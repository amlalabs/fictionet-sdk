import IpLayer.Lemmas.SpecFields.HostStep
import RfcFormIpHostAnyIds4

/-! # A step without the IPv4 Identification rule, under one configuration

`StepAnyIds4 cfg` is to `Step cfg` what `HostStepAnyIds4` is to `HostStep`: the
step taken from the state with no IPv4 datagram sent, and the list put back
after it, with what the step sent added at its end. A step that sends an IPv4
datagram is shown from the emptied state (`StepAnyIds4.of_empty`), where the
IPv4 Identification rule sees only the datagram it sends; under the
configuration the host has now it is a step of `HostStepAnyIds4`
(`StepAnyIds4.host`). Every step of `HostStep` is one of `HostStepAnyIds4`
(`hostStepAnyIds4_of_hostStep`). -/

set_option autoImplicit false

namespace FictionetSpec.Ip.Host.Whole

/-- A step of `Step cfg` without its IPv4 Identification rule: from the state
with the list of IPv4 datagrams sent emptied, ending with the list `s`, and the
list after it the old one with `s` added. -/
def StepAnyIds4 (cfg : HostConfig) (ch : Choices) (q : State) (e : Ev) (q' : State) : Prop :=
  ∃ s, Step cfg ch { q with sent4 := [] } e { q' with sent4 := s } ∧ q'.sent4 = q.sent4 ++ s

/-- A step from the state with the list emptied, the list put back after it. -/
theorem StepAnyIds4.of_empty {cfg : HostConfig} {ch : Choices} {q q₁ : State} {e : Ev}
    (h : Step cfg ch { q with sent4 := [] } e q₁) :
    StepAnyIds4 cfg ch q e { q₁ with sent4 := q.sent4 ++ q₁.sent4 } :=
  ⟨q₁.sent4, by cases q₁; exact h, rfl⟩

/-- A step from the state with the list emptied that sends no IPv4 datagram
and changes nothing else. -/
theorem StepAnyIds4.of_empty_same {cfg : HostConfig} {ch : Choices} {q : State} {e : Ev}
    (h : Step cfg ch { q with sent4 := [] } e { q with sent4 := [] }) : StepAnyIds4 cfg ch q e q :=
  ⟨[], h, by simp⟩

/-- One datagram sent, or none, uses no Identification twice. -/
theorem uniqueEach_if {P : Prop} [Decidable P] {t l : Nat} {d : Ipv4Datagram} (alive : 0 < l) :
    Ipv4IdentificationUniqueEach ([] ++ if P then [(t, l, d)] else []) := by
  rw [List.nil_append]
  split
  · exact (uniqueEach_single t l d).2 alive
  · exact uniqueEach_nil

/-- Under the configuration the host has now, a step of an event that does not
reconfigure the host is a step of `HostStepAnyIds4`. -/
theorem StepAnyIds4.host {H : Hosts} {ch : Choices} {q q' : State} {e : Ev}
    (h : StepAnyIds4 (H.now q) ch q e q') (he : ¬ e.Reconfig) : HostStepAnyIds4 H ch q e q' := by
  obtain ⟨s, step, eq⟩ := h
  refine ⟨{ q' with sent4 := s }, step.host he, ?_⟩
  cases q'
  simp_all

/-- A step of `HostStepAnyIds4` that does not reconfigure the host is one under the configuration the host has now. -/
theorem HostStepAnyIds4.now {H : Hosts} {ch : Choices} {q q' : State} {e : Ev}
    (h : HostStepAnyIds4 H ch q e q') (he : ¬ e.Reconfig) (kept : H.Keeps e := by keeps_message) :
    StepAnyIds4 (H.now q) ch q e q' := by
  obtain ⟨q₁, step, rfl⟩ := h
  exact ⟨q₁.sent4, by cases q₁; exact (hostStep_iff he kept).1 step, rfl⟩

/-- A step under `cfg` is one of `Hosts.fixed cfg`, between the two states with the held IPv6 addresses. -/
theorem StepAnyIds4.hostFixed {cfg : HostConfig} {ch : Choices} {q q' : State} {e : Ev}
    (h : StepAnyIds4 cfg ch q e q') (he : ¬ e.Reconfig) :
    HostStepAnyIds4 (.fixed cfg) ch { q with six := q.six.onlyHeld } e
      { q' with six := q.six.onlyHeld } := by
  obtain ⟨s, step, eq⟩ := h
  refine ⟨{ q' with sent4 := s, six := q.six.onlyHeld },
    (hostStep_fixed (q := { q with sent4 := [] }) (q' := { q' with sent4 := s }) he).2 (step_set_six step _ rfl), ?_⟩
  cases q'
  simp_all

/-- A step of `HostStep` is a step of `HostStepAnyIds4`. -/
theorem hostStepAnyIds4_of_hostStep {H : Hosts} {ch : Choices} {q q' : State} {e : Ev}
    (h : HostStep H ch q e q') : HostStepAnyIds4 H ch q e q' :=
  ((hostStep_iff_anyIds4 H ch q e q').1 h).1

/-- Every step of `Step cfg` is one of `StepAnyIds4 cfg`. -/
theorem StepAnyIds4.of_step {cfg : HostConfig} {ch : Choices} {q q' : State} {e : Ev}
    (h : Step cfg ch q e q') : StepAnyIds4 cfg ch q e q' := by
  by_cases he : e.Reconfig
  · cases e with
    | linkMtu l => subst h; exact ⟨[], rfl, by simp⟩
    | linkAddress r => subst h; exact ⟨[], rfl, by simp⟩
    | setGateway4 g learned => subst h; exact ⟨[], rfl, by simp⟩
    | _ => exact absurd he id
  · have six : q'.six = q.six := step_six h
    obtain ⟨q₁, step, eq⟩ := hostStepAnyIds4_of_hostStep ((hostStep_fixed he).2 (step_set_six h q.six.onlyHeld rfl))
    refine ⟨q₁.sent4, step_of_set_six (six := q.six.onlyHeld) ((hostStep_fixed he).1 ?_) six rfl, ?_⟩
    · cases q₁
      simp_all
    · simp_all

/-- Without the Identification rule, a step that reads none of the datagrams sent is a step of `Step cfg`. -/
theorem StepAnyIds4.step {cfg : HostConfig} {ch : Choices} {q q' : State} {e : Ev}
    (h : StepAnyIds4 cfg ch q e q') (ordinary : ¬ e.Reconfig) (silent : e.readsIds4 = false) : Step cfg ch q e q' := by
  have six : q'.six = q.six := by
    obtain ⟨_, step, _⟩ := h
    have kept := step_six step
    exact kept
  exact step_of_set_six ((hostStep_fixed ordinary).1 ((hostStep_iff_anyIds4 ..).2
    ⟨h.hostFixed ordinary, fun reads => by rw [silent] at reads; cases reads⟩)) six rfl

/-- An event that sets nothing of the host keeps the configuration it has now. -/
theorem stepAnyIds4_now {H : Hosts} {cfg : HostConfig} {ch : Choices} {q q' : State} {e : Ev}
    (h : StepAnyIds4 cfg ch q e q') (he : ¬ e.SetsHost) : H.now q' = H.now q := by
  obtain ⟨s, step, -⟩ := h
  exact step_now (H := H) (q := { q with sent4 := [] }) (q' := { q' with sent4 := s }) step he

end FictionetSpec.Ip.Host.Whole
