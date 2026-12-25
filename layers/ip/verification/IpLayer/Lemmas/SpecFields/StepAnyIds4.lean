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

/-- Under the configuration the host has now, a step of an event that does not
reconfigure the host is a step of `HostStepAnyIds4`. -/
theorem StepAnyIds4.host {H : Hosts} {ch : Choices} {q q' : State} {e : Ev}
    (h : StepAnyIds4 (H.now q) ch q e q') (he : ¬ e.Reconfig) : HostStepAnyIds4 H ch q e q' := by
  obtain ⟨s, step, eq⟩ := h
  refine ⟨{ q' with sent4 := s }, (hostStep_iff he).2 step, ?_⟩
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
  · obtain ⟨q₁, h1, rfl⟩ :=
      hostStepAnyIds4_of_hostStep (H := Hosts.fixed cfg) ((hostStep_iff he).2 h)
    exact ⟨q₁.sent4, by cases q₁; exact (hostStep_iff he).1 h1, rfl⟩

/-- Without the Identification rule, a step that reads none of the datagrams sent is a step of `Step cfg`. -/
theorem StepAnyIds4.step {cfg : HostConfig} {ch : Choices} {q q' : State} {e : Ev}
    (h : StepAnyIds4 cfg ch q e q') (ordinary : ¬ e.Reconfig) (silent : e.readsIds4 = false) : Step cfg ch q e q' :=
  (hostStep_iff ordinary).1 ((hostStep_iff_anyIds4 (.fixed cfg) ch q e q').2
    ⟨StepAnyIds4.host (H := .fixed cfg) h ordinary, fun reads => by rw [silent] at reads; cases reads⟩)

/-- An event that sets nothing of the host keeps the configuration it has now. -/
theorem stepAnyIds4_now {H : Hosts} {cfg : HostConfig} {ch : Choices} {q q' : State} {e : Ev}
    (h : StepAnyIds4 cfg ch q e q') (he : ¬ e.SetsHost) : H.now q' = H.now q := by
  obtain ⟨s, step, -⟩ := h
  exact step_now (H := H) (q := { q with sent4 := [] }) (q' := { q' with sent4 := s }) step he

end FictionetSpec.Ip.Host.Whole
