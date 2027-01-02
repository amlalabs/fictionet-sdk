import RfcFormIpHost
import IpLayer.Lemmas.SpecFields.HostStepAnyIds4

/-! # The spec's steps keep its arena counts

`Whole.Step` never changes `slots` (the reassembly slots) or `ring` (the
places for owed ICMP messages): every step leaves the state as it was or
updates other fields. So along a run they are the start's
(`runs_counts`). -/

open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerRuns

/-- **A step keeps `slots` and `ring`.** -/
theorem step_counts {cfg : HostConfig} {ch : Whole.Choices} {q q' : Whole.State} {e : Whole.Ev}
    (h : Whole.Step cfg ch q e q') : q'.slots = q.slots ∧ q'.ring = q.ring := by
  cases e <;> unfold Whole.Step at h <;> simp only [Whole.State.owe, Whole.Aged, Whole.Queued6] at h <;> aesop

/-- **A run keeps `slots` and `ring`** from its start. -/
theorem runs_counts {cfg : HostConfig} {ch : Whole.Choices} {P : Whole.State → Prop}
    {l : List Whole.Ev} {q : Whole.State} (r : Machines.Rfc.Runs P (Whole.Step cfg ch) l q) :
    ∃ q₀, P q₀ ∧ q.slots = q₀.slots ∧ q.ring = q₀.ring := by
  induction r with
  | nil h => exact ⟨_, h, rfl, rfl⟩
  | snoc _ st ih =>
    obtain ⟨q₀, h₀, hs, hr⟩ := ih
    obtain ⟨s', r'⟩ := step_counts st
    exact ⟨q₀, h₀, s'.trans hs, r'.trans hr⟩

/-- **A step of the host rules keeps `slots` and `ring`.** -/
theorem hostStep_counts {H : Whole.Hosts} {ch : Whole.Choices} {q q' : Whole.State} {e : Whole.Ev}
    (h : Whole.HostStep H ch q e q') : q'.slots = q.slots ∧ q'.ring = q.ring := by
  by_cases he : e.Reconfig
  · obtain ⟨-, -, -, slots, ring, -⟩ := h.reconfig_frame he
    exact ⟨slots, ring⟩
  · obtain step | ⟨_, _, _, lost⟩ := h.step_or_loses he
    · exact step_counts step
    · rw [lost.frame]
      exact ⟨rfl, rfl⟩

/-- **A run of the host rules keeps `slots` and `ring`** from its start. -/
theorem runs_counts_host {H : Whole.Hosts} {ch : Whole.Choices} {P : Whole.State → Prop}
    {l : List Whole.Ev} {q : Whole.State} (r : Machines.Rfc.Runs P (Whole.HostStepAnyIds4 H ch) l q) :
    ∃ q₀, P q₀ ∧ q.slots = q₀.slots ∧ q.ring = q₀.ring := by
  induction r with
  | nil h => exact ⟨_, h, rfl, rfl⟩
  | snoc _ st ih =>
    obtain ⟨q₀, h₀, hs, hr⟩ := ih
    obtain ⟨_, st, rfl⟩ := st
    obtain ⟨s', r'⟩ := hostStep_counts st
    exact ⟨q₀, h₀, s'.trans hs, r'.trans hr⟩

end IpLayerRuns
