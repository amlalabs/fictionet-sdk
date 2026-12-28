import RfcFormIpHost

/-! # Named views of `Whole.Step`: path events

One view per clause of `Whole.Step` for `advice`, `linkFailure`, `raise`,
`forget` and `maxSizes`: `Step<Event>Facts`, with `step_<event>_facts` and
`Step<Event>Facts.step`. Each view is a structure with one named field per
conjunct of the spec's definition, in the spec's order and with the spec's
text, and the two theorems between them; proofs read the facts by name. -/

set_option autoImplicit false

open Machines

namespace FictionetSpec.Ip.Host.Whole

open FictionetSpec.Ip (Ipv4Datagram Icmp4Action Icmp6Action Icmp4ErrorContext Ipv4Arrival
  Ipv6Arrival Icmp4ErrorResponse Icmp6ReportFor Icmp6RejectionReport Icmp4AllowedAction
  Icmp6AllowedAction Icmp4Cause Icmp6Cause Ipv4Encodes Ipv6Encodes Ipv6Error ipv4Meaning
  icmp4Meaning Ipv4IdentificationUnique Ipv6IdentificationCounted Ipv6Split
  Ipv6Fragmentation Ipv6Parts natBytes)

/-- The facts of an `advice` step (RFC 1122 3.3.1.4), by name. -/
structure StepAdviceFacts (cfg : HostConfig) (q : State) (sense : Advice) (k : PathKey)
    (q' : State) (paths : HostPaths) : Prop where
  advice_received : AdviceReceived cfg q.paths sense k paths
  state_eq : q' = { q with paths := paths }

/-- `Step` on `.advice`, read by name. -/
theorem step_advice_facts {cfg : HostConfig} {ch : Choices} {q : State} {sense : Advice}
    {k : PathKey} {q' : State}
    (hview : Step cfg ch q (.advice sense k) q') :
    ∃ (paths : HostPaths), StepAdviceFacts cfg q sense k q' paths := by
  obtain ⟨x_paths, x_advice_received, x_state_eq⟩ := hview
  exact ⟨x_paths, x_advice_received, x_state_eq⟩

/-- `Step` on `.advice`, from its named facts. -/
theorem StepAdviceFacts.step {cfg : HostConfig} {ch : Choices} {q : State} {sense : Advice}
    {k : PathKey} {q' : State} {paths : HostPaths}
    (hview : StepAdviceFacts cfg q sense k q' paths) :
    Step cfg ch q (.advice sense k) q' := by
  obtain ⟨x_advice_received, x_state_eq⟩ := hview
  exact ⟨paths, x_advice_received, x_state_eq⟩

/-- The facts of a `linkFailure` step, by name. -/
structure StepLinkFailureFacts (q : State) (f : StackBoundary.LinkFailure) (q' : State)
    (paths : HostPaths) : Prop where
  failure_received : LinkFailureReceived q.paths f paths
  state_eq : q' = { q with paths := paths }

/-- `Step` on `.linkFailure`, read by name. -/
theorem step_link_failure_facts {cfg : HostConfig} {ch : Choices} {q : State}
    {f : StackBoundary.LinkFailure} {q' : State}
    (hview : Step cfg ch q (.linkFailure f) q') :
    ∃ (paths : HostPaths), StepLinkFailureFacts q f q' paths := by
  obtain ⟨x_paths, x_failure_received, x_state_eq⟩ := hview
  exact ⟨x_paths, x_failure_received, x_state_eq⟩

/-- `Step` on `.linkFailure`, from its named facts. -/
theorem StepLinkFailureFacts.step {cfg : HostConfig} {ch : Choices} {q : State}
    {f : StackBoundary.LinkFailure} {q' : State} {paths : HostPaths}
    (hview : StepLinkFailureFacts q f q' paths) :
    Step cfg ch q (.linkFailure f) q' := by
  obtain ⟨x_failure_received, x_state_eq⟩ := hview
  exact ⟨paths, x_failure_received, x_state_eq⟩

/-- The facts of a `raise` step (RFC 1191 6.3, RFC 8201 4), by name. -/
structure StepRaiseFacts (cfg : HostConfig) (q : State) (now : Nat) (k : PathKey) (pmtu : Nat)
    (q' : State) (paths : HostPaths) : Prop where
  pmtu_raised : PmtuRaised (q.cfg6 cfg) q.paths now k pmtu paths
  state_eq : q' = { q with paths := paths }

/-- `Step` on `.raise`, read by name. -/
theorem step_raise_facts {cfg : HostConfig} {ch : Choices} {q : State} {now : Nat} {k : PathKey}
    {pmtu : Nat} {q' : State}
    (hview : Step cfg ch q (.raise now k pmtu) q') :
    ∃ (paths : HostPaths), StepRaiseFacts cfg q now k pmtu q' paths := by
  obtain ⟨x_paths, x_pmtu_raised, x_state_eq⟩ := hview
  exact ⟨x_paths, x_pmtu_raised, x_state_eq⟩

/-- `Step` on `.raise`, from its named facts. -/
theorem StepRaiseFacts.step {cfg : HostConfig} {ch : Choices} {q : State} {now : Nat}
    {k : PathKey} {pmtu : Nat} {q' : State} {paths : HostPaths}
    (hview : StepRaiseFacts cfg q now k pmtu q' paths) :
    Step cfg ch q (.raise now k pmtu) q' := by
  obtain ⟨x_pmtu_raised, x_state_eq⟩ := hview
  exact ⟨paths, x_pmtu_raised, x_state_eq⟩

/-- The facts of a `forget` step (RFC 1191 6.3, RFC 8201 4), by name. -/
structure StepForgetFacts (cfg : HostConfig) (q : State) (now : Nat) (k : PathKey) (q' : State)
    (paths : HostPaths) : Prop where
  path_forgotten : PathForgotten cfg q.paths now k paths
  state_eq : q' = { q with paths := paths }

/-- `Step` on `.forget`, read by name. -/
theorem step_forget_facts {cfg : HostConfig} {ch : Choices} {q : State} {now : Nat} {k : PathKey}
    {q' : State}
    (hview : Step cfg ch q (.forget now k) q') :
    ∃ (paths : HostPaths), StepForgetFacts cfg q now k q' paths := by
  obtain ⟨x_paths, x_path_forgotten, x_state_eq⟩ := hview
  exact ⟨x_paths, x_path_forgotten, x_state_eq⟩

/-- `Step` on `.forget`, from its named facts. -/
theorem StepForgetFacts.step {cfg : HostConfig} {ch : Choices} {q : State} {now : Nat}
    {k : PathKey} {q' : State} {paths : HostPaths}
    (hview : StepForgetFacts cfg q now k q' paths) :
    Step cfg ch q (.forget now k) q' := by
  obtain ⟨x_path_forgotten, x_state_eq⟩ := hview
  exact ⟨paths, x_path_forgotten, x_state_eq⟩

/-- The facts of a `maxSizes` step (RFC 1122 3.3.1.2, 3.4), by name. -/
structure StepMaxSizesFacts (cfg : HostConfig) (q : State) (k : PathKey) (mmsR mmsS : Nat)
    (q' : State) : Prop where
  max_sizes : MaxSizesWithPmtu4 { cfg with emtu4 := emtu4Of cfg q.reassembly_data4 } q.paths q.pmtu4 k mmsR mmsS
  state_eq : q' = q

/-- `Step` on `.maxSizes`, read by name. -/
theorem step_max_sizes_facts {cfg : HostConfig} {ch : Choices} {q : State} {k : PathKey}
    {mmsR mmsS : Nat} {q' : State}
    (hview : Step cfg ch q (.maxSizes k mmsR mmsS) q') :
    StepMaxSizesFacts cfg q k mmsR mmsS q' := by
  obtain ⟨x_max_sizes, x_state_eq⟩ := hview
  exact ⟨x_max_sizes, x_state_eq⟩

/-- `Step` on `.maxSizes`, from its named facts. -/
theorem StepMaxSizesFacts.step {cfg : HostConfig} {ch : Choices} {q : State} {k : PathKey}
    {mmsR mmsS : Nat} {q' : State}
    (hview : StepMaxSizesFacts cfg q k mmsR mmsS q') :
    Step cfg ch q (.maxSizes k mmsR mmsS) q' := by
  obtain ⟨x_max_sizes, x_state_eq⟩ := hview
  exact ⟨x_max_sizes, x_state_eq⟩

end FictionetSpec.Ip.Host.Whole
