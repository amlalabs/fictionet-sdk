import IpLayer.Lemmas.SpecFields.HostPaths
import IpLayer.Lemmas.SpecFields.MaySend
import IpLayer.Lemmas.SpecFields.StepSend

set_option autoImplicit false

namespace FictionetSpec.Ip.Host.Whole

/-- A successful send reads the restriction from the datagram built for
this exact request, including the sole zero-source initialization case. -/
theorem step_send4_source_readback {cfg : HostConfig} {ch : Choices} {q q' : State}
    {now clockMs : Nat} {req : Send} {hop : List UInt8} {wire : List Ipv4Datagram}
    {frames : List StackBoundary.Frame}
    (step : Step cfg ch q (.send4 now clockMs req (.sent hop wire) frames .sent) q') :
    (¬ (hostAddresses cfg).directedBroadcast (addr4 req.source)) ∨
    (req.initializing = true ∧ (addr4 req.source).toNat = 0 ∧
      v4IsLimitedBroadcast (addr4 req.destination) ∧ req.protocol = 17) := by
  obtain ⟨paths, facts⟩ := step_send4_facts step
  obtain ⟨keep, _, sent⟩ := facts.send
  obtain ⟨d, admissible, _⟩ := sent
  have fields := admissible.1.fields
  rcases fields.may_send.fields.source_ok with
    ⟨_, _, _, directed, _⟩ | ⟨initializing, zero, limited, protocol⟩
  · exact .inl (fields.src_eq ▸ directed)
  · exact .inr ⟨initializing, fields.src_eq ▸ zero, fields.dst_eq ▸ limited,
      fields.protocol_eq ▸ protocol⟩

/-- A nonzero source in a successful send cannot be a directed broadcast. -/
theorem step_send4_nonzero_source_not_directed {cfg : HostConfig} {ch : Choices} {q q' : State}
    {now clockMs : Nat} {req : Send} {hop : List UInt8} {wire : List Ipv4Datagram}
    {frames : List StackBoundary.Frame}
    (step : Step cfg ch q (.send4 now clockMs req (.sent hop wire) frames .sent) q')
    (nonzero : (addr4 req.source).toNat ≠ 0) :
    ¬ (hostAddresses cfg).directedBroadcast (addr4 req.source) :=
  (step_send4_source_readback step).elim id (fun init => False.elim (nonzero init.2.1))

#print axioms step_send4_source_readback
#print axioms step_send4_nonzero_source_not_directed

end FictionetSpec.Ip.Host.Whole
