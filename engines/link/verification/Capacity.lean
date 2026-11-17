import LinkEngineSpec

/-! The specified output queue grows on every targeted ARP request, even
when the caller never drains it. This is a property of the specification,
independent of any Rust representation. -/

namespace LinkCapacity

open LinkEngineSpec

def incoming : ArpPacket :=
  { hrd := 1, pro := 0x0800, op := 1,
    sha := Link.Examples.yMac.toList, spa := Link.Examples.yIp,
    tha := Link.Examples.xMac.toList, tpa := Link.Examples.xIp }

theorem incoming_valid : Link.Arp.WellFormed incoming ∧
    Link.Arp.isEthernetIPv4 incoming = true ∧ incoming.op = 1 ∧
    Examples.config.ipv4.contains incoming.tpa = true := by
  simp [Link.Arp.WellFormed, Link.Arp.isEthernetIPv4, Link.Arp.hrdEthernet,
    Link.Eth.etherTypeIPv4, incoming, Examples.config,
    Link.Examples.xMac, Link.Examples.yMac, Link.Examples.xIp, Link.Examples.yIp]

def response : Output :=
  .arp incoming.sha
    { incoming with
      op := 2
      sha := Examples.config.mac.toList
      spa := incoming.tpa
      tha := incoming.sha
      tpa := incoming.spa }

theorem receive_response (s : State) (hc : s.config = Examples.config)
    (hp : s.arpPending = []) :
    (receiveArp s incoming).config = Examples.config ∧
    (receiveArp s incoming).arpPending = [] ∧
    (receiveArp s incoming).out = s.out ++ [response] := by
  simp [receiveArp, incoming, hc, hp, Examples.config,
    Link.Examples.xMac, Link.Examples.yMac, Link.Examples.xIp,
    Link.Examples.yIp, emit, response]

def requests : Nat → State
  | 0 => Examples.start
  | n + 1 => receiveArp (requests n) incoming

theorem requests_shape (n : Nat) :
    (requests n).config = Examples.config ∧
    (requests n).arpPending = [] ∧
    (requests n).out.length = Examples.start.out.length + n := by
  induction n with
  | zero => exact ⟨rfl, rfl, by simp [requests]⟩
  | succ n ih =>
    obtain ⟨hc, hp, ho⟩ := receive_response (requests n) ih.1 ih.2.1
    exact ⟨hc, hp, by simp [requests, ho, ih.2.2, Nat.add_assoc]⟩

theorem run_append {s t u : State} {xs ys : List Action} {os ps : List (Option Output)}
    (first : Run s xs os t) (second : Run t ys ps u) :
    Run s (xs ++ ys) (os ++ ps) u := by
  induction first with
  | nil => exact second
  | cons head tail ih => exact .cons head (ih second)

theorem requests_run (n : Nat) :
    Run Examples.start (List.replicate n (.arp incoming))
      (List.replicate n none) (requests n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    rw [List.replicate_succ', List.replicate_succ']
    have last : Run (requests n) [.arp incoming] [none] (requests (n + 1)) :=
      .cons ⟨Examples.choices, rfl⟩ (.nil _)
    exact run_append ih last

theorem output_exceeds_every_bound (bound : Nat) :
    ∃ s actions observations, Initial Examples.start ∧
      Run Examples.start actions observations s ∧ bound < s.out.length := by
  refine ⟨requests (bound + 1), _, _, ?_, requests_run (bound + 1), ?_⟩
  · exact ⟨Examples.config, Examples.choices, by
      simp [Config.Valid, Examples.config, Link.Examples.xMac, Link.Examples.xIp], rfl⟩
  · have h := (requests_shape (bound + 1)).2.2
    omega

#print axioms output_exceeds_every_bound

def implementationRequests {σ : Type} (impl : Interface.Engine σ) : Nat → σ
  | 0 => impl.start Examples.config Examples.choices
  | n + 1 => (impl.step (implementationRequests impl n) (.arp incoming) Examples.choices).2

theorem implementation_reachable {σ : Type} (impl : Interface.Engine σ) (n : Nat) :
    impl.Reachable Examples.config (implementationRequests impl n) := by
  induction n with
  | zero => exact .start Examples.choices
  | succ n ih => exact .step (.arp incoming) Examples.choices ih

/-- The exact start and step obligations force the same unbounded pending
output lengths in every implementation's view. -/
theorem no_uniform_output_bound {σ : Type} (impl : Interface.Engine σ)
    (hs : impl.view (impl.start Examples.config Examples.choices) = Examples.start)
    (ht : ∀ st a c, impl.Reachable Examples.config st →
      ((impl.step st a c).1, impl.view (impl.step st a c).2) = step (impl.view st) a c) :
    ¬ ∃ bound, ∀ st, impl.Reachable Examples.config st → (impl.view st).out.length ≤ bound := by
  have views : ∀ n, impl.view (implementationRequests impl n) = requests n := by
    intro n
    induction n with
    | zero => exact hs
    | succ n ih =>
      have h := congrArg Prod.snd
        (ht (implementationRequests impl n) (.arp incoming) Examples.choices
          (implementation_reachable impl n))
      simpa only [implementationRequests, ih, step, requests] using h
  rintro ⟨bound, hb⟩
  have h := hb (implementationRequests impl (bound + 1)) (implementation_reachable impl _)
  rw [views] at h
  have hn := (requests_shape (bound + 1)).2.2
  omega

#print axioms no_uniform_output_bound

/-- The complete interface obligation record is incompatible with a
uniform bound on pending outputs. This diagnoses the frozen interface;
it is not a memory theorem about an implementation. -/
theorem obligations_preclude_output_bound {σ : Type} (impl : Interface.Engine σ)
    (layer : Link.Nd.Ipv6Layer) (h : Interface.Obligations layer impl) :
    ¬ ∃ bound, ∀ st, impl.Reachable Examples.config st →
      (impl.view st).out.length ≤ bound := by
  have hv : Examples.config.Valid := by
    simp [Config.Valid, Examples.config, Link.Examples.xMac, Link.Examples.xIp]
  exact no_uniform_output_bound impl
    (h.start Examples.config Examples.choices hv)
    (fun st a c hr => h.refines Examples.config st a c hv hr)

#print axioms obligations_preclude_output_bound

end LinkCapacity
