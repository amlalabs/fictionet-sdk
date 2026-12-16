import StackProofs.Top.Glue.PollNativeRoutedLiftHeaderInv

/-! Restore live IPv4 route entries in the exact IPv6-only ICMP observation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerTop IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- IPv6 ICMP leaves path estimates to the transport validator. Reinserting
IPv4 route entries preserves native IPv6 Echo response and no-hop decisions. -/
theorem answer6_restore_ipv4_routes
    {cfg : HostConfig} {paths next : HostPaths} {past : List (List UInt8 × List UInt8)}
    {fragments fragments' : List (Nat × BitVec 128 × BitVec 128 × BitVec 32 × Bytes)}
    {p : List UInt8} {now position slots : Nat} {act : Icmp6Action} {owe : List StackBoundary.Frame}
    (answer : Answer6 cfg ipChoices now { paths with routes := paths.routes.filter (fun e => e.key.ipv6) }
      past fragments p position act owe fragments' next (cacheSlots := slots)) :
    Answer6 cfg ipChoices now paths past fragments p position act owe fragments' paths (cacheSlots := slots) ∧
      next = { paths with routes := paths.routes.filter (fun e => e.key.ipv6) } := by
  classical
  let msg := slice p position (limit6 p - position)
  by_cases valid : ∀ e, ¬ Icmp6HasError (addr6 (source6 p)) (addr6 (destination6 p)) msg e
  · obtain ⟨parsed, refused, meaning, condition, allowed, outcome⟩ := answer.1 valid
    have validated : ipChoices.transportValidatedPmtu = true := rfl
    have same : next = { paths with routes := paths.routes.filter (fun e => e.key.ipv6) } := by
      cases act with
      | reply _ => exact outcome.2
      | discard => simpa only [validated, ↓reduceIte] using outcome.2.2
      | toUpperLayer _ message =>
        cases message <;> simpa only [validated, ↓reduceIte] using outcome.2.2
      | toIcmpUser _ | toTypeHandler _ => exact outcome.2.2
    refine ⟨⟨fun _ => ⟨parsed, refused, meaning, condition, allowed, ?_⟩,
      fun ⟨e, rejected⟩ => False.elim (valid e rejected)⟩, same⟩
    cases act with
    | reply output =>
      refine ⟨?_, rfl⟩
      rcases outcome.1 with emitted | ⟨empty, kept, silent | large⟩
      · exact Or.inl emitted
      · refine Or.inr ⟨empty, kept, Or.inl ?_⟩
        rintro ⟨hop, found⟩
        exact silent ⟨hop, (firstHop_v6_filter_iff (st := paths) (by rfl)).mpr found⟩
      · exact Or.inr ⟨empty, kept, Or.inr large⟩
    | discard =>
      exact ⟨outcome.1, outcome.2.1, by rw [validated]; rfl⟩
    | toUpperLayer _ message =>
      cases message <;> exact ⟨outcome.1, outcome.2.1, rfl⟩
    | toIcmpUser _ | toTypeHandler _ =>
      exact ⟨outcome.1, outcome.2.1, rfl⟩
  · have err : ∃ e, Icmp6HasError (addr6 (source6 p)) (addr6 (destination6 p)) msg e := by
      by_contra none
      exact valid (fun e found => none ⟨e, found⟩)
    obtain ⟨discarded, empty, kept, same⟩ := answer.2 err
    exact ⟨⟨fun good => by obtain ⟨e, bad⟩ := err; exact False.elim (good e bad),
      fun _ => ⟨discarded, empty, kept, rfl⟩⟩, same⟩

/-- Restore the full routed state's paths across the actual IPv6 ICMP event. -/
theorem whole_icmp6_restore_ipv4_routes
    {cfg : HostConfig} {q qV6' : Whole.State} {now : Nat} {p : List UInt8}
    {group : Bool} {out : Upward} {act : Icmp6Action} {owe : List StackBoundary.Frame}
    (step : Whole.Step cfg ipChoices
      { q with paths := { q.paths with routes := q.paths.routes.filter (fun e => e.key.ipv6) } }
      (.icmp6 now p group out act owe) qV6') :
    ∃ fragments',
      qV6' = { q with
        paths := { q.paths with routes := q.paths.routes.filter (fun e => e.key.ipv6) }
        owed := q.owed ++ owe
        sent6Frag := fragments' } ∧
      Whole.Step cfg ipChoices q (.icmp6 now p group out act owe)
        { q with owed := q.owed ++ owe, sent6Frag := fragments' } := by
  obtain ⟨position, paths, fragments', facts⟩ := Whole.step_icmp6_facts step
  obtain ⟨answer, kept⟩ := answer6_restore_ipv4_routes facts.answer
  refine ⟨fragments', ?_, Whole.StepIcmp6Facts.step (position := position) (paths := q.paths)
    (sent6Frag' := fragments') ⟨facts.upward, facts.accepted, answer, rfl⟩⟩
  rw [facts.state_eq, kept]

end StackGlue.Poll
