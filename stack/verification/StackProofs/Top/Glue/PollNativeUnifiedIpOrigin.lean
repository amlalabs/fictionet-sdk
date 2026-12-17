import StackProofs.Top.Glue.PollNativeRoutedLiftBase
import StackProofs.Top.Glue.PollEntryIpConfiguredV6Origin

open Aeneas Aeneas.Std
open fictionet_layer_ip fictionet_interface_packets fictionet_interface_datagrams
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

private def routedTakesV6 (c : Config) (ev : IpNativeRoutedEv) : Prop :=
  ∃ p g, ipNativeRoutedBelow c ev = [.input (.ipv6 p g)]

private theorem routed_step_reasm_entry
    {c : Config}
    {s s' : IpEvolvedState} {ev : IpNativeRoutedEv} (step : IpNativeRoutedStep c s ev s') :
    ∀ kr ∈ s'.q.reasm, kr ∈ s.q.reasm ∨ (∃ a b pr i, kr.1 = .v4 a b pr i) ∨ routedTakesV6 c ev := by
  cases ev with
  | evolved e => exact ipNativeEvolvedStep_reasm_entry step.1
  | orderedExpire4 now k owe =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := step
    exact fun _ held => Or.inl (List.mem_filter.mp held).1
  | routedRedirect4 now k =>
    cases k with
    | none =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := step
      exact fun _ held => Or.inl held
    | some k0 =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := step
      exact fun _ held => Or.inl (List.mem_filter.mp held).1
  | timed ev =>
    cases ev with
    | set _ => cases step; exact fun _ held => Or.inl held
    | closed _ => obtain ⟨_, rfl⟩ := step; exact fun _ held => Or.inl held
    | own _ _ _ _ _ =>
      obtain ⟨⟨_, about⟩, _, _, _, _, _, taken, rfl⟩ := step
      exact fun entry held => (takenStep_timed_entry about taken entry held).imp_right Or.inl

private theorem routed_runs_v6_reasm_origin
    {c : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six : Whole.Six} {log : List IpNativeRoutedEv} {s : IpEvolvedState}
    (run : IpNativeRoutedRuns c e4 g4 g6 six log s) :
    ∀ kr ∈ s.q.reasm, (∃ a b i, kr.1 = .v6 a b i) → ∃ e ∈ log, routedTakesV6 c e := by
  induction run with
  | nil initial =>
    intro kr held
    rw [initial.2.2.2.2.1.fields.reasm_nil] at held
    cases held
  | @snoc before s s' e _ step ih =>
    intro kr held key
    rcases routed_step_reasm_entry step kr held with prior | ⟨a, b, pr, i, v4⟩ | took
    · obtain ⟨origin, member, evidence⟩ := ih kr prior key
      exact ⟨origin, List.mem_append_left _ member, evidence⟩
    · obtain ⟨_, _, _, v6⟩ := key; rw [v4] at v6; cases v6
    · exact ⟨e, List.mem_append_right _ (List.mem_singleton_self e), took⟩

private theorem routed_step_v6_transport_origin
    {c : Config}
    {s s' : IpEvolvedState} {ev : IpNativeRoutedEv} (step : IpNativeRoutedStep c s ev s')
    {pr : Nat} {d : Received} (source : d.source.length = 16)
    (made : Whole.Up.upward (.transport pr d) ∈ ipNativeRoutedUp c ev) :
    routedTakesV6 c ev ∨ ∃ kr ∈ s.q.reasm, ∃ a b i, kr.1 = .v6 a b i := by
  cases ev with
  | evolved e => exact ipNativeEvolvedStep_v6_transport_origin step.1 source made
  | timed ev =>
    cases ev with
    | own ev _ _ _ _ =>
      obtain ⟨⟨_, about⟩, _⟩ := step
      cases ev <;> first
        | (change _ ∈ ([] : List Whole.Up) at made; cases made)
        | cases about
    | _ => cases made
  | _ => cases made

private theorem routed_runs_v6_transport_origin
    {c : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six : Whole.Six} {log : List IpNativeRoutedEv} {s : IpEvolvedState}
    (run : IpNativeRoutedRuns c e4 g4 g6 six log s)
    {pr : Nat} {d : Received} (source : d.source.length = 16)
    (made : Whole.Up.upward (.transport pr d) ∈ log.flatMap (ipNativeRoutedUp c)) :
    ∃ e ∈ log, routedTakesV6 c e := by
  induction run with
  | nil initial => cases made
  | @snoc before s s' e prior step ih =>
    rw [List.flatMap_append, List.flatMap_singleton] at made
    rcases List.mem_append.mp made with earlier | current
    · obtain ⟨origin, member, took⟩ := ih earlier
      exact ⟨origin, List.mem_append_left _ member, took⟩
    · rcases routed_step_v6_transport_origin step source current with took | ⟨kr, held, key⟩
      · exact ⟨e, List.mem_append_right _ (List.mem_singleton_self e), took⟩
      · obtain ⟨origin, member, took⟩ := routed_runs_v6_reasm_origin prior kr held key
        exact ⟨origin, List.mem_append_left _ member, took⟩

theorem ipNativeRouted_kept_v6_transport_from_below
    {c : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six : Whole.Six} {log : List IpNativeRoutedEv} {h : List IpEv}
    (kept : Kept (ipNativeRoutedRfc c e4 g4 g6 six) RfcFormIpReading.ipReading log h)
    {pr : U8} {dg : Datagram (Slice U8)}
    (handed : (Ev.up (.record (.Upward (.Transport pr dg))) : IpEv) ∈ h)
    {a b : U128} (v6 : dg.endpoints = .V6 a b) :
    ∃ bytes mc, (Ev.below (ToIp.Packet (.Ipv6 bytes mc)) : IpEv) ∈ h := by
  obtain ⟨pr', d, made, source⟩ := read_v6_transport kept.up handed v6
  obtain ⟨_, run⟩ := kept.allowed
  obtain ⟨e, member, p, g, took⟩ := routed_runs_v6_transport_origin run source made
  have input : Whole.Below.input (.ipv6 p g) ∈ log.flatMap (ipNativeRoutedRfc c e4 g4 g6 six).below :=
    List.mem_flatMap.mpr ⟨e, member, by
      change Whole.Below.input (.ipv6 p g) ∈ ipNativeRoutedBelow c e
      rw [took]
      exact List.mem_singleton_self _⟩
  rw [kept.below] at input
  exact mem_tookBelow_ipv6 [] h input

#print axioms ipNativeRouted_kept_v6_transport_from_below

end StackGlue.Poll
