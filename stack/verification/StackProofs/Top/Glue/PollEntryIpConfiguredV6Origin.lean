import StackProofs.Top.Glue.PollEntryIpNativeMinMtuCompat
import IpLayer.Top.Join.V6UpFromBelow

/-! IPv6 packet provenance across the evolving IP configuration and native MTU range. -/

open Aeneas Aeneas.Std
open fictionet_layer_ip fictionet_interface_packets fictionet_interface_datagrams
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

def evolvedTakesV6 (c : Config) (ev : IpEvolvedEv) : Prop :=
  ∃ p g, ipEvolvedBelow c ev = [.input (.ipv6 p g)]

theorem ipEvolvedStep_reasm_entry
    {c : Config}
    {s s' : IpEvolvedState} {ev : IpEvolvedEv} (step : IpEvolvedStep c s ev s') :
    ∀ kr ∈ s'.q.reasm, kr ∈ s.q.reasm ∨ (∃ a b pr i, kr.1 = .v4 a b pr i) ∨ evolvedTakesV6 c ev ∨
      ∃ from_ ∈ s.q.reasm, ∃ a b i, from_.1 = .v6 a b i := by
  cases ev with
  | normal e =>
    obtain ⟨⟨_, q, took, rfl⟩, -⟩ := step
    have entries := hostStep_reasm_entry took.1
    exact entries
  | routed e now sg4 sg6 =>
    obtain ⟨_, nonConfig, _, _, _, q, took, rfl⟩ := step
    have native : Whole.HostStepAnyIds4 (.fixed (hostConfigWithStatic (s.hostConfig c) sg4 sg6))
        RfcFormIpReading.ipHostChoices s.q e q :=
      took.toAny.host (H := .fixed _) nonConfig
    have entries := hostStep_reasm_entry native
    exact entries
  | taken e lookup address sg4 sg6 =>
    obtain ⟨_, nonConfig, _, _, _, _, q, took, rfl⟩ := step
    cases error : sendsError6 e with
    | true =>
      obtain ⟨⟨_, one, rfl⟩, -⟩ := took
      have kept := takenStep_error_reasm error one
      exact fun _ held => .inl (kept _ held)
    | false =>
      have entries := hostStep_reasm_entry ((took.plain error).toAny.host (H := .fixed _) nonConfig)
      exact entries
  | setting _ =>
    intro kr held
    rw [(IpSettingStep.kept step).reasm] at held
    exact Or.inl held
  | routedWrap4 _ _ _ _ _ =>
    have hre := (ipEvolvedStep_routedWrap4_frame_fields step).2.2.2.2.1
    intro kr held
    rw [hre] at held
    exact Or.inl held
  | routedWrap6 _ _ _ _ =>
    have hre := (ipEvolvedStep_routedWrap6_frame_fields step).2.2.2.2.1
    intro kr held
    rw [hre] at held
    exact Or.inl held
  | commit _ =>
    obtain ⟨_, rfl⟩ := step
    exact fun _ held => Or.inl held
  | configuredOut now f =>
    obtain ⟨_, _, _, _, _, rfl⟩ := step
    exact fun _ held => Or.inl held
  | configuredOutUnsent f why =>
    obtain ⟨_, _, _, _, rfl⟩ := step
    exact fun _ held => Or.inl held
  | configuredExpire4 now k owe =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := step
    exact fun _ held => Or.inl (List.mem_filter.mp held).1
  | configuredReconfig6 e e6 gw6 now6 six =>
    obtain ⟨_, _, _, _, moved⟩ := step
    rcases moved with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    all_goals exact fun _ held => Or.inl held

private theorem runs_v6_reasm_origin
    {c : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six : StartSix} {log : List IpEvolvedEv} {s : IpEvolvedState}
    (run : IpNativeEvolvedRuns c e4 g4 g6 six log s) :
    ∀ kr ∈ s.q.reasm, (∃ a b i, kr.1 = .v6 a b i) → ∃ e ∈ log, evolvedTakesV6 c e := by
  induction run with
  | nil initial =>
    intro kr held
    rw [initial.2.2.2.2.1.fields.reasm_nil] at held
    cases held
  | @snoc before s s' e _ step ih =>
    intro kr held key
    rcases ipEvolvedStep_reasm_entry step kr held with prior | ⟨a, b, pr, i, v4⟩ | took | ⟨from_, there, six⟩
    · obtain ⟨origin, member, evidence⟩ := ih kr prior key
      exact ⟨origin, List.mem_append_left _ member, evidence⟩
    · obtain ⟨_, _, _, v6⟩ := key
      rw [v4] at v6
      cases v6
    · exact ⟨e, List.mem_append_right _ (List.mem_singleton_self e), took⟩
    · obtain ⟨origin, member, evidence⟩ := ih from_ there six
      exact ⟨origin, List.mem_append_left _ member, evidence⟩

theorem ipEvolvedStep_v6_transport_origin
    {c : Config}
    {s s' : IpEvolvedState} {ev : IpEvolvedEv} (step : IpEvolvedStep c s ev s')
    {pr : Nat} {d : Received} (source : d.source.length = 16)
    (made : Whole.Up.upward (.transport pr d) ∈ ipEvolvedUp c ev) :
    evolvedTakesV6 c ev ∨ ∃ kr ∈ s.q.reasm, ∃ a b i, kr.1 = .v6 a b i := by
  cases ev with
  | normal e =>
    obtain ⟨⟨_, q, took, rfl⟩, -⟩ := step
    have origin := hostStep_v6_transport_origin took.1 (pr' := pr) source
    exact origin made
  | routed e now sg4 sg6 =>
    obtain ⟨_, nonConfig, _, _, _, q, took, rfl⟩ := step
    have native : Whole.HostStepAnyIds4 (.fixed (hostConfigWithStatic (s.hostConfig c) sg4 sg6))
        RfcFormIpReading.ipHostChoices s.q e q :=
      took.toAny.host (H := .fixed _) nonConfig
    have origin := hostStep_v6_transport_origin native (pr' := pr) source
    exact origin made
  | taken e lookup address sg4 sg6 =>
    obtain ⟨_, nonConfig, _, _, _, _, q, took, rfl⟩ := step
    cases error : sendsError6 e with
    | true => cases e <;> first | (cases error; done) | cases made
    | false =>
      have origin := hostStep_v6_transport_origin ((took.plain error).toAny.host (H := .fixed _) nonConfig)
        (pr' := pr) source
      exact origin made
  | routedWrap4 _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, rfl, _⟩ := step
    cases made
  | routedWrap6 _ _ _ _ =>
    obtain ⟨_, _, _, _, rfl, _⟩ := step
    cases made
  | setting setting =>
    cases setting with
    | timeout ms ok => cases ok <;> simp [ipEvolvedUp, Whole.whole, Rfc.ofSteps] at made
    | anyIp _ _ | group _ => cases made
  | _ => cases made

private theorem runs_v6_transport_origin
    {c : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six : StartSix} {log : List IpEvolvedEv} {s : IpEvolvedState}
    (run : IpNativeEvolvedRuns c e4 g4 g6 six log s)
    {pr : Nat} {d : Received} (source : d.source.length = 16)
    (made : Whole.Up.upward (.transport pr d) ∈ log.flatMap (ipEvolvedUp c)) :
    ∃ e ∈ log, evolvedTakesV6 c e := by
  induction run with
  | nil initial => cases made
  | @snoc before s s' e prior step ih =>
    rw [List.flatMap_append, List.flatMap_singleton] at made
    rcases List.mem_append.mp made with earlier | current
    · obtain ⟨origin, member, took⟩ := ih earlier
      exact ⟨origin, List.mem_append_left _ member, took⟩
    · rcases ipEvolvedStep_v6_transport_origin step source current with took | ⟨kr, held, key⟩
      · exact ⟨e, List.mem_append_right _ (List.mem_singleton_self e), took⟩
      · obtain ⟨origin, member, took⟩ := runs_v6_reasm_origin prior kr held key
        exact ⟨origin, List.mem_append_left _ member, took⟩

/-- An IPv6 transport datagram in a kept history of the evolved IP rule has a corresponding
IPv6 packet from the link. -/
theorem ipNativeEvolved_kept_v6_transport_from_below
    {c : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six : StartSix} {log : List IpEvolvedEv} {h : List IpEv}
    (kept : Kept (ipNativeEvolvedRfc c e4 g4 g6 six) RfcFormIpReading.ipReading log h)
    {pr : U8} {dg : Datagram (Slice U8)}
    (handed : (Ev.up (.record (.Upward (.Transport pr dg))) : IpEv) ∈ h)
    {a b : U128} (v6 : dg.endpoints = .V6 a b) :
    ∃ bytes mc, (Ev.below (ToIp.Packet (.Ipv6 bytes mc)) : IpEv) ∈ h := by
  obtain ⟨pr', d, made, source⟩ := read_v6_transport kept.up handed v6
  obtain ⟨_, run⟩ := kept.allowed
  obtain ⟨e, member, p, g, took⟩ := runs_v6_transport_origin run source made
  have input : Whole.Below.input (.ipv6 p g) ∈ log.flatMap (ipNativeEvolvedRfc c e4 g4 g6 six).below :=
    List.mem_flatMap.mpr ⟨e, member, by
      change Whole.Below.input (.ipv6 p g) ∈ ipEvolvedBelow c e
      rw [took]
      exact List.mem_singleton_self _⟩
  rw [kept.below] at input
  exact mem_tookBelow_ipv6 [] h input

/-- An IPv6 transport datagram in a native evolved IP history has a corresponding
IPv6 packet from the link. -/
theorem IpNativeEvolvedRel.v6_transport_from_below
    {R MB : Usize} {c : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {log : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeEvolvedRel c e4 g4 g6 six ctor s log h)
    {pr : U8} {dg : Datagram (Slice U8)}
    (handed : (Ev.up (.record (.Upward (.Transport pr dg))) : IpEv) ∈ h)
    {a b : U128} (v6 : dg.endpoints = .V6 a b) :
    ∃ bytes mc, (Ev.below (ToIp.Packet (.Ipv6 bytes mc)) : IpEv) ∈ h :=
  ipNativeEvolved_kept_v6_transport_from_below rel.kept handed v6

/-- An IPv6 transport datagram in an evolved IP history has a corresponding
IPv6 packet from the link. -/
theorem IpEvolvedRel.v6_transport_from_below
    {R MB : Usize} {c : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {log : List IpEvolvedEv} {h : List IpEv}
    (rel : IpEvolvedRel c e4 g4 g6 six ctor s log h)
    {pr : U8} {dg : Datagram (Slice U8)}
    (handed : (Ev.up (.record (.Upward (.Transport pr dg))) : IpEv) ∈ h)
    {a b : U128} (v6 : dg.endpoints = .V6 a b) :
    ∃ bytes mc, (Ev.below (ToIp.Packet (.Ipv6 bytes mc)) : IpEv) ∈ h :=
  ipNativeEvolved_kept_v6_transport_from_below (ipNativeEvolved_kept_of_evolved rel.kept) handed v6

#print axioms IpNativeEvolvedRel.v6_transport_from_below
#print axioms IpEvolvedRel.v6_transport_from_below

end StackGlue.Poll
