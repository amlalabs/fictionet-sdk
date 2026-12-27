import StackProofs.Acceptance.ControlArrivals
import StackProofs.Top.Glue.PollNativeRoutedLiftBase
import StackProofs.Top.Glue.PollEntryIpConfiguredV6Origin

open Aeneas Aeneas.Std
open fictionet_layer_ip fictionet_interface_packets fictionet_interface_datagrams
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

/-- The event takes an IPv6 packet from the link. -/
def routedTakesV6 (c : Config) (ev : IpNativeRoutedEv) : Prop :=
  ∃ p g, ipNativeRoutedBelow c ev = [.input (.ipv6 p g)]

private theorem routed_step_reasm_entry
    {c : Config}
    {s s' : IpEvolvedState} {ev : IpNativeRoutedEv} (step : IpNativeRoutedStep c s ev s') :
    ∀ kr ∈ s'.q.reasm, kr ∈ s.q.reasm ∨ (∃ a b pr i, kr.1 = .v4 a b pr i) ∨ routedTakesV6 c ev ∨
      ∃ from_ ∈ s.q.reasm, ∃ a b i, from_.1 = .v6 a b i := by
  cases ev with
  | evolved e => exact ipEvolvedStep_reasm_entry step.1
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

/-- A reassembly of IPv6 fragments is there after the record has taken an IPv6 packet. -/
theorem routed_runs_v6_reasm_origin
    {c : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six : StartSix} {log : List IpNativeRoutedEv} {s : IpEvolvedState}
    (run : IpNativeRoutedRuns c e4 g4 g6 six log s) :
    ∀ kr ∈ s.q.reasm, (∃ a b i, kr.1 = .v6 a b i) → ∃ e ∈ log, routedTakesV6 c e := by
  induction run with
  | nil initial =>
    intro kr held
    rw [initial.2.2.2.2.2.2.1.fields.reasm_nil] at held
    cases held
  | @snoc before s s' e _ step ih =>
    intro kr held key
    rcases routed_step_reasm_entry step kr held with prior | ⟨a, b, pr, i, v4⟩ | took | ⟨from_, there, six⟩
    · obtain ⟨origin, member, evidence⟩ := ih kr prior key
      exact ⟨origin, List.mem_append_left _ member, evidence⟩
    · obtain ⟨_, _, _, v6⟩ := key; rw [v4] at v6; cases v6
    · exact ⟨e, List.mem_append_right _ (List.mem_singleton_self e), took⟩
    · obtain ⟨origin, member, evidence⟩ := ih from_ there six
      exact ⟨origin, List.mem_append_left _ member, evidence⟩

private theorem routed_step_v6_transport_origin
    {c : Config}
    {s s' : IpEvolvedState} {ev : IpNativeRoutedEv} (step : IpNativeRoutedStep c s ev s')
    {pr : Nat} {d : Received} (source : d.source.length = 16)
    (made : Whole.Up.upward (.transport pr d) ∈ ipNativeRoutedUp c ev) :
    routedTakesV6 c ev ∨ ∃ kr ∈ s.q.reasm, ∃ a b i, kr.1 = .v6 a b i := by
  cases ev with
  | evolved e => exact ipEvolvedStep_v6_transport_origin step.1 source made
  | _ => cases made

private theorem routed_runs_v6_transport_origin
    {c : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six : StartSix} {log : List IpNativeRoutedEv} {s : IpEvolvedState}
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

private theorem routed_step_six_origin {c : Config} {s s' : IpEvolvedState} {e : IpNativeRoutedEv}
    (step : IpNativeRoutedStep c s e s') {ev : Whole.Ev} (whole : StackAccept.wholeEvent e = some ev)
    (six : aboutSix ev = true) : routedTakesV6 c e ∨ ∃ kr ∈ s.q.reasm, ∃ a b i, kr.1 = .v6 a b i := by
  cases e with
  | evolved e =>
    replace step := step.1
    cases e with
    | normal e =>
      cases whole
      obtain ⟨⟨_, _, ⟨_, took, -⟩, rfl⟩, -⟩ := step
      have origin := hostStep_six_origin took six
      exact origin
    | routed e now sg4 sg6 =>
      cases whole
      obtain ⟨_, nonConfig, _, _, _, _, took, rfl⟩ := step
      obtain ⟨_, hs, -⟩ := (anyIds4_iff.1 took).hostFixed nonConfig
      have origin := hostStep_six_origin hs six
      exact origin
    | taken e lookup address sg4 sg6 =>
      cases whole
      obtain ⟨_, nonConfig, _, _, _, _, _, took, rfl⟩ := step
      cases error : sendsError6 ev with
      | false =>
        obtain ⟨_, hs, -⟩ := (anyIds4_iff.1 (took.plain error)).hostFixed nonConfig
        have origin := hostStep_six_origin hs six
        exact origin
      | true =>
        obtain ⟨_, took, -⟩ := took
        cases ev with
        | reject6 => exact .inl ⟨_, _, rfl⟩
        | completeReasmReject6 =>
          obtain ⟨r, -, -, -, -, mem, key, -⟩ := took
          exact .inr ⟨(_, r), mem, key⟩
        | handBack6 => cases six
        | _ => cases error
    | routedWrap4 =>
      cases whole
      obtain ⟨_, _, _, _, _, _, _, rfl, _⟩ := step
      cases six
    | routedWrap6 =>
      cases whole
      obtain ⟨_, _, _, _, rfl, _⟩ := step
      cases six
    | configuredReconfig6 =>
      cases whole
      obtain ⟨_, _, _, _, moved⟩ := step
      rcases moved with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> cases six
    | _ => cases whole
  | _ => cases whole

private theorem routed_runs_six_origin
    {c : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {log : List IpNativeRoutedEv} {s : IpEvolvedState}
    (run : IpNativeRoutedRuns c e4 g4 g6 six₀ log s) {e : IpNativeRoutedEv} (logged : e ∈ log)
    {ev : Whole.Ev} (whole : StackAccept.wholeEvent e = some ev) (six : aboutSix ev = true) :
    ∃ e ∈ log, routedTakesV6 c e := by
  induction run with
  | nil => cases logged
  | @snoc before s s' last prior step ih =>
    rcases List.mem_append.mp logged with earlier | current
    · obtain ⟨origin, member, took⟩ := ih earlier
      exact ⟨origin, List.mem_append_left _ member, took⟩
    · cases List.mem_singleton.mp current
      rcases routed_step_six_origin step whole six with took | ⟨kr, held, key⟩
      · exact ⟨e, logged, took⟩
      · obtain ⟨origin, member, took⟩ := routed_runs_v6_reasm_origin prior kr held key
        exact ⟨origin, List.mem_append_left _ member, took⟩

private theorem kept_taken_v6
    {c : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six : StartSix} {log : List IpNativeRoutedEv} {h : List IpEv}
    (kept : Kept (ipNativeRoutedRfc c e4 g4 g6 six) RfcFormIpReading.ipReading log h)
    (taken : ∃ e ∈ log, routedTakesV6 c e) :
    ∃ bytes mc, (Ev.below (ToIp.Packet (.Ipv6 bytes mc)) : IpEv) ∈ h := by
  obtain ⟨e, member, p, g, took⟩ := taken
  have input : Whole.Below.input (.ipv6 p g) ∈ log.flatMap (ipNativeRoutedRfc c e4 g4 g6 six).below :=
    List.mem_flatMap.mpr ⟨e, member, by
      change Whole.Below.input (.ipv6 p g) ∈ ipNativeRoutedBelow c e
      rw [took]
      exact List.mem_singleton_self _⟩
  rw [kept.below] at input
  exact mem_tookBelow_ipv6 [] h input

/-- A record with an event about an IPv6 packet that came, or about the end of an IPv6 reassembly, has an
IPv6 packet that came from below. -/
theorem ipNativeRouted_kept_six_from_below
    {c : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {log : List IpNativeRoutedEv} {h : List IpEv}
    (kept : Kept (ipNativeRoutedRfc c e4 g4 g6 six₀) RfcFormIpReading.ipReading log h)
    {e : IpNativeRoutedEv} (logged : e ∈ log) {ev : Whole.Ev} (whole : StackAccept.wholeEvent e = some ev)
    (six : aboutSix ev = true) : ∃ bytes mc, (Ev.below (ToIp.Packet (.Ipv6 bytes mc)) : IpEv) ∈ h := by
  obtain ⟨_, run⟩ := kept.allowed
  exact kept_taken_v6 kept (routed_runs_six_origin (ipNativeRoutedRfcIds4_allowed run) logged whole six)

theorem ipNativeRouted_kept_v6_transport_from_below
    {c : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six : StartSix} {log : List IpNativeRoutedEv} {h : List IpEv}
    (kept : Kept (ipNativeRoutedRfc c e4 g4 g6 six) RfcFormIpReading.ipReading log h)
    {pr : U8} {dg : Datagram (Slice U8)}
    (handed : (Ev.up (.record (.Upward (.Transport pr dg))) : IpEv) ∈ h)
    {a b : U128} (v6 : dg.endpoints = .V6 a b) :
    ∃ bytes mc, (Ev.below (ToIp.Packet (.Ipv6 bytes mc)) : IpEv) ∈ h := by
  obtain ⟨pr', d, made, source⟩ := read_v6_transport kept.up handed v6
  obtain ⟨_, run⟩ := kept.allowed
  exact kept_taken_v6 kept (routed_runs_v6_transport_origin (ipNativeRoutedRfcIds4_allowed run) source made)

end StackGlue.Poll
