import IpLayer.Top.Runs.TakenStep
import StackProofs.Top.Glue.PollNativeRoutedLiftBase
import StackProofs.Top.Glue.PollEntryIpConfiguredV6Origin
import StackProofs.Top.Glue.PollNativeUnifiedIpCrossed

open Aeneas Aeneas.Std
open fictionet_layer_ip fictionet_interface_packets fictionet_interface_datagrams
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

/-- A step inside the host that makes no ICMPv6 error is a step of the RFC host. -/
private theorem _root_.IpLayerTop.InsideMove.host {c : Config} {st : IpEvolvedState} {now : Nat} {ev : Whole.Ev}
    {taken : TakenAddress} {start : InsideStart} {q : Whole.State} (move : InsideMove c st now ev taken start q)
    (plain : sendsError6 ev = false) :
    let hosts := Whole.Hosts.fixed (sizesInside ev st.q (insideHost (hostConfigTaking (st.hostConfig c) taken)))
    Whole.HostStepAnyIds4 hosts IpLayerHost.ipChoices { start.state st.q with six := (start.state st.q).six.onlyHeld } ev
      { q with sent4 := (start.state st.q).sent4 ++ q.sent4, six := (start.state st.q).six.onlyHeld } := by
  have ordinary : ¬ ev.Reconfig := by
    have about := move.about
    cases ev <;> first | exact id | exact False.elim (about.elim (absurd rfl) (absurd rfl))
  exact (Whole.StepAnyIds4.of_empty (takenStep_plain plain move.step)).hostFixed ordinary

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
  | inHost now ev taken =>
    obtain ⟨start, q, move, rfl⟩ := step.inside
    cases error : sendsError6 ev with
    | true => exact fun _ held => .inl (takenStep_error_reasm error move.step _ held)
    | false =>
      have entries := hostStep_reasm_entry (move.host error)
      exact entries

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
  | inHost now ev taken =>
    obtain ⟨start, q, move, rfl⟩ := step.inside
    cases error : sendsError6 ev with
    | true => cases ev <;> first | (cases error; done) | cases made
    | false =>
      have origin := hostStep_v6_transport_origin (move.host error) (pr' := pr) source
      exact origin made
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
  | inHost now e taken =>
    cases whole
    obtain ⟨start, q, move, rfl⟩ := step.inside
    cases error : sendsError6 ev with
    | false =>
      obtain ⟨_, hs, -⟩ := move.host error
      have origin := hostStep_six_origin hs six
      exact origin
    | true =>
      cases ev with
      | reject6 => exact .inl ⟨_, _, rfl⟩
      | completeReasmReject6 =>
        obtain ⟨r, -, -, -, -, mem, key, -⟩ := move.step
        exact .inr ⟨(_, r), mem, key⟩
      | handBack6 => cases six
      | _ => cases error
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
    {six : StartSix} {log : List IpNativeRoutedEv} {h : List IpEv} {was : StackAccept.Turning}
    (kept : Kept (ipNativeRoutedRfc c e4 g4 g6 six) RfcFormIpReading.ipReading log h) (crossed : Crossed c log was)
    (taken : ∃ e ∈ log, routedTakesV6 c e) :
    (∃ bytes mc, (Ev.below (ToIp.Packet (.Ipv6 bytes mc)) : IpEv) ∈ h) ∨ 1280 ≤ c.mtu.val := by
  obtain ⟨e, member, p, g, took⟩ := taken
  cases inside : StackAccept.insideOnly e with
  | true => exact .inr (crossed.six e member inside ⟨p, g, took⟩)
  | false =>
  have same := takes_of_outside (c₀ := c) inside
  have input : Whole.Below.input (.ipv6 p g) ∈ log.flatMap (ipNativeRoutedRfc c e4 g4 g6 six).below :=
    List.mem_flatMap.mpr ⟨e, member, by
      change Whole.Below.input (.ipv6 p g) ∈ ipNativeRoutedBelow c e
      rw [← same, took]
      exact List.mem_singleton_self _⟩
  rw [kept.below] at input
  exact .inl (mem_tookBelow_ipv6 [] h input)

/-- A record with an event about an IPv6 packet that came, or about the end of an IPv6 reassembly, has an
IPv6 packet that came from below, or the MTU is one that IPv6 may have. -/
theorem ipNativeRouted_kept_six_from_below
    {c : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {log : List IpNativeRoutedEv} {h : List IpEv} {was : StackAccept.Turning}
    (kept : Kept (ipNativeRoutedRfc c e4 g4 g6 six₀) RfcFormIpReading.ipReading log h) (crossed : Crossed c log was)
    {e : IpNativeRoutedEv} (logged : e ∈ log) {ev : Whole.Ev} (whole : StackAccept.wholeEvent e = some ev)
    (six : aboutSix ev = true) :
    (∃ bytes mc, (Ev.below (ToIp.Packet (.Ipv6 bytes mc)) : IpEv) ∈ h) ∨ 1280 ≤ c.mtu.val := by
  obtain ⟨_, run⟩ := kept.allowed
  exact kept_taken_v6 kept crossed (routed_runs_six_origin (ipNativeRoutedRfcIds4_allowed run) logged whole six)

theorem ipNativeRouted_kept_v6_transport_from_below
    {c : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six : StartSix} {log : List IpNativeRoutedEv} {h : List IpEv} {was : StackAccept.Turning}
    (kept : Kept (ipNativeRoutedRfc c e4 g4 g6 six) RfcFormIpReading.ipReading log h) (crossed : Crossed c log was)
    {pr : U8} {dg : Datagram (Slice U8)}
    (handed : (Ev.up (.record (.Upward (.Transport pr dg))) : IpEv) ∈ h)
    {a b : U128} (v6 : dg.endpoints = .V6 a b) :
    (∃ bytes mc, (Ev.below (ToIp.Packet (.Ipv6 bytes mc)) : IpEv) ∈ h) ∨ 1280 ≤ c.mtu.val := by
  obtain ⟨pr', d, made, source⟩ := read_v6_transport kept.up handed v6
  obtain ⟨_, run⟩ := kept.allowed
  exact kept_taken_v6 kept crossed (routed_runs_v6_transport_origin (ipNativeRoutedRfcIds4_allowed run) source made)

end StackGlue.Poll
