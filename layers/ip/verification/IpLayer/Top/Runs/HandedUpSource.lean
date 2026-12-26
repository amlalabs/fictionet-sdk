import IpLayer.Top.Form.Rfc
import IpLayer.Top.Runs.TakenStep

/-! # A datagram that IP hands to a transport came from a host outside

Not from 127.0.0.0/8 or ::1: such an address "MUST NOT appear outside a host" (RFC 1122 3.2.1.3 (g)). Nor, over IPv6, from
a group (`ipNativeRoutedRuns_source`). Only UDP is given datagrams of a host that has no address yet, which the rules judge
apart; they are left out here. -/

open FictionetSpec.Ip FictionetSpec.Ip.Host Machines

set_option autoImplicit false

namespace IpLayerTop

/-- The source of `d` is not a loopback address. Over IPv6 it is no group either. -/
def FromOutside (d : Received) : Prop :=
  (d.source.length = 4 → loopback4 d.source = false) ∧
    (d.source.length = 16 → loopback6 d.source = false ∧ multicast6 d.source = false)

section Host

variable {H host : Whole.Hosts} {ch : Whole.Choices} {cfg wide : HostConfig} {q q' : Whole.State} {e : Whole.Ev}
  {protocol : Nat} {d : Received}

private theorem step_source (step : Whole.Step cfg ch q e q')
    (up : .upward (.transport protocol d) ∈ (Whole.whole H ch).up e) (other : protocol ≠ 17) :
    FromOutside d := by
  have whole {p link timestamps} (took : Recv4 cfg p link (.transport protocol d) timestamps) :
      FromOutside d := by
    obtain ⟨⟨_, _, ⟨_, valid, _⟩, _⟩, _, _, _, _, _, _, _, rfl⟩ := took
    simp only [validSource4InProfile, validSource4, Bool.and_eq_true, Bool.not_eq_true'] at valid
    refine ⟨fun _ => valid.1.2, fun six => ?_⟩
    simp only [received4, source4, slice, List.length_take] at six
    omega
  have six {p group} (took : Recv6 cfg p group (.transport protocol d)) : FromOutside d := by
    obtain ⟨_, ⟨⟨long, _⟩, ⟨_, _, group, loop, _⟩, _⟩, _, _, _, _, _, _, _, _, rfl⟩ := took
    refine ⟨fun four => ?_, fun _ => ⟨loop, group⟩⟩
    simp only [received6, source6, slice, List.length_take, List.length_drop] at four
    omega
  cases e with
  | recv4 _ _ out =>
    cases out <;> obtain _ | ⟨_, ⟨⟩⟩ := up
    obtain ⟨⟨_, took | ⟨_, udp, _⟩, _⟩ | ⟨_, none_⟩, _⟩ := step
    · exact whole took
    · exact (other udp).elim
    · cases none_
  | completeReasm4 _ _ _ out =>
    cases out <;> obtain _ | ⟨_, ⟨⟩⟩ := up
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, took, _⟩ := step
    exact whole took
  | recv6 _ _ out =>
    cases out <;> obtain _ | ⟨_, ⟨⟩⟩ := up
    obtain ⟨⟨took, _⟩ | ⟨_, none_, _⟩, _⟩ := step
    · exact six took
    · cases none_
  | completeReasm6 _ _ _ out =>
    cases out <;> obtain _ | ⟨_, ⟨⟩⟩ := up
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, took, _⟩ := step
    exact six took
  | icmp4 _ _ _ out =>
    cases out <;> obtain _ | ⟨_, ⟨⟩⟩ := up
    exact step.2.2.1.elim
  | completeReasmIcmp4 _ _ _ _ out =>
    cases out <;> obtain _ | ⟨_, ⟨⟩⟩ := up
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, took, _⟩ := step
    exact took.elim
  | icmp6 _ _ _ out act =>
    cases out <;> obtain _ | ⟨_, ⟨⟩⟩ := up
    cases act <;> first | exact step.1.elim | cases step.1
  | completeReasmIcmp6 _ _ _ _ out act =>
    cases out <;> obtain _ | ⟨_, ⟨⟩⟩ := up
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, took, _⟩ := step
    cases act <;> first | exact took.elim | cases took
  | send4 _ _ _ _ _ result | send6 _ _ _ result => cases result <;> obtain _ | ⟨_, ⟨⟩⟩ := up
  | setReassemblyTimeout _ ok => cases ok <;> obtain _ | ⟨_, ⟨⟩⟩ := up
  | _ => obtain _ | ⟨_, ⟨⟩⟩ := up

private theorem hostStep_source (step : Whole.HostStep host ch q e q')
    (up : .upward (.transport protocol d) ∈ (Whole.whole H ch).up e) (other : protocol ≠ 17) :
    FromOutside d := by
  by_cases anew : e.Reconfig
  · cases e <;> first | exact anew.elim | cases up
  · exact step_source ((Whole.hostStep_iff anew).1 step) up other

private theorem takenStep_source (step : TakenStep wide cfg ch q e q')
    (up : .upward (.transport protocol d) ∈ (Whole.whole H ch).up e) (other : protocol ≠ 17) :
    FromOutside d := by
  cases plain : sendsError6 e with
  | false => exact step_source (takenStep_plain plain step) up other
  | true => cases e <;> cases plain <;> cases up

end Host

variable {c₀ : fictionet_layer_ip.Config} {st st' : IpEvolvedState} {protocol : Nat} {d : Received}

private theorem ipNativeRoutedStep_source {e : IpNativeRoutedEv} (step : IpNativeRoutedStep c₀ st e st')
    (up : .upward (.transport protocol d) ∈ ipNativeRoutedUp c₀ e) (other : protocol ≠ 17) :
    FromOutside d := by
  cases e with
  | evolved e =>
    replace step := step.1
    cases e with
    | normal =>
      obtain ⟨⟨_, _, ⟨⟨_, step, rfl⟩, -⟩, rfl⟩, -⟩ := step
      exact hostStep_source step up other
    | routed =>
      obtain ⟨_, _, _, _, _, _, ⟨⟨_, step, rfl⟩, -⟩, rfl⟩ := step
      exact step_source step up other
    | taken =>
      obtain ⟨_, _, _, _, _, _, _, ⟨⟨_, step, rfl⟩, -⟩, rfl⟩ := step
      exact takenStep_source step up other
    | routedWrap4 => obtain ⟨_, _, _, _, _, _, _, rfl, -⟩ := step; cases up
    | routedWrap6 => obtain ⟨_, _, _, _, rfl, -⟩ := step; cases up
    | setting change =>
      cases change with
      | timeout _ ok => cases ok <;> obtain _ | ⟨_, ⟨⟩⟩ := up
      | _ => cases up
    | _ => cases up
  | _ => cases up

/-- In every run, a datagram that IP hands to a transport other than UDP came from outside. -/
theorem ipNativeRoutedRuns_source {e4₀ : List fictionet_layer_ip.Cidr4} {g4 : List Aeneas.Std.U32}
    {g6 : List Aeneas.Std.U128} {six₀ : StartSix} {log : List IpNativeRoutedEv}
    (runs : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log st)
    (up : .upward (.transport protocol d) ∈ log.flatMap (ipNativeRoutedUp c₀)) (other : protocol ≠ 17) :
    FromOutside d := by
  induction runs with
  | nil => cases up
  | snoc _ step ih =>
    rw [List.flatMap_append, List.flatMap_singleton] at up
    exact (List.mem_append.mp up).elim ih (ipNativeRoutedStep_source step · other)

end IpLayerTop
