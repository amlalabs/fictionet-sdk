import StackProofs.Acceptance.ControlOwed

/-! # The rules of IP and the loss of a message

`HostStep.without_loss`: but for the event of a loss (`Whole.Ev.refused`), the rules of a host whose memory may grow are those of a
host whose memory may not. `IpNativeRoutedStep.loses`: a message is lost by the rule of a loss (`Whole.Loses`) alone. -/

open Aeneas Aeneas.Std
open fictionet_layer_ip IpLayerHost IpLayerTop
open FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackAccept

theorem HostStep.without_loss {H : Hosts} {ch : Choices} {q q' : State} {ev : Whole.Ev} (other : ∀ lost no, ev ≠ .refused lost no) :
    HostStep H ch q ev q' ↔ HostStep { H with grows₀ := False } ch q ev q' := by
  cases ev with
  | refused lost no => exact absurd rfl (other lost no)
  | _ => exact Iff.rfl

theorem IpNativeRoutedStep.loses {c₀ : Config} {st st' : IpEvolvedState} {e : IpNativeRoutedEv} {message : Lost}
    {no : Machines.Storage.Refusal} (step : IpNativeRoutedStep c₀ st e st') (lost : wholeEvent e = some (.refused message no)) :
    ∃ cfg q', Loses cfg ipChoices { st.q with sent4 := [] } no message q' := by
  cases e with
  | inHost _ ev _ =>
    obtain rfl : ev = _ := Option.some.inj lost
    obtain ⟨_, _, _, _, _, _, _, ⟨rfl, -⟩, ⟨_, one, _⟩, _⟩ := step
    exact ⟨_, _, one⟩
  | evolved ev =>
    have step := step.1
    cases ev with
    | normal ev =>
      obtain rfl : ev = _ := Option.some.inj lost
      obtain ⟨⟨_, _, ⟨_, one, _⟩, _⟩, _⟩ := step
      exact ⟨_, _, one.2⟩
    | routed ev =>
      obtain rfl : ev = _ := Option.some.inj lost
      obtain ⟨_, _, _, _, _, _, ⟨_, one, _⟩, _⟩ := step
      exact one.elim
    | taken ev =>
      obtain rfl : ev = _ := Option.some.inj lost
      obtain ⟨_, _, _, _, _, _, _, ⟨_, one, _⟩, _⟩ := step
      exact ⟨_, _, one⟩
    | routedWrap4 ev =>
      obtain rfl : ev = _ := Option.some.inj lost
      obtain ⟨_, _, _, _, _, _, _, other, _⟩ := step
      cases other
    | routedWrap6 ev =>
      obtain rfl : ev = _ := Option.some.inj lost
      obtain ⟨_, _, _, _, other, _⟩ := step
      cases other
    | configuredReconfig6 ev =>
      obtain rfl : ev = _ := Option.some.inj lost
      obtain ⟨_, _, _, _, ⟨_, other, _⟩ | ⟨_, other, _⟩⟩ := step <;> cases other
    | _ => cases lost
  | _ => cases lost

end StackAccept
