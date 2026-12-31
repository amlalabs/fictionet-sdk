import IpLayer.Top.Runs.Routed

/-! # The log decides which reports are due

A group call that answers true puts its report last, and each report that leaves, or is given up, is the first. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {c₀ : Config}

/-- The reports due after an event, from those due before it. -/
def dueAfter (due : List MulticastCall) : IpNativeRoutedEv → List MulticastCall
  | .evolved (.setting (.group change)) => if change.answer = true then change.call.reportedLast due else due
  | .evolved (.groupOut ..) | .evolved (.groupOutUnsent ..) => due.tail
  | _ => due

theorem IpNativeRoutedStep.due {st st' : IpEvolvedState} {ev : IpNativeRoutedEv} (step : IpNativeRoutedStep c₀ st ev st') :
    st'.due = dueAfter st.due ev := by
  cases ev with
  | inHost => obtain ⟨_, _, _, rfl⟩ := step.inside; rfl
  | orderedExpire4 => obtain ⟨_, _, _, _, _, _, rfl⟩ := step; rfl
  | routedRedirect4 _ k =>
    cases k with
    | none => obtain ⟨-, -, -, -, -, -, -, -, -, -, rfl⟩ := step; rfl
    | some => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := step; rfl
  | evolved ev =>
    obtain ⟨step, -⟩ := step
    cases ev with
    | normal => obtain ⟨⟨-, _, -, rfl⟩, -⟩ := step; rfl
    | routed => obtain ⟨-, -, -, -, -, _, -, rfl⟩ := step; rfl
    | taken => obtain ⟨-, -, -, -, -, -, _, -, rfl⟩ := step; rfl
    | routedWrap4 => obtain ⟨_, _, _, _, _, _, _, rfl, -, -, -, -, ⟨_, ⟨_, -, rfl⟩, rfl⟩, rfl⟩ := step; rfl
    | routedWrap6 => obtain ⟨_, _, _, _, rfl, -, -, -, ⟨_, -, rfl⟩, rfl⟩ := step; rfl
    | commit => obtain ⟨-, rfl⟩ := step; rfl
    | setting ev =>
      cases ev with
      | anyIp | group => obtain ⟨-, rfl⟩ := step; rfl
      | timeout => obtain ⟨_, -, rfl⟩ := step; rfl
    | configuredOut => obtain ⟨_, _, _, _, _, _, rfl⟩ := step; rfl
    | configuredOutUnsent => obtain ⟨_, _, _, _, rfl⟩ := step; rfl
    | groupOut => obtain ⟨_, ⟨due, -⟩, -, rfl⟩ := step; exact (congrArg List.tail due).symm
    | groupOutUnsent => obtain ⟨_, ⟨due, -⟩, rfl⟩ := step; exact (congrArg List.tail due).symm
    | configuredExpire4 => obtain ⟨_, _, _, _, _, _, rfl⟩ := step; rfl
    | configuredReconfig6 => obtain ⟨-, _, _, _, ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩⟩ := step <;> rfl

end IpLayerTop
