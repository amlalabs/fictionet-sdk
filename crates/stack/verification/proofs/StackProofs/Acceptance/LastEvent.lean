import StackProofs.Acceptance.ControlOwed

/-! # The last event of a record of IP -/

open IpLayerTop

set_option autoImplicit false

namespace StackAccept

variable {c₀ : fictionet_layer_ip.Config} {start : IpEvolvedState → Prop} {log : List IpNativeRoutedEv} {st : IpEvolvedState}
  {e : IpNativeRoutedEv}

/-- The last event of a run is a step of the rules, and one the text allows, at the state before it. -/
theorem last_event (run : ControlRun c₀ start (log ++ [e]) st) :
    ∃ before, ControlRun c₀ start log before ∧ IpNativeRoutedStep c₀ before e st ∧ Arrived c₀ before e ∧
      Explained c₀ (errors4 log) before e := by
  generalize is : log ++ [e] = whole at run
  cases run with
  | nil => exact absurd is (by simp)
  | next run step explained _ arrived =>
    obtain ⟨rfl, h⟩ := List.append_inj' is rfl
    cases h
    exact ⟨_, run, step, arrived, explained⟩

end StackAccept
