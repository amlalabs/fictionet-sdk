import IpLayer.Top.Runs.Due
import StackProofs.Acceptance.ControlOwed

/-! # The reports due after a record of IP -/

open IpLayerTop

set_option autoImplicit false

namespace StackAccept

/-- The record decides which reports are due. -/
theorem ControlRun.due {c₀ : fictionet_layer_ip.Config} {e4₀ g4 g6 six₀ ctor}
    {log : List IpNativeRoutedEv} {st : IpEvolvedState}
    (run : ControlRun c₀ (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) log st) : st.due = log.foldl dueAfter [] := by
  induction run with
  | nil made => exact made.1.2.2.2.2.1
  | next _ step _ _ _ before => rw [step.due, before, List.foldl_append]; rfl

end StackAccept
