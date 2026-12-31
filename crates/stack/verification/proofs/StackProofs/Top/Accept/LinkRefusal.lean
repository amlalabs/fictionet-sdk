import LinkLayer.Top.Form.Rule

/-! # A SEND that Link itself refuses, it refuses by its rule -/

open _root_.Link.Calls (SendRefusable)
open LinkLayerForm

set_option autoImplicit false

namespace StackAccept

variable {c : _root_.Link.Calls.Config} {own : _root_.Link.Calls.Ev} {hop : List UInt8}

/-- What Link itself refuses, by its rule. -/
theorem refusable {q q' : LinkConfigState} (step : LinkConfigStep c q (.normal own) q') {bytes : Nat}
    {why : StackBoundary.SendRefusal} (asked : .sendRequest hop bytes ∈ (linkConfigRfc c).above (.normal own))
    (told : .sendRefused why ∈ (linkConfigRfc c).up (.normal own))
    (device : ∀ why, .deviceRefused why ∉ (linkConfigRfc c).below (.normal own)) :
    SendRefusable (effectiveConfig c q) q.state hop bytes why ∧ q'.state = q.state := by
  cases own
  case station e => cases e <;> rcases asked with _ | ⟨_, ⟨⟩⟩
  all_goals rcases asked with _ | ⟨_, ⟨⟩⟩
  all_goals rcases told with _ | ⟨_, ⟨⟩⟩
  · exact step.1
  · exact (device _ (.head _)).elim

#print axioms refusable

end StackAccept
