import LinkLayer.Lemmas.Nd.Core.Lengths

/-! # `silentAt_step_preserves_not_overdue`: a step's missed-deadline flag stays false -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerTop

/-- With no deadline missed and nothing overdue at `t`, the flag a step records is `false`. -/
theorem silentAt_step_preserves_not_overdue_missed {c : _root_.Link.Calls.Config} {t : Nat} {n : _root_.Link.Calls.NdState}
    (hnm : n.missedDeadline = false) (hnod : ¬ Late c n t) :
    ∀ m, _root_.Link.Calls.missedAt c n t m → m = false := by
  intro m hm
  cases hm_v : m with
  | false => rfl
  | true =>
    exfalso; rcases hm.mp hm_v with h1 | h2
    · rw [hnm] at h1; cases h1
    · exact hnod (.of_overdue h2)

end LinkLayerTop
