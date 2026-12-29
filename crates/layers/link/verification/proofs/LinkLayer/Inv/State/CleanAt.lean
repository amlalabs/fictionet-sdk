import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Late
import LinkLayer.Inv.State.Ring

/-! # A link with no deadline missed, inside a call and at its boundaries -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

/-- No deadline missed, nothing `late`, and every owed advertisement still matches its rule. -/
private def CleanWith (c : _root_.Link.Calls.Config) (s : lm.State)
    (q : _root_.Link.Calls.State) (late : Prop) : Prop :=
  q.nd.missedDeadline = false ∧
  ¬ late ∧
  ∃ live, q.nd.owedNa.Perm live ∧
    List.Forall₂ (NdNaRel c q s.address)
      (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) live

/-- The state inside a call, with waiting solicitations included in the lateness check. -/
def CleanAt (c : _root_.Link.Calls.Config) (s : lm.State) (q : _root_.Link.Calls.State)
    (t : Nat) : Prop :=
  CleanWith c s q (Late c q.nd t)

/-- The state at a call boundary, where only work that is overdue is counted. -/
def SettledAt (c : _root_.Link.Calls.Config) (s : lm.State) (q : _root_.Link.Calls.State)
    (t : Nat) : Prop :=
  CleanWith c s q (q.nd.Overdue c t)

theorem CleanAt.settled {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} {t : Nat} (clean : CleanAt c s q t) : SettledAt c s q t :=
  ⟨clean.1, fun overdue => clean.2.1 (.of_overdue overdue), clean.2.2⟩

end LinkLayerTop
