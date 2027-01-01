import LinkLayer.Effect.ReceiveLimit.EgressPull
import LinkLayer.Top.ReceiveLimit

/-! # A pull does not read the receive limit

With another limit set it hands up the same, and leaves what setting that limit after it makes. -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

theorem pull_any_receive_limit {s s' other : lm.State} {limit : Usize} {now : U64} {answer}
    (set : Link.set_receive_limit lm.mem s limit = ok other) (ran : lm.takes.pull s now = ok (answer, s')) :
    ∃ other', lm.takes.pull other now = ok (answer, other') ∧ Link.set_receive_limit lm.mem s' limit = ok other' := by
  cases Library.ok_inj ((LinkEffect.set_receive_limit_eq lm.mem s limit).symm.trans set)
  exact ⟨_, (LinkReceiveLimit.pull_kept lm.mem now ran).1 limit, LinkEffect.set_receive_limit_eq lm.mem s' limit⟩

#print axioms pull_any_receive_limit

end LinkLayerTop
