import TcpLayer.Effect.Tcp.OwedWithin
import TcpWork.Loops.BringToFrontLoop

/-! # Work of `bring_to_front`

One round for each reply before the chosen one. A run that answers chose one within the ring's places
(`TcpEffect.bring_to_front_within`). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem bring_to_front.work (places : Slice Owed) (start nth : Std.Usize) :
    Bounded (bring_to_front places start nth) (1 + 6 * places.length) := by
  unfold Counted.Bounded
  intro brought cost run
  have within := TcpEffect.bring_to_front_within ((bring_to_front.erase places start nth _).mpr ⟨_, run⟩)
  have rounds : cost ≤ 1 + 3 * nth.val := Bounded.run_le
    (by unfold bring_to_front; have := bring_to_front_loop_rounds_le; bound_done) run
  omega

end fictionet_layer_tcp.Counted
