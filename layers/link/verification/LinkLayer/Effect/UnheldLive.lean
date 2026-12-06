import FictionetLayerLink
import LinkLayer.Effect.WhenElapsed

/-! # `Link::unheld_live`, the one place proofs read it

`unheld_live` answers whether the period no ARP request goes in, counted
from `unheld_since`, still runs at `now`: `keep_ms` after it.

`unheld_live_eq` states it; this is the only file that unfolds it.
`unheldLive` is the value it computes. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

open LinkLayerState

variable {M A N O N6 R6 Ow : Type} (mem : memory.Memory M A N O N6 R6 Ow)

/-- Whether the period counted from `w` still runs at `now`. -/
def unheldLive (w : When) (keep now : U64) : Bool :=
  match w with
  | .Never => false
  | .At u => decide (now.val < u.val + keep.val)

theorem unheld_live_eq (s : Link M A N O N6 R6 Ow) (now : U64) :
    Link.unheld_live mem s now = ok (unheldLive s.unheld_since s.keep_ms now) := by
  unfold Link.unheld_live
  rw [when_elapsed_spec, Std.bind_ok]
  cases s.unheld_since with
  | Never => rfl
  | At u =>
    simp only [unheldLive, ok.injEq]
    by_cases h : u.val + s.keep_ms.val ≤ now.val
    · simp [h, show ¬ (now.val < u.val + s.keep_ms.val) by omega]
    · simp [h, show now.val < u.val + s.keep_ms.val by omega]

end LinkEffect
