import LinkLayer.Effect.UnheldLive

/-! # `Link::unheld`, the one place proofs read it

`unheld` starts the period no ARP request goes in at `now` unless one
still runs, so a later pair the cache has no room for does not stretch it.

`unheld_eq` states it; this is the only file that unfolds it. `unheldFrom`
is the value it computes. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

open LinkLayerState

variable {M A N O N6 R6 Ow : Type} (mem : memory.Memory M A N O N6 R6 Ow)

/-- `unheld_since` after `unheld` at `now`: kept while the period it starts is
still running at `now`, else `now`. -/
def unheldFrom (w : When) (keep now : U64) : When :=
  match w with
  | .At u => if now.val < u.val + keep.val then .At u else .At now
  | .Never => .At now

theorem unheld_eq (s : Link M A N O N6 R6 Ow) (now : U64) :
    Link.unheld mem s now = ok { s with unheld_since := unheldFrom s.unheld_since s.keep_ms now } := by
  unfold Link.unheld
  rw [unheld_live_eq, Std.bind_ok]
  cases hu : s.unheld_since with
  | Never => simp [unheldLive, unheldFrom]
  | At u =>
    by_cases h : now.val < u.val + s.keep_ms.val
    · simp only [unheldLive, unheldFrom, h, decide_true, ↓reduceIte]
      cases s; simp_all
    · simp [unheldLive, unheldFrom, h]

end LinkEffect
