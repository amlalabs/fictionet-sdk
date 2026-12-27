import LinkLayer.Effect.WhenElapsed
import LinkLayer.Effect.Constants

/-! # `spaced`, the one place proofs read it

`spaced w now` answers whether an ARP request may go at `now` after one at
`w`: a second has passed since it, or none went (RFC 1122 section
2.3.2.1). `spaced_spec` states it; this is the only file that unfolds it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkLayerArp

open LinkLayerState

theorem spaced_spec (w : When) (now : U64) :
    spaced w now = ok (match w with | .Never => true | .At t => decide (t.val + 1000 ≤ now.val)) := by
  unfold spaced
  rw [when_elapsed_spec]
  have h1000 : RETRY_MS.val = 1000 := by simp [LinkEffect.retry_ms_eq]
  cases w <;> simp [h1000]

end LinkLayerArp

namespace LinkEffect

/-- Whether a request may go at `now` after one at `w`: a second has passed
since it, or none went. -/
def spacedNow (w : When) (now : U64) : Bool :=
  match w with
  | .Never => true
  | .At t => decide (t.val + 1000 ≤ now.val)

theorem spaced_eq (w : When) (now : U64) : spaced w now = ok (spacedNow w now) :=
  LinkLayerArp.spaced_spec w now

theorem spacedNow_iff (w : When) (now : U64) :
    spacedNow w now = true ↔ (match w with | .Never => True | .At t => t.val + 1000 ≤ now.val) := by
  cases w <;> simp [spacedNow]

end LinkEffect
