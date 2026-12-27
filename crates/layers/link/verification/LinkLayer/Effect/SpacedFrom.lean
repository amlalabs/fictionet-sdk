import LinkLayer.Effect.WhenReadyAt
import LinkLayer.Effect.Constants

/-! # `spaced_from`, the one place proofs read it

`spaced_from w` answers the time the next ARP request may go after one at
`w`: a second later (RFC 1122 section 2.3.2.1). `spaced_from_eq` and
`spaced_from_spec` state it; this is the only file that unfolds it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkLayerArp

open LinkLayerState

theorem spaced_from_eq (w : When) : spaced_from w = ok (whenReadyAt w RETRY_MS) := by
  unfold spaced_from
  exact when_ready_at_eq w RETRY_MS

theorem spaced_from_spec (w : When) :
    ∃ r, spaced_from w = ok r ∧ r.val = whenReady w 1000 := by
  unfold spaced_from
  obtain ⟨r, hr, hrv⟩ := when_ready_at_spec w RETRY_MS
  have h1000 : RETRY_MS.val = 1000 := by simp [LinkEffect.retry_ms_eq]
  exact ⟨r, hr, by cases w <;> simp [whenReady, h1000] at hrv ⊢ <;> exact hrv⟩

end LinkLayerArp
