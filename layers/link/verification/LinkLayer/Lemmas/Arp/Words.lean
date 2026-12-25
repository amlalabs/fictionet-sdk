import LinkLayer.Effect.Spaced
import LinkLayer.Lemmas.Arp.Teach
import LinkLayer.Top.Learned

/-! # The words of `LinkLearn` and the tests of the code agree -/

open Aeneas Aeneas.Std
open fictionet_layer_link
open LinkLayerState LinkLayerArp LinkEffect

set_option autoImplicit false

namespace LinkLearn

variable {t : U64} {n : Neighbour}

theorem waiting_iff : isPending n.kept ↔ Waiting n := by
  unfold Waiting
  cases n.kept <;> simp

theorem spaced_iff : spacedNow n.asked t = true ↔ Spaced n t := by
  unfold spacedNow Spaced
  cases n.asked <;> simp

/-- The rows whose place `place_for` calls free are the ones `Free` names. -/
theorem free_iff : ArpSlotReusable n t ↔ Free n t := by
  have second : RETRY_MS.val = 1000 := by simp [LinkEffect.retry_ms_eq]
  unfold ArpSlotReusable Free Spaced
  rw [second]
  cases n.asked <;> simp <;> grind

end LinkLearn
