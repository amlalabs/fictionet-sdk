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

/-- The rows `place_for` calls unused or free are the ones `Free` names. -/
theorem free_iff : Unused n t ↔ Free n t := by
  have zero : n.until = 0#u64 ↔ n.until.val = 0 :=
    ⟨fun eq => by rw [eq]; rfl, fun eq => UScalar.eq_of_val_eq (by rw [eq]; rfl)⟩
  have second : RETRY_MS.val = 1000 := by simp [LinkEffect.retry_ms_eq]
  unfold Unused ArpSlotReusable Free Spaced
  rw [zero, second]
  cases n.kept <;> cases n.asked <;> simp <;> omega

end LinkLearn
