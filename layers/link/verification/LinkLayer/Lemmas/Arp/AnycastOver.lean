import LinkLayer.Effect.Constants
import LinkLayer.Effect.DeferredBefore
import LinkLayer.Effect.Discovery.ExpireAnycastOwed
import LinkLayer.Effect.Elapsed

/-! # When an owed anycast advertisement has waited too long -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

/-- The test answers yes for a frame at least 1,001 ms old, unless frames were deferred just before `now`. -/
theorem anycastOver_spec {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (now : U64) (s : Link M A N O N6 R6 D6 Ow OU) (out : ndwire.NdOut) :
    ∃ over : Bool, anycastOver mem now s (.Nd out) = ok over ∧
      (over = true ↔ ∃ t : U64, out.anycast_at = .At t ∧ t.val + 1001 ≤ now.val ∧ deferredBefore s now = false) := by
  have wait : nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64 = ok 1001#u64 := by
    rw [max_rtr_solicitation_delay_ms_eq]; rfl
  cases at_ : out.anycast_at with
  | Never => exact ⟨false, by simp only [anycastOver, at_], by simp⟩
  | At t =>
    have old : elapsed now t 1001#u64 = ok (decide (t.val + 1001 ≤ now.val)) := by
      simpa using LinkLayerState.elapsed_spec now t 1001#u64
    refine ⟨decide (t.val + 1001 ≤ now.val) && !deferredBefore s now, ?_, by simp⟩
    by_cases over : t.val + 1001 ≤ now.val
    · simp [anycastOver, at_, wait, old, over, deferred_before_eq]
    · simp [anycastOver, at_, wait, old, over]

theorem anycastOver_total {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (now : U64) (s : Link M A N O N6 R6 D6 Ow OU) (item : Owed) : ∃ over, anycastOver mem now s item = ok over := by
  cases item with
  | Arp _ => exact ⟨false, rfl⟩
  | Nd out => exact (anycastOver_spec mem now s out).imp fun _ h => h.1

end LinkEffect
