import ReceiveBufferProofs
import LinkLayer.Effect.WhenReadyAt
import LinkLayer.Effect.SpacedFrom

/-! # `Link::ready_at`, the one place proofs read it

`ready_at` answers when an ARP request for the address of the place `at`
may go: a second after the last request for it (RFC 1122 section 2.3.2.1),
and not before the period counted from `unheld_since` ends.

`ready_at_effect` states a run as `ReadyAtRun`. It is the only proof that
unfolds `Link.ready_at`. `readyTime` is the time it answers. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

open LinkLayerState

variable {M A N O N6 R6 Ow : Type} (mem : memory.Memory M A N O N6 R6 Ow)

/-- When a request for the address of `n` may go: a second after the last
one, and not before `keep` after `unheld`. -/
def readyTime (n : Neighbour) (unheld : When) (keep : U64) : U64 :=
  if whenReadyAt unheld keep > whenReadyAt n.asked RETRY_MS then whenReadyAt unheld keep
  else whenReadyAt n.asked RETRY_MS

/-- The effect relation of `Link::ready_at`: the place's row read. -/
inductive ReadyAtRun (s : Link M A N O N6 R6 Ow) (at_ : Usize) : U64 → Prop
  | ready {rows : Slice Neighbour} {n : Neighbour}
      (asRef : mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours = ok rows)
      (read : Slice.index_usize rows at_ = ok n) :
      ReadyAtRun s at_ (readyTime n s.unheld_since s.keep_ms)

theorem ready_at_effect (s : Link M A N O N6 R6 Ow) (at_ : Usize) (r : U64) :
    Link.ready_at mem s at_ = ok r ↔ ReadyAtRun mem s at_ r := by
  constructor
  · intro h
    unfold Link.ready_at at h
    obtain ⟨rows, asRef, h⟩ := ReceiveBufferProofs.bind_ok_inv h
    obtain ⟨n, read, h⟩ := ReceiveBufferProofs.bind_ok_inv h
    rw [LinkLayerArp.spaced_from_eq, Std.bind_ok, when_ready_at_eq, Std.bind_ok] at h
    have value : r = readyTime n s.unheld_since s.keep_ms := by
      unfold readyTime
      by_cases later : whenReadyAt s.unheld_since s.keep_ms > whenReadyAt n.asked RETRY_MS
      · rw [ite_eq_left later] at h ⊢
        exact (Result.ok_injective h).symm
      · rw [ite_eq_right later] at h ⊢
        exact (Result.ok_injective h).symm
    rw [value]
    exact .ready asRef read
  · rintro (⟨asRef, read⟩)
    unfold Link.ready_at readyTime
    rw [asRef, Std.bind_ok, read, Std.bind_ok, LinkLayerArp.spaced_from_eq, Std.bind_ok,
      when_ready_at_eq, Std.bind_ok]
    split <;> rfl

theorem readyTime_val (n : Neighbour) (unheld : When) (keep : U64) :
    (readyTime n unheld keep).val = max (whenReady n.asked 1000) (whenReady unheld keep.val) := by
  have retry : RETRY_MS.val = 1000 := by simp [RETRY_MS]
  unfold readyTime
  have held := whenReadyAt_val unheld keep
  have asked := whenReadyAt_val n.asked RETRY_MS
  rw [retry] at asked
  split
  · rename_i later
    have : (whenReadyAt n.asked RETRY_MS).val < (whenReadyAt unheld keep).val := later
    omega
  · rename_i earlier
    have : ¬ (whenReadyAt n.asked RETRY_MS).val < (whenReadyAt unheld keep).val := earlier
    omega

end LinkEffect
