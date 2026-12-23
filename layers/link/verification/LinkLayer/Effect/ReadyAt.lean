import Library
import LinkLayer.Effect.WhenReadyAt
import LinkLayer.Effect.SpacedFrom
import LinkLayer.Effect.Constants

/-! # `Link::ready_at`, the one place proofs read it

`ready_at` answers when an ARP request for the address of the place `at`
may go: a second after the last request for it (RFC 1122 section 2.3.2.1).

`ready_at_effect` states a run as `ReadyAtRun`. It is the only proof that
unfolds `Link.ready_at`. `readyTime` is the time it answers. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

open LinkLayerState

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- When a request for the address of `n` may go: a second after the last
one. -/
noncomputable def readyTime (n : Neighbour) : U64 := whenReadyAt n.asked RETRY_MS

/-- The effect relation of `Link::ready_at`: the place's row read. -/
inductive ReadyAtRun (s : Link M A N O N6 R6 D6 Ow OU) (at_ : Usize) : U64 → Prop
  | ready {rows : Slice Neighbour} {n : Neighbour}
      (asRef : mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours = ok rows)
      (read : Slice.index_usize rows at_ = ok n) :
      ReadyAtRun s at_ (readyTime n)

theorem ready_at_effect (s : Link M A N O N6 R6 D6 Ow OU) (at_ : Usize) (r : U64) :
    Link.ready_at mem s at_ = ok r ↔ ReadyAtRun mem s at_ r := by
  constructor
  · intro h
    unfold Link.ready_at at h
    obtain ⟨rows, asRef, h⟩ := Library.bind_ok_inv h
    obtain ⟨n, read, h⟩ := Library.bind_ok_inv h
    rw [LinkLayerArp.spaced_from_eq] at h
    cases Result.ok_injective h
    exact .ready asRef read
  · rintro (⟨asRef, read⟩)
    unfold Link.ready_at readyTime
    rw [asRef, Std.bind_ok, read, Std.bind_ok, LinkLayerArp.spaced_from_eq]

theorem readyTime_val (n : Neighbour) : (readyTime n).val = whenReady n.asked 1000 := by
  have retry : RETRY_MS.val = 1000 := by simp [LinkEffect.retry_ms_eq]
  unfold readyTime
  rw [whenReadyAt_val, retry]

end LinkEffect
