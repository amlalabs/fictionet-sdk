import FictionetLayerLink

/-! # `Link::deferred_now`, the one place proofs read it

Whether the layer below deferred a frame at the link's time: the mark is
`At t` with `t` the link's clock. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

/-- Whether a deferral mark is at the link's time. -/
def deferredAt (deferred : When) (now : U64) : Bool :=
  match deferred with
  | .Never => false
  | .At t => decide (t = now)

theorem deferredAt_true {d : When} {now : U64} :
    deferredAt d now = true ↔ d = .At now := by
  cases d with
  | Never => simp [deferredAt]
  | At t => simp [deferredAt]

/-- Pure effect equation of `Link::deferred_now`. -/
theorem deferred_now_eq
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (s : Link M A N O N6 R6 D6 Ow OU) :
    Link.deferred_now mem s = ok (deferredAt s.deferred s.now) := by
  unfold Link.deferred_now deferredAt
  cases s.deferred <;> rfl

end LinkEffect
