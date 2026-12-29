import LinkLayer.Lemmas.Deferred.Settle
import LinkLayer.Effect.Deferred
import LinkLayer.Effect.Prepare

/-! # The deferral mark at a call's clock

`heldAt now s`: the layer below answered "later" at the clock a call at
`now` moves the link to. `prepare` offers nothing then; so a `prepare` that
offers a frame finds no mark (`prepare_some_unheld`), and the `deferred`
that answers it leaves one (`deferred_held`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkNoHangs

variable {lm : _root_.Link.Calls.LinkMemory}

/-- The layer below answered "later" at the clock a call at `now` moves the
link to. -/
def heldAt (now : U64) (s : lm.State) : Bool :=
  LinkEffect.deferredAt s.deferred (LinkEffect.advancedNow s.now now)

/-- The clock a call moves the link to stays there for a second call at the
same time. -/
theorem advancedNow_twice (t now : U64) :
    LinkEffect.advancedNow (LinkEffect.advancedNow t now) now = LinkEffect.advancedNow t now := by
  apply UScalar.eq_of_val_eq
  rw [LinkEffect.advancedNow_val, LinkEffect.advancedNow_val]
  omega

/-- A `prepare` that offers a frame finds no deferral mark at the call's clock. -/
theorem prepare_some_unheld {c : _root_.Link.Calls.Config} {s s' : lm.State}
    {q : _root_.Link.Calls.State} {now : U64}
    {hd : fictionet_core.layer.Header fictionet_interface_frames.Device}
    (inv : StateInv c s q) (h : lm.layer.prepare s now = ok (some hd, s')) :
    heldAt now s = false := by
  have run := (LinkEffect.prepare_effect lm.mem s now (some hd) s').mp h
  have read : ∀ {s1 s2 s3 : lm.State}, LinkEffect.PrepareSettle lm.mem s now s1 s2 s3 →
      LinkEffect.deferredAt s3.deferred s3.now = false → heldAt now s = false := by
    intro s1 s2 s3 settle hdef
    have k := LinkLayerDeferred.settle_keeps inv settle
    have a := settle.advance
    rw [LinkEffect.advance_eq, ok.injEq] at a
    have e : s3.now = LinkEffect.advancedNow s.now now := by rw [k.now_eq, ← a]; rfl
    unfold heldAt
    rw [← k.deferred_eq, ← e]
    exact hdef
  cases run with
  | owed settle hdef => exact read settle hdef
  | nd settle hdef => exact read settle hdef
  | due settle hdef => exact read settle hdef
  | idle settle hdef => exact read settle hdef

/-- `deferred` leaves the deferral mark at the call's clock. -/
theorem deferred_held {s s' : lm.State} {now : U64}
    (h : lm.layer.deferred s now = ok s') : heldAt now s' = true := by
  have e := LinkEffect.deferred_eq lm.mem s now
  change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred lm.mem s now = _ at e
  have h' : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred lm.mem s now = ok s' := h
  rw [h', ok.injEq] at e
  subst e
  unfold heldAt LinkEffect.markDeferred LinkEffect.advancedLink
  simp only [advancedNow_twice, LinkEffect.deferredAt, decide_true]

#print axioms prepare_some_unheld
#print axioms deferred_held

end LinkNoHangs
