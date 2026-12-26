import LinkLayer.Effect.Discovery.Apply6
import LinkLayer.Effect.MarkFree.Base
import LinkLayer.Effect.MarkFree.ClaimOf
import LinkLayer.Effect.MarkFree.FailResolution6
import LinkLayer.Effect.MarkFree.FinishApply6
import LinkLayer.Effect.MarkFree.Forget6
import LinkLayer.Effect.MarkFree.GiveUpPlace
import LinkLayer.Effect.MarkFree.NoteNsEvicted
import LinkLayer.Effect.Discovery.RemoveRouter

/-! # `discovery.Link.apply6` reads no deferral mark

See `MarkFree/Base.lean`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkMarkFree

/-- `discovery.Link.apply6` with the deferral mark cleared on what it returns. -/
def apply6N {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (now : U64) (address : U128) (after1 : Option nd.Entry) (actions : nd.Actions) (confirmed : discovery.Confirmed) : Result (Link M A N O N6 R6 D6 Ow OU) :=
  discovery.Link.apply6 mem self now address after1 actions confirmed >>= fun r => ok (withMark .Never r)

/-- `discovery.Link.apply6` is mark-free. -/
theorem apply6_mark {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f1 : Usize) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f26 : When) (f27 : When) (d : When) (now : U64) (address : U128) (after1 : Option nd.Entry) (actions : nd.Actions) (confirmed : discovery.Confirmed) :
    discovery.Link.apply6 mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 d f26 f27) now address after1 actions confirmed = (apply6N mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 .Never f26 f27) now address after1 actions confirmed >>= fun r => ok (withMark d r)) := by
  unfold apply6N
  obtain ⟨routers, solicit, queued⟩ := actions
  cases after1 <;> cases routers <;> mark_free_lite [Bool.false_eq_true, claimOf_mark, failResolution6_mark, finishApply6_mark, forget6_mark, giveUpPlace_mark, noteNsEvicted_mark, removeRouter_mark, LinkEffect.resolution_for_eq, discovery.Link.apply6]

end LinkMarkFree
