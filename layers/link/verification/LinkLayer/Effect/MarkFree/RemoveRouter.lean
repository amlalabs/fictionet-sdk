import LinkLayer.Effect.MarkFree.Base
import LinkLayer.Effect.MarkFree.QueueUp

/-! # `discovery.Link.remove_router` reads no deferral mark

See `MarkFree/Base.lean`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkMarkFree

/-- Router changes preserve the deferral mark, including when they queue
new parameters for the upper layer. -/
theorem routers_changed_mark {M A N O N6 R6 D6 Ow OU : Type}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU)
    (d : When) (count : U64) :
    discovery.Link.routers_changed mem (withMark d self) count =
      (discovery.Link.routers_changed mem (withMark .Never self) count >>= fun r => ok (withMark d r)) := by
  cases self
  mark_free [discovery.Link.routers_changed, discovery.Link.owe_parameters,
    discovery.Link.parameters, Link.owe_up, queueUp_mark]

/-- `discovery.Link.remove_router` with the deferral mark cleared on what it returns. -/
def removeRouterN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (router : U128) : Result (Link M A N O N6 R6 D6 Ow OU) :=
  discovery.Link.remove_router mem self router >>= fun r => ok (withMark .Never r)

/-- `discovery.Link.remove_router` is mark-free. -/
theorem removeRouter_mark {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f1 : Usize) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f26 : When) (f27 : When) (d : When) (router : U128) :
    discovery.Link.remove_router mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 d f26 f27) router = (removeRouterN mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 .Never f26 f27) router >>= fun r => ok (withMark d r)) := by
  unfold removeRouterN
  mark_free [discovery.Link.remove_router, discovery.Link.routers_changed,
    discovery.Link.owe_parameters, discovery.Link.parameters, Link.owe_up, queueUp_mark]

end LinkMarkFree
