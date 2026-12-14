import LinkLayer.Effect.MarkFree.Base
import LinkLayer.Effect.MarkFree.Apply6

/-! # `discovery.Link.neighbour_timer` reads no deferral mark

See `MarkFree/Base.lean`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkMarkFree

/-- `discovery.Link.neighbour_timer` with the deferral mark cleared on what it returns. -/
def neighbourTimerN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (now : U64) (n : nd.Neighbour6) : Result (Link M A N O N6 R6 D6 Ow OU) :=
  discovery.Link.neighbour_timer mem self now n >>= fun r => ok (withMark .Never r)

/-- `discovery.Link.neighbour_timer` is mark-free. -/
theorem neighbourTimer_mark {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f1 : Usize) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f26 : When) (f27 : When) (d : When) (now : U64) (n : nd.Neighbour6) :
    discovery.Link.neighbour_timer mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 d f26 f27) now n = (neighbourTimerN mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 .Never f26 f27) now n >>= fun r => ok (withMark d r)) := by
  unfold neighbourTimerN
  mark_free [apply6_mark, discovery.Link.neighbour_timer]

end LinkMarkFree
