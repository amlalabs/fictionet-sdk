import LinkLayer.Effect.MarkFree.Base
import LinkLayer.Effect.MarkFree.Schedule
import LinkLayer.Effect.MarkFree.NsReadyAt
import LinkLayer.Effect.Discovery.ResolveOwedNa

/-! # `discovery.Link.finish_apply6` reads no deferral mark

See `MarkFree/Base.lean`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkMarkFree

/-- `discovery.Link.finish_apply6` with the deferral mark cleared on what it returns. -/
def finishApply6N {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (now : U64) («at» : Usize) (place : nd.Neighbour6) : Result (Link M A N O N6 R6 D6 Ow OU) :=
  discovery.Link.finish_apply6 mem self now «at» place >>= fun r => ok (withMark .Never r)

/-- `discovery.Link.finish_apply6` is mark-free. -/
theorem finishApply6_mark {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f1 : Usize) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f26 : When) (f27 : When) (d : When) (now : U64) («at» : Usize) (place : nd.Neighbour6) :
    discovery.Link.finish_apply6 mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 d f26 f27) now «at» place = (finishApply6N mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 .Never f26 f27) now «at» place >>= fun r => ok (withMark d r)) := by
  unfold finishApply6N
  mark_free [schedule_mark, nsReadyAt_mark, resolveOwedNa_mark, discovery.Link.finish_apply6]

end LinkMarkFree
