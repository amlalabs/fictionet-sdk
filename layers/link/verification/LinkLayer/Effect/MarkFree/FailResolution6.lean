import LinkLayer.Effect.MarkFree.Base
import LinkLayer.Effect.MarkFree.UpCapacity
import LinkLayer.Effect.MarkFree.QueueUp
import LinkLayer.Effect.MarkFree.DropOwedNaTo
import LinkLayer.Effect.MarkFree.Schedule
import LinkLayer.Effect.MarkFree.PassRouter

/-! # `discovery.Link.fail_resolution6` reads no deferral mark

See `MarkFree/Base.lean`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkMarkFree

/-- `discovery.Link.fail_resolution6` with the deferral mark cleared on what it returns. -/
def failResolution6N {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (now : U64) (address : U128) : Result (Link M A N O N6 R6 D6 Ow OU) :=
  discovery.Link.fail_resolution6 mem self now address >>= fun r => ok (withMark .Never r)

/-- `discovery.Link.fail_resolution6` is mark-free. -/
theorem failResolution6_mark {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f1 : Usize) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f26 : When) (f27 : When) (d : When) (now : U64) (address : U128) :
    discovery.Link.fail_resolution6 mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 d f26 f27) now address = (failResolution6N mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 .Never f26 f27) now address >>= fun r => ok (withMark d r)) := by
  unfold failResolution6N
  mark_free [upCapacity_mark, queueUp_mark, dropOwedNaTo_mark, schedule_mark, passRouter_mark,
    discovery.Link.fail_resolution6]

end LinkMarkFree
