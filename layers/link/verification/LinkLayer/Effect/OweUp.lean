import LinkLayer.Effect.QueueUp

/-! # `Link::owe_up`, the one place proofs read it

`Link::owe_up` queues a notice the program asked for: as `queue_up`, up to
the link's own limit `upward_notices`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type _} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- `owe_up` answers and leaves what `QueueUp` says at the limit `upward_notices`. -/
theorem owe_up_effect (s : Link M A N O N6 R6 D6 Ow OU) (item : OwedUp) (b : Bool)
    (s' : Link M A N O N6 R6 D6 Ow OU) :
    Link.owe_up mem s item = ok (b, s') ↔ QueueUp mem s item s.upward_notices b s' := by
  unfold Link.owe_up
  exact queue_up_effect mem s item s.upward_notices b s'

/-- `owe_up` runs as `queue_up` at the link's own limit. -/
theorem owe_up_run {s s' : Link M A N O N6 R6 D6 Ow OU} {item : OwedUp} {b : Bool} :
    Link.owe_up mem s item = ok (b, s') ↔
      Link.queue_up mem s item s.upward_notices = ok (b, s') :=
  (owe_up_effect mem s item b s').trans (queue_up_effect mem s item s.upward_notices b s').symm

end LinkEffect

namespace LinkMarkFree

/-- `Link.owe_up` with the deferral mark cleared on what it returns. -/
def oweUpN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (item : OwedUp) : Result (Bool × Link M A N O N6 R6 D6 Ow OU) :=
  Link.owe_up mem self item >>= fun r => ok (markSnd .Never r)

/-- `Link.owe_up` is mark-free. -/
theorem oweUp_mark {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f1 : Usize) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f26 : When) (f27 : When) (d : When) (item : OwedUp) :
    Link.owe_up mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 d f26 f27) item = (oweUpN mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 .Never f26 f27) item >>= fun r => ok (markSnd d r)) := by
  unfold oweUpN
  mark_free [queueUp_mark, Link.owe_up]

end LinkMarkFree
