import StackProofs.Top.Glue.PollNetTraceReceiveLimitSolicited
import LinkLayer.Effect.ReceiveLimit.RouterAdvertised

/-! # A received discovery packet: no read of the receive limit

See `PollNetTraceReceiveLimitTimersBase.lean`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link LinkMarkFree

set_option autoImplicit false

namespace StackGlue.Poll.ReceiveLimit

/-- `discovery.Link.redirected` with the receive limit zero in what it returns. -/
def redirectedN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (self : Link M A N O N6 R6 D6 Ow OU) (now : U64) (target destination : U128) (tlla : Option (Array U8 6#usize)) : Result (Link M A N O N6 R6 D6 Ow OU) :=
  discovery.Link.redirected mem self now target destination tlla >>= fun r => ok (withLimit 0#usize r)

/-- `discovery.Link.redirected` does not read the receive limit and returns the one it got. -/
theorem redirected_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A)
    (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64)
    (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU)
    (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When)
    (f27 : When) (d : Usize) (now : U64) (target destination : U128) (tlla : Option (Array U8 6#usize)) :
    discovery.Link.redirected mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14
      f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now target destination tlla =
      (redirectedN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14
      f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now target destination tlla >>=
        fun r => ok (withLimit d r)) := by
  unfold redirectedN
  limit_free [discovery.Link.redirected, LinkReceiveLimit.apply6_limit]

/-- `discovery.Link.advertised` with the receive limit zero in what it returns. -/
def advertisedN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (self : Link M A N O N6 R6 D6 Ow OU) (now : U64) (target : U128) (flags : Bool × Bool × Bool)
    (tlla : Option (Array U8 6#usize)) : Result (Link M A N O N6 R6 D6 Ow OU) :=
  discovery.Link.advertised mem self now target flags tlla >>= fun r => ok (withLimit 0#usize r)

/-- `discovery.Link.advertised` does not read the receive limit and returns the one it got. -/
theorem advertised_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A)
    (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64)
    (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU)
    (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When)
    (f27 : When) (d : Usize) (now : U64) (target : U128) (flags : Bool × Bool × Bool)
    (tlla : Option (Array U8 6#usize)) :
    discovery.Link.advertised mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14
      f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now target flags tlla =
      (advertisedN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14
      f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now target flags tlla >>=
        fun r => ok (withLimit d r)) := by
  unfold advertisedN
  limit_free_lite [discovery.Link.advertised, LinkReceiveLimit.apply6_limit, LinkReceiveLimit.foundDuplicate_limit]

/-- `discovery.Link.discovery` with the receive limit zero in what it returns. -/
def discoveryN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (self : Link M A N O N6 R6 D6 Ow OU) (now : U64) (from_ : Array U8 6#usize) (p : Slice U8) : Result (Bool × Link M A N O N6 R6 D6 Ow OU) :=
  discovery.Link.discovery mem self now from_ p >>= fun r => ok (limitSnd 0#usize r)

/-- `discovery.Link.discovery` does not read the receive limit and returns the one it got. -/
theorem discovery_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A)
    (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64)
    (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU)
    (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When)
    (f27 : When) (d : Usize) (now : U64) (from_ : Array U8 6#usize) (p : Slice U8) :
    discovery.Link.discovery mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14
      f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now from_ p =
      (discoveryN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14
      f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now from_ p >>=
        fun r => ok (limitSnd d r)) := by
  unfold discoveryN
  limit_free_lite [discovery.Link.discovery, timers_limit, expireAnycastOwed_limit, LinkReceiveLimit.routerAdvertised_limit,
    solicited_limit, advertised_limit, redirected_limit]

#print axioms discovery_limit

end StackGlue.Poll.ReceiveLimit
