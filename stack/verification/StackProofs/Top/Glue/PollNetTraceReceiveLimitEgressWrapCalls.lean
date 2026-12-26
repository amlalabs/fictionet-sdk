import StackProofs.Top.Glue.PollNetTraceReceiveLimitEgressBase
import StackProofs.Top.Glue.PollNetTraceReceiveLimitEgressDestination
import LinkLayer.Effect.ReceiveLimit.TimersApply

/-! # A packet put behind its header: no read of the receive limit

See `PollNetTraceReceiveLimitTimersBase.lean`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link LinkMarkFree

set_option autoImplicit false

namespace StackGlue.Poll.ReceiveLimit

/-- `Link.destination_for_send` with the receive limit zero in what it returns. -/
def destinationForSendN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (hop : fictionet_core.addresses.Address) : Result (Option (Array U8 6#usize) × Link M A N O N6 R6 D6 Ow OU) :=
  Link.destination_for_send mem self hop >>= fun r => ok (limitSnd 0#usize r)

/-- `Link.destination_for_send` does not read the receive limit and returns the one it got. -/
theorem destinationForSend_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize) (hop : fictionet_core.addresses.Address) :
    Link.destination_for_send mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) hop = (destinationForSendN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) hop >>= fun r => ok (limitSnd d r)) := by
  unfold destinationForSendN
  limit_free [Link.destination_for_send, Link.remember_neighbour, destinationSlot_limit]

/-- `discovery.Link.sending6` with the receive limit zero in what it returns. -/
def sending6N {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (now : U64) (address : U128) (destination : U128) : Result (Link M A N O N6 R6 D6 Ow OU) :=
  discovery.Link.sending6 mem self now address destination >>= fun r => ok (withLimit 0#usize r)

/-- `discovery.Link.sending6` does not read the receive limit and returns the one it got. -/
theorem sending6_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize) (now : U64) (address : U128) (destination : U128) :
    discovery.Link.sending6 mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now address destination = (sending6N mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now address destination >>= fun r => ok (withLimit d r)) := by
  unfold sending6N
  limit_free_lite [Bool.false_eq_true, discovery.Link.sending6, Link.ipv6_disabled,
    LinkReceiveLimit.neighbourTimer_limit, LinkReceiveLimit.apply6_limit]

/-- `Link.wrapping6` with the receive limit zero in what it returns. -/
def wrapping6N {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (now : U64) (hop : U128) (out : Slice U8) : Result (Link M A N O N6 R6 D6 Ow OU) :=
  Link.wrapping6 mem self now hop out >>= fun r => ok (withLimit 0#usize r)

/-- `Link.wrapping6` does not read the receive limit and returns the one it got. -/
theorem wrapping6_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize) (now : U64) (hop : U128) (out : Slice U8) :
    Link.wrapping6 mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now hop out = (wrapping6N mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now hop out >>= fun r => ok (withLimit d r)) := by
  unfold wrapping6N
  limit_free [Link.wrapping6, Link.advance, sending6_limit]

/-- `Link.wrap_resolved` with the receive limit zero in what it returns. -/
def wrapResolvedN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (now : U64) (request : fictionet_interface_packets.Frame U32) (link : Array U8 6#usize) (out : Slice U8) : Result (Link M A N O N6 R6 D6 Ow OU × Slice U8) :=
  Link.wrap_resolved mem self now request link out >>= fun r => ok (limitFst 0#usize r)

/-- `Link.wrap_resolved` does not read the receive limit and returns the one it got. -/
theorem wrapResolved_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize) (now : U64) (request : fictionet_interface_packets.Frame U32) (link : Array U8 6#usize) (out : Slice U8) :
    Link.wrap_resolved mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now request link out = (wrapResolvedN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now request link out >>= fun r => ok (limitFst d r)) := by
  unfold wrapResolvedN
  limit_free [limitFst, Link.wrap_resolved, wrapping6_limit]

end StackGlue.Poll.ReceiveLimit
