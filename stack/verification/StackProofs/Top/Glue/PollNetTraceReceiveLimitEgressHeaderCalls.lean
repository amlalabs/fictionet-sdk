import StackProofs.Top.Glue.PollNetTraceReceiveLimitEgressBase
import StackProofs.Top.Glue.PollNetTraceReceiveLimitEgressDestination

/-! # The header of a packet: no read of the receive limit

See `PollNetTraceReceiveLimitTimersBase.lean`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link LinkMarkFree

set_option autoImplicit false

namespace StackGlue.Poll.ReceiveLimit

/-- `Link.decide` on the link: it reads no receive limit. -/
def decideN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (request : fictionet_interface_packets.Frame U32) : Result (fictionet_core.layer.Sending (Array U8 6#usize × Usize) fictionet_interface_datagrams.SendRefusal) :=
  Link.decide mem self request

/-- `Link.decide` reads no receive limit. -/
theorem decide_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize) (request : fictionet_interface_packets.Frame U32) :
    Link.decide mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) request = decideN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) request := by
  unfold decideN
  limit_free_lite [Bool.false_eq_true, Link.decide, Link.supports_family, Link.ipv6_disabled, Link.fits_mtu, Link.mtu_for,
    Link.stale_would_fill_active, destinationSlot_limit, unresolved_limit]

/-- `Link.prepare_header` with the receive limit zero in what it returns. -/
def prepareHeaderN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (request : fictionet_interface_packets.Frame U32) : Result (fictionet_core.layer.Sending (Array U8 6#usize) fictionet_interface_datagrams.SendRefusal × Link M A N O N6 R6 D6 Ow OU) :=
  Link.prepare_header mem self request >>= fun r => ok (limitSnd 0#usize r)

/-- `Link.prepare_header` does not read the receive limit and returns the one it got. -/
theorem prepareHeader_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize) (request : fictionet_interface_packets.Frame U32) :
    Link.prepare_header mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) request = (prepareHeaderN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) request >>= fun r => ok (limitSnd d r)) := by
  unfold prepareHeaderN
  limit_free [Link.prepare_header, Link.remember_neighbour, decide_limit]

end StackGlue.Poll.ReceiveLimit
