import LinkLayer.Top.ReceiveLimit
import StackProofs.Top.Glue.PollNetTraceReceiveLimitEgressWantCalls
import StackProofs.Top.Glue.PollNetTraceReceiveLimitTimersRun

/-! # A received ARP packet: no read of the receive limit

See `PollNetTraceReceiveLimitTimersBase.lean`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link LinkMarkFree

set_option autoImplicit false

namespace StackGlue.Poll.ReceiveLimit

/-- `Link.owe` with the receive limit zero in what it returns. -/
def oweN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (self : Link M A N O N6 R6 D6 Ow OU) (owed : Owed) : Result (Bool × Link M A N O N6 R6 D6 Ow OU) :=
  Link.owe mem self owed >>= fun r => ok (limitSnd 0#usize r)

/-- `Link.owe` does not read the receive limit and returns the one it got. -/
theorem owe_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A)
    (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64)
    (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU)
    (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When)
    (f27 : When) (d : Usize) (owed : Owed) :
    Link.owe mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14
      f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) owed =
      (oweN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14
      f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) owed >>=
        fun r => ok (limitSnd d r)) := by
  unfold oweN
  limit_free [Link.owe]

/-- `Link.learn` with the receive limit zero in what it returns. -/
def learnN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (self : Link M A N O N6 R6 D6 Ow OU) (address : U32) (link : Array U8 6#usize) (now : U64) (insert : Insert)
    (announced : Announced) : Result (Bool × Link M A N O N6 R6 D6 Ow OU) :=
  Link.learn mem self address link now insert announced >>= fun r => ok (limitSnd 0#usize r)

/-- `Link.learn` does not read the receive limit and returns the one it got. -/
theorem learn_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A)
    (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64)
    (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU)
    (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When)
    (f27 : When) (d : Usize) (address : U32) (link : Array U8 6#usize) (now : U64) (insert : Insert)
    (announced : Announced) :
    Link.learn mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14
      f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) address link now insert announced =
      (learnN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14
      f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) address link now insert announced >>=
        fun r => ok (limitSnd d r)) := by
  unfold learnN
  simp only [bind_tc_eq, Std.bind_assoc, Std.bind_ok]
  exact LinkLayerTop.learn_any_receive_limit mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
    resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) d address link now insert announced

/-- `Link.arp` with the receive limit zero in what it returns. -/
def arpN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (self : Link M A N O N6 R6 D6 Ow OU) (now : U64) (p : Slice U8) : Result (Link M A N O N6 R6 D6 Ow OU) :=
  Link.arp mem self now p >>= fun r => ok (withLimit 0#usize r)

/-- `Link.arp` does not read the receive limit and returns the one it got. -/
theorem arp_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A)
    (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64)
    (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU)
    (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When)
    (f27 : When) (d : Usize) (now : U64) (p : Slice U8) :
    Link.arp mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14
      f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now p =
      (arpN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14
      f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now p >>=
        fun r => ok (withLimit d r)) := by
  unfold arpN
  limit_free_lite [Link.arp, learn_limit, owe_limit]

/-- `Link.arp_frame` with the receive limit zero in what it returns. -/
def arpFrameN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (self : Link M A N O N6 R6 D6 Ow OU) (p : Slice U8) : Result (Link M A N O N6 R6 D6 Ow OU) :=
  Link.arp_frame mem self p >>= fun r => ok (withLimit 0#usize r)

/-- `Link.arp_frame` does not read the receive limit and returns the one it got. -/
theorem arpFrame_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A)
    (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64)
    (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU)
    (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When)
    (f27 : When) (d : Usize) (p : Slice U8) :
    Link.arp_frame mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14
      f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) p =
      (arpFrameN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14
      f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) p >>=
        fun r => ok (withLimit d r)) := by
  unfold arpFrameN
  limit_free_lite [Link.arp_frame, arp_limit, timers_limit, pruneOwed_limit]

#print axioms arpFrame_limit

end StackGlue.Poll.ReceiveLimit
