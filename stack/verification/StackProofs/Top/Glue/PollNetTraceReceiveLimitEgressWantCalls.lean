import StackProofs.Top.Glue.PollNetTraceReceiveLimitEgressBase
import StackProofs.Top.Glue.PollNetTraceReceiveLimitEgressArp
import LinkLayer.Effect.ReceiveLimit.TimersApply
import StackProofs.Top.Glue.PollNetTraceReceiveLimitTimersRun

/-! # A neighbour asked for: no read of the receive limit

See `PollNetTraceReceiveLimitTimersBase.lean`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link LinkMarkFree

set_option autoImplicit false

namespace StackGlue.Poll.ReceiveLimit

/-- `Link.freed_at_loop` with the receive limit zero in its arguments. -/
def freedAtLoopN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (y0 : Medium) (y2 : U32) (y3 : Array U8 6#usize) (y4 : A) (y5 : Usize) (y6 : A) (y7 : Usize) (y8 : Usize) (y9 : N) (y10 : Usize) (y11 : NeighbourHint) (y12 : U64) (y13 : U64) (y14 : U64) (y15 : nd.Nd M A N O N6 R6 D6 Ow OU) (y16 : Ow) (y17 : Usize) (y18 : Usize) (y19 : OU) (y20 : Usize) (y21 : Usize) (y22 : Usize) (y23 : U64) (y24 : U64) (y25 : U64) (y26 : When) (y27 : When) (y28 : When) (y29 : Slice Neighbour) (y30 : U64) (y31 : Usize) : Result U64 :=
  Link.freed_at_loop mem y0 0#usize y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31

theorem freedAtLoop_limit_meas {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (y29 : Slice Neighbour) :
    ∀ (k : Nat) (y31 : Usize) (y0 : Medium) (y1 : Usize) (y2 : U32) (y3 : Array U8 6#usize) (y4 : A) (y5 : Usize) (y6 : A) (y7 : Usize) (y8 : Usize) (y9 : N) (y10 : Usize) (y11 : NeighbourHint) (y12 : U64) (y13 : U64) (y14 : U64) (y15 : nd.Nd M A N O N6 R6 D6 Ow OU) (y16 : Ow) (y17 : Usize) (y18 : Usize) (y19 : OU) (y20 : Usize) (y21 : Usize) (y22 : Usize) (y23 : U64) (y24 : U64) (y25 : U64) (y26 : When) (y27 : When) (y28 : When) (y30 : U64), Usize.max - y31.val ≤ k →
      Link.freed_at_loop mem y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 = freedAtLoopN mem y0 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 := by
  intro k
  induction k with
  | zero =>
    intro y31 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y30 hm
    conv_lhs => rw [Link.freed_at_loop]
    conv_rhs => rw [freedAtLoopN, Link.freed_at_loop]
    have hno : ∀ i : Usize, ¬ (y31 < i) := fun i hi => by scalar_tac
    limit_free [Link.ready_at, hno]
  | succ k ih =>
    intro y31 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y30 hm
    conv_lhs => rw [Link.freed_at_loop]
    conv_rhs => rw [freedAtLoopN, Link.freed_at_loop]
    by_cases hlt : y31.val < Usize.max
    · obtain ⟨next, step, after⟩ := Library.ok_of_spec (Usize.add_spec (x := y31) (y := 1#usize) (by scalar_tac))
      have rest : ∀ (y0 : Medium) (y1 : Usize) (y2 : U32) (y3 : Array U8 6#usize) (y4 : A) (y5 : Usize) (y6 : A) (y7 : Usize) (y8 : Usize) (y9 : N) (y10 : Usize) (y11 : NeighbourHint) (y12 : U64) (y13 : U64) (y14 : U64) (y15 : nd.Nd M A N O N6 R6 D6 Ow OU) (y16 : Ow) (y17 : Usize) (y18 : Usize) (y19 : OU) (y20 : Usize) (y21 : Usize) (y22 : Usize) (y23 : U64) (y24 : U64) (y25 : U64) (y26 : When) (y27 : When) (y28 : When) (y30 : U64), Link.freed_at_loop mem y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 next = freedAtLoopN mem y0 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 next :=
        fun y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y30 => ih next y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y30 (by scalar_tac)
      limit_free [Link.ready_at, step, rest]
    · have hno : ∀ i : Usize, ¬ (y31 < i) := fun i hi => hlt (by scalar_tac)
      limit_free [Link.ready_at, hno]

/-- `Link.freed_at_loop` reads no receive limit. -/
theorem freedAtLoop_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (y0 : Medium) (y1 : Usize) (y2 : U32) (y3 : Array U8 6#usize) (y4 : A) (y5 : Usize) (y6 : A) (y7 : Usize) (y8 : Usize) (y9 : N) (y10 : Usize) (y11 : NeighbourHint) (y12 : U64) (y13 : U64) (y14 : U64) (y15 : nd.Nd M A N O N6 R6 D6 Ow OU) (y16 : Ow) (y17 : Usize) (y18 : Usize) (y19 : OU) (y20 : Usize) (y21 : Usize) (y22 : Usize) (y23 : U64) (y24 : U64) (y25 : U64) (y26 : When) (y27 : When) (y28 : When) (y29 : Slice Neighbour) (y30 : U64) (y31 : Usize) :
    Link.freed_at_loop mem y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 = freedAtLoopN mem y0 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 := by
  exact freedAtLoop_limit_meas mem y29 _ y31 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y30 (le_refl _)

/-- `Link.freed_at` on the link: it reads no receive limit. -/
def freedAtN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) : Result U64 :=
  Link.freed_at mem self

/-- `Link.freed_at` reads no receive limit. -/
theorem freedAt_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize) :
    Link.freed_at mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) = freedAtN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27)  := by
  unfold freedAtN
  limit_free [Link.freed_at, freedAtLoop_limit]

/-- `Link.has_resolution_credit` on the link: it reads no receive limit. -/
def hasResolutionCreditN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (six : Bool) : Result Bool :=
  Link.has_resolution_credit mem self six

/-- `Link.has_resolution_credit` reads no receive limit. -/
theorem hasResolutionCredit_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize) (six : Bool) :
    Link.has_resolution_credit mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) six = hasResolutionCreditN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) six := by
  unfold hasResolutionCreditN
  limit_free [Link.has_resolution_credit, upCapacity_limit]

/-- `Link.place_for` on the link: it reads no receive limit. -/
def placeForN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (now : U64) (origin : Origin) : Result Usize :=
  Link.place_for mem self now origin

/-- `Link.place_for` reads no receive limit. -/
theorem placeFor_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize) (now : U64) (origin : Origin) :
    Link.place_for mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now origin = placeForN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now origin := by
  unfold placeForN
  limit_free [Link.place_for, Link.oldest_of, Link.neighbours_len, freePlace_limit]

/-- `Link.resolve4` with the receive limit zero in what it returns. -/
def resolve4N {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (now : U64) (address : U32) : Result (Link M A N O N6 R6 D6 Ow OU) :=
  Link.resolve4 mem self now address >>= fun r => ok (withLimit 0#usize r)

/-- `Link.resolve4` does not read the receive limit and returns the one it got. -/
theorem resolve4_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize) (now : U64) (address : U32) :
    Link.resolve4 mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now address = (resolve4N mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now address >>= fun r => ok (withLimit d r)) := by
  unfold resolve4N
  limit_free_lite [Bool.false_eq_true, Link.resolve4, Link.arp_group4, Link.broadcast4, Link.failed4,
    Link.neighbours_len, Link.place_of, Link.ask_at, Link.forget_neighbour_hint, Link.ready_at, Link.held,
    placeFor_limit, freedAt_limit, nextArp_limit, hasResolutionCredit_limit]

/-- `discovery.Link.resolve6_now` with the receive limit zero in what it returns. -/
def resolve6NowN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (now : U64) (address : U128) : Result (Link M A N O N6 R6 D6 Ow OU) :=
  discovery.Link.resolve6_now mem self now address >>= fun r => ok (withLimit 0#usize r)

/-- `discovery.Link.resolve6_now` does not read the receive limit and returns the one it got. -/
theorem resolve6Now_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize) (now : U64) (address : U128) :
    discovery.Link.resolve6_now mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now address = (resolve6NowN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now address >>= fun r => ok (withLimit d r)) := by
  unfold resolve6NowN
  limit_free_lite [Bool.false_eq_true, discovery.Link.resolve6_now, hasResolutionCredit_limit, noteNsEvicted_limit,
    claimOf_limit, LinkReceiveLimit.apply6_limit]

/-- `discovery.Link.resolve6` with the receive limit zero in what it returns. -/
def resolve6N {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (now : U64) (address : U128) : Result (Link M A N O N6 R6 D6 Ow OU) :=
  discovery.Link.resolve6 mem self now address >>= fun r => ok (withLimit 0#usize r)

/-- `discovery.Link.resolve6` does not read the receive limit and returns the one it got. -/
theorem resolve6_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize) (now : U64) (address : U128) :
    discovery.Link.resolve6 mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now address = (resolve6N mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now address >>= fun r => ok (withLimit d r)) := by
  unfold resolve6N
  limit_free_lite [Bool.false_eq_true, discovery.Link.resolve6, Link.ipv6_disabled, timers_limit, resolve6Now_limit]

end StackGlue.Poll.ReceiveLimit
