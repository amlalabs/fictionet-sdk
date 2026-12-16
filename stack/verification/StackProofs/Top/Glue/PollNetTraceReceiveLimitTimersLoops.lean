import StackProofs.Top.Glue.PollNetTraceReceiveLimitTimersBase
import StackProofs.Top.Glue.PollNetTraceReceiveLimitTimersApply

/-! # The loops over the addresses and the Neighbor Cache: no read of the receive limit

See `PollNetTraceReceiveLimitTimersBase.lean`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link LinkMarkFree

set_option autoImplicit false

namespace StackGlue.Poll.ReceiveLimit

/-- `discovery.Link.timers_loop0` with the receive limit zero in what it returns. -/
def timersLoop0N {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (now : U64) («at» : Usize) : Result (Row49 M A N O N6 R6 D6 Ow OU) :=
  discovery.Link.timers_loop0 mem self now «at» >>= fun r => ok (limitRow49 0#usize r)

/-- `discovery.Link.timers_loop0` does not read the receive limit and returns the one it got. -/
theorem timersLoop0_limit_meas {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (now : U64) :
    ∀ (n : Nat) («at» : Usize) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize), Usize.max - «at».val ≤ n →
      discovery.Link.timers_loop0 mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now «at» = (timersLoop0N mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now «at» >>= fun r => ok (limitRow49 d r)) := by
  intro n
  induction n with
  | zero =>
    intro «at» f0 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 d hm
    conv_lhs => rw [discovery.Link.timers_loop0]
    conv_rhs => rw [timersLoop0N, discovery.Link.timers_loop0]
    have hno : ∀ i : Usize, ¬ («at» < i) := fun i hi => by scalar_tac
    limit_free [dadTimer_limit, hno]
  | succ n ih =>
    intro «at» f0 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 d hm
    conv_lhs => rw [discovery.Link.timers_loop0]
    conv_rhs => rw [timersLoop0N, discovery.Link.timers_loop0]
    by_cases hlt : «at».val < Usize.max
    · obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.add_spec (x := «at») (y := 1#usize) (by scalar_tac))
      have ih1 : ∀ (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize), discovery.Link.timers_loop0 mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now i1 = (timersLoop0N mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now i1 >>= fun r => ok (limitRow49 d r)) :=
        fun f0 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 d => ih i1 f0 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 d (by scalar_tac)
      limit_free [dadTimer_limit, hi1, ih1]
    · have hno : ∀ i : Usize, ¬ («at» < i) := fun i hi => hlt (by scalar_tac)
      limit_free [dadTimer_limit, hno]

/-- `discovery.Link.timers_loop0` does not read the receive limit and returns the one it got. -/
theorem timersLoop0_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize) (now : U64) («at» : Usize) :
    discovery.Link.timers_loop0 mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now «at» = (timersLoop0N mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now «at» >>= fun r => ok (limitRow49 d r)) :=
  timersLoop0_limit_meas mem now _ «at» f0 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 d (le_refl _)

/-- `discovery.Link.timers_loop1` with the receive limit zero in what it returns. -/
def timersLoop1N {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (now : U64) (place : Usize) : Result (Row M A N O N6 R6 D6 Ow OU) :=
  discovery.Link.timers_loop1 mem self now place >>= fun r => ok (limitRow 0#usize r)

/-- `discovery.Link.timers_loop1` does not read the receive limit and returns the one it got. -/
theorem timersLoop1_limit_meas {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (now : U64) :
    ∀ (n : Nat) (place : Usize) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize), Usize.max - place.val ≤ n →
      discovery.Link.timers_loop1 mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now place = (timersLoop1N mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now place >>= fun r => ok (limitRow d r)) := by
  intro n
  induction n with
  | zero =>
    intro place f0 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 d hm
    conv_lhs => rw [discovery.Link.timers_loop1]
    conv_rhs => rw [timersLoop1N, discovery.Link.timers_loop1]
    have hno : ∀ i : Usize, ¬ (place < i) := fun i hi => by scalar_tac
    limit_free [neighbourTimer_limit, hno]
  | succ n ih =>
    intro place f0 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 d hm
    conv_lhs => rw [discovery.Link.timers_loop1]
    conv_rhs => rw [timersLoop1N, discovery.Link.timers_loop1]
    by_cases hlt : place.val < Usize.max
    · obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.add_spec (x := place) (y := 1#usize) (by scalar_tac))
      have ih1 : ∀ (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize), discovery.Link.timers_loop1 mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now i1 = (timersLoop1N mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now i1 >>= fun r => ok (limitRow d r)) :=
        fun f0 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 d => ih i1 f0 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 d (by scalar_tac)
      limit_free [neighbourTimer_limit, hi1, ih1]
    · have hno : ∀ i : Usize, ¬ (place < i) := fun i hi => hlt (by scalar_tac)
      limit_free [neighbourTimer_limit, hno]

/-- `discovery.Link.timers_loop1` does not read the receive limit and returns the one it got. -/
theorem timersLoop1_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize) (now : U64) (place : Usize) :
    discovery.Link.timers_loop1 mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now place = (timersLoop1N mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now place >>= fun r => ok (limitRow d r)) :=
  timersLoop1_limit_meas mem now _ place f0 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 d (le_refl _)

end StackGlue.Poll.ReceiveLimit
