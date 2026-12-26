import StackProofs.Top.Glue.PollNetTraceReceiveLimitTimersBase
import StackProofs.Top.Glue.PollNetTraceReceiveLimitTimersReads

/-! # The next due time: no read of the receive limit

See `PollNetTraceReceiveLimitTimersBase.lean`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link LinkMarkFree

set_option autoImplicit false

namespace StackGlue.Poll.ReceiveLimit

/-- `discovery.Link.next_due_loop1` with the receive limit zero in its arguments. -/
def nextDueLoop1N {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (x0 : Medium) (x2 : U32) (x3 : Array U8 6#usize) (x4 : A) (x5 : Usize) (x6 : A) (x7 : Usize) (x8 : Usize) (x9 : N) (x10 : Usize) (x11 : NeighbourHint) (x12 : U64) (x13 : U64) (resolutionSerial : U64) (x14 : O) (x15 : Usize) (x16 : N6) (x17 : R6) (x18 : U64) (x19 : U64) (x20 : U64) (x21 : U8) (x22 : U32) (x23 : U8) (x24 : U8) (x25 : U64) (x26 : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20) (x27 : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20) (x28 : U64) (routerTold : U128) (routerNext : Usize) (x29 : D6) (x30 : nd.Enabled) (x31 : U64) (x32 : U64) (x33 : When) (x34 : unheld.Unheld) (x35 : Usize) (x36 : Ow) (x37 : Usize) (x38 : Usize) (x39 : OU) (x40 : Usize) (x41 : Usize) (x42 : Usize) (x43 : U64) (x44 : U64) (x45 : U64) (x46 : When) (x47 : When) (x48 : When) (due : U64) (cache : Slice nd.Neighbour6) (place : Usize) : Result U64 :=
  discovery.Link.next_due_loop1 mem x0 0#usize x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 resolutionSerial x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 routerTold routerNext x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 due cache place

theorem nextDueLoop1_limit_meas {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (cache : Slice nd.Neighbour6) :
    ∀ (n : Nat) (place : Usize) (x0 : Medium) (x2 : U32) (x3 : Array U8 6#usize) (x4 : A) (x5 : Usize) (x6 : A) (x7 : Usize) (x8 : Usize) (x9 : N) (x10 : Usize) (x11 : NeighbourHint) (x12 : U64) (x13 : U64) (resolutionSerial : U64) (x14 : O) (x15 : Usize) (x16 : N6) (x17 : R6) (x18 : U64) (x19 : U64) (x20 : U64) (x21 : U8) (x22 : U32) (x23 : U8) (x24 : U8) (x25 : U64) (x26 : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20) (x27 : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20) (x28 : U64) (routerTold : U128) (routerNext : Usize) (x29 : D6) (x30 : nd.Enabled) (x31 : U64) (x32 : U64) (x33 : When) (x34 : unheld.Unheld) (x35 : Usize) (x36 : Ow) (x37 : Usize) (x38 : Usize) (x39 : OU) (x40 : Usize) (x41 : Usize) (x42 : Usize) (x43 : U64) (x44 : U64) (x45 : U64) (x46 : When) (x47 : When) (x48 : When) (w : Usize) (due : U64), Usize.max - place.val ≤ n →
      discovery.Link.next_due_loop1 mem x0 w x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 resolutionSerial x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 routerTold routerNext x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 due cache place = nextDueLoop1N mem x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 resolutionSerial x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 routerTold routerNext x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 due cache place := by
  intro n
  induction n with
  | zero =>
    intro place x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 resolutionSerial x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 routerTold routerNext x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 w due hm
    conv_lhs => rw [discovery.Link.next_due_loop1]
    conv_rhs => rw [nextDueLoop1N, discovery.Link.next_due_loop1]
    have hno : ∀ i : Usize, ¬ (place < i) := fun i hi => by scalar_tac
    limit_free [nsReadyAt_limit, hno]
  | succ n ih =>
    intro place x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 resolutionSerial x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 routerTold routerNext x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 w due hm
    conv_lhs => rw [discovery.Link.next_due_loop1]
    conv_rhs => rw [nextDueLoop1N, discovery.Link.next_due_loop1]
    by_cases hlt : place.val < Usize.max
    · obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.add_spec (x := place) (y := 1#usize) (by scalar_tac))
      have ih1 : ∀ (x0 : Medium) (x2 : U32) (x3 : Array U8 6#usize) (x4 : A) (x5 : Usize) (x6 : A) (x7 : Usize) (x8 : Usize) (x9 : N) (x10 : Usize) (x11 : NeighbourHint) (x12 : U64) (x13 : U64) (resolutionSerial : U64) (x14 : O) (x15 : Usize) (x16 : N6) (x17 : R6) (x18 : U64) (x19 : U64) (x20 : U64) (x21 : U8) (x22 : U32) (x23 : U8) (x24 : U8) (x25 : U64) (x26 : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20) (x27 : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20) (x28 : U64) (routerTold : U128) (routerNext : Usize) (x29 : D6) (x30 : nd.Enabled) (x31 : U64) (x32 : U64) (x33 : When) (x34 : unheld.Unheld) (x35 : Usize) (x36 : Ow) (x37 : Usize) (x38 : Usize) (x39 : OU) (x40 : Usize) (x41 : Usize) (x42 : Usize) (x43 : U64) (x44 : U64) (x45 : U64) (x46 : When) (x47 : When) (x48 : When) (w : Usize) (due : U64), discovery.Link.next_due_loop1 mem x0 w x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 resolutionSerial x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 routerTold routerNext x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 due cache i1 = nextDueLoop1N mem x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 resolutionSerial x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 routerTold routerNext x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 due cache i1 :=
        fun x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 resolutionSerial x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 routerTold routerNext x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 w due => ih i1 x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 resolutionSerial x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 routerTold routerNext x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 w due (by scalar_tac)
      limit_free [nsReadyAt_limit, hi1, ih1]
    · have hno : ∀ i : Usize, ¬ (place < i) := fun i hi => hlt (by scalar_tac)
      limit_free [nsReadyAt_limit, hno]

/-- `discovery.Link.next_due_loop1` reads no receive limit. -/
theorem nextDueLoop1_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (x0 : Medium) (x2 : U32) (x3 : Array U8 6#usize) (x4 : A) (x5 : Usize) (x6 : A) (x7 : Usize) (x8 : Usize) (x9 : N) (x10 : Usize) (x11 : NeighbourHint) (x12 : U64) (x13 : U64) (resolutionSerial : U64) (x14 : O) (x15 : Usize) (x16 : N6) (x17 : R6) (x18 : U64) (x19 : U64) (x20 : U64) (x21 : U8) (x22 : U32) (x23 : U8) (x24 : U8) (x25 : U64) (x26 : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20) (x27 : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20) (x28 : U64) (routerTold : U128) (routerNext : Usize) (x29 : D6) (x30 : nd.Enabled) (x31 : U64) (x32 : U64) (x33 : When) (x34 : unheld.Unheld) (x35 : Usize) (x36 : Ow) (x37 : Usize) (x38 : Usize) (x39 : OU) (x40 : Usize) (x41 : Usize) (x42 : Usize) (x43 : U64) (x44 : U64) (x45 : U64) (x46 : When) (x47 : When) (x48 : When) (w : Usize) (due : U64) (cache : Slice nd.Neighbour6) (place : Usize) :
    discovery.Link.next_due_loop1 mem x0 w x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 resolutionSerial x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 routerTold routerNext x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 due cache place = nextDueLoop1N mem x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 resolutionSerial x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 routerTold routerNext x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 due cache place :=
  nextDueLoop1_limit_meas mem cache _ place x0 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 resolutionSerial x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 routerTold routerNext x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 w due (le_refl _)

/-- `discovery.Link.next_due` on the link: it reads no receive limit. -/
def nextDueN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU)  : Result (U64) :=
  discovery.Link.next_due mem self

/-- `discovery.Link.next_due` reads no receive limit. -/
theorem nextDue_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize)  :
    discovery.Link.next_due mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27)  = nextDueN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27)  := by
  unfold nextDueN
  limit_free [nextDueLoop1_limit, discovery.Link.next_due]

end StackGlue.Poll.ReceiveLimit
