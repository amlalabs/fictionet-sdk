import LinkLayer.Effect.MarkFree.Base
import LinkLayer.Effect.MarkFree.NsReadyAt

/-! # `discovery.Link.next_due_loop1` reads no deferral mark

The loop takes the link's fields one by one; the mark is its 50th argument.
See `MarkFree/Base.lean`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkMarkFree

/-- `discovery.Link.next_due_loop1` with the mark cleared in its arguments. -/
def nextDueLoop1N {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (x0 : Medium) (x1 : Usize) (x2 : U32) (x3 : Array U8 6#usize) (x4 : A) (x5 : Usize) (x6 : A) (x7 : Usize) (x8 : Usize) (x9 : N) (x10 : Usize) (x11 : NeighbourHint) (x12 : U64) (x13 : U64) (resolutionSerial : U64) (x14 : O) (x15 : Usize) (x16 : N6) (x17 : R6) (x18 : U64) (x19 : U64) (x20 : U64) (x21 : U8) (x22 : U32) (x23 : U8) (x24 : U8) (x25 : U64) (x26 : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20) (x27 : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20) (x28 : U64) (routerTold : U128) (routerNext : Usize) (x29 : D6) (x30 : nd.Enabled) (x31 : U64) (x32 : U64) (x33 : When) (x34 : unheld.Unheld) (x35 : Usize) (x36 : Ow) (x37 : Usize) (x38 : Usize) (x39 : OU) (x40 : Usize) (x41 : Usize) (x42 : Usize) (x43 : U64) (x44 : U64) (x45 : U64) (x47 : When) (x48 : When) (due : U64) (cache : Slice nd.Neighbour6) (place : Usize) : Result U64 :=
  discovery.Link.next_due_loop1 mem x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 resolutionSerial x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 routerTold routerNext x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 .Never x47 x48 due cache place

theorem nextDueLoop1_mark_meas {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (cache : Slice nd.Neighbour6) :
    ∀ (n : Nat) (place : Usize) (x0 : Medium) (x1 : Usize) (x2 : U32) (x3 : Array U8 6#usize) (x4 : A) (x5 : Usize) (x6 : A) (x7 : Usize) (x8 : Usize) (x9 : N) (x10 : Usize) (x11 : NeighbourHint) (x12 : U64) (x13 : U64) (resolutionSerial : U64) (x14 : O) (x15 : Usize) (x16 : N6) (x17 : R6) (x18 : U64) (x19 : U64) (x20 : U64) (x21 : U8) (x22 : U32) (x23 : U8) (x24 : U8) (x25 : U64) (x26 : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20) (x27 : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20) (x28 : U64) (routerTold : U128) (routerNext : Usize) (x29 : D6) (x30 : nd.Enabled) (x31 : U64) (x32 : U64) (x33 : When) (x34 : unheld.Unheld) (x35 : Usize) (x36 : Ow) (x37 : Usize) (x38 : Usize) (x39 : OU) (x40 : Usize) (x41 : Usize) (x42 : Usize) (x43 : U64) (x44 : U64) (x45 : U64) (x47 : When) (x48 : When) (w : When) (due : U64), Usize.max - place.val ≤ n →
      discovery.Link.next_due_loop1 mem x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 resolutionSerial x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 routerTold routerNext x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 w x47 x48 due cache place = nextDueLoop1N mem x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 resolutionSerial x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 routerTold routerNext x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x47 x48 due cache place := by
  intro n
  induction n with
  | zero =>
    intro place x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 resolutionSerial x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 routerTold routerNext x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x47 x48 w due hm
    conv_lhs => rw [discovery.Link.next_due_loop1]
    conv_rhs => rw [nextDueLoop1N, discovery.Link.next_due_loop1]
    have hno : ∀ i : Usize, ¬ (place < i) := fun i hi => by scalar_tac
    mark_free [nsReadyAt_mark, hno]
  | succ n ih =>
    intro place x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 resolutionSerial x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 routerTold routerNext x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x47 x48 w due hm
    conv_lhs => rw [discovery.Link.next_due_loop1]
    conv_rhs => rw [nextDueLoop1N, discovery.Link.next_due_loop1]
    by_cases hlt : place.val < Usize.max
    · obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.add_spec (x := place) (y := 1#usize) (by scalar_tac))
      have ih1 : ∀ (x0 : Medium) (x1 : Usize) (x2 : U32) (x3 : Array U8 6#usize) (x4 : A) (x5 : Usize) (x6 : A) (x7 : Usize) (x8 : Usize) (x9 : N) (x10 : Usize) (x11 : NeighbourHint) (x12 : U64) (x13 : U64) (resolutionSerial : U64) (x14 : O) (x15 : Usize) (x16 : N6) (x17 : R6) (x18 : U64) (x19 : U64) (x20 : U64) (x21 : U8) (x22 : U32) (x23 : U8) (x24 : U8) (x25 : U64) (x26 : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20) (x27 : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20) (x28 : U64) (routerTold : U128) (routerNext : Usize) (x29 : D6) (x30 : nd.Enabled) (x31 : U64) (x32 : U64) (x33 : When) (x34 : unheld.Unheld) (x35 : Usize) (x36 : Ow) (x37 : Usize) (x38 : Usize) (x39 : OU) (x40 : Usize) (x41 : Usize) (x42 : Usize) (x43 : U64) (x44 : U64) (x45 : U64) (x47 : When) (x48 : When) (w : When) (due : U64), discovery.Link.next_due_loop1 mem x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 resolutionSerial x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 routerTold routerNext x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 w x47 x48 due cache i1 = nextDueLoop1N mem x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 resolutionSerial x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 routerTold routerNext x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x47 x48 due cache i1 :=
        fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 resolutionSerial x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 routerTold routerNext x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x47 x48 w due => ih i1 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 resolutionSerial x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 routerTold routerNext x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x47 x48 w due (by scalar_tac)
      mark_free [nsReadyAt_mark, hi1, ih1]
    · have hno : ∀ i : Usize, ¬ (place < i) := fun i hi => hlt (by scalar_tac)
      mark_free [nsReadyAt_mark, hno]

/-- `discovery.Link.next_due_loop1` reads no deferral mark. -/
theorem nextDueLoop1_mark {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (x0 : Medium) (x1 : Usize) (x2 : U32) (x3 : Array U8 6#usize) (x4 : A) (x5 : Usize) (x6 : A) (x7 : Usize) (x8 : Usize) (x9 : N) (x10 : Usize) (x11 : NeighbourHint) (x12 : U64) (x13 : U64) (resolutionSerial : U64) (x14 : O) (x15 : Usize) (x16 : N6) (x17 : R6) (x18 : U64) (x19 : U64) (x20 : U64) (x21 : U8) (x22 : U32) (x23 : U8) (x24 : U8) (x25 : U64) (x26 : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20) (x27 : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20) (x28 : U64) (routerTold : U128) (routerNext : Usize) (x29 : D6) (x30 : nd.Enabled) (x31 : U64) (x32 : U64) (x33 : When) (x34 : unheld.Unheld) (x35 : Usize) (x36 : Ow) (x37 : Usize) (x38 : Usize) (x39 : OU) (x40 : Usize) (x41 : Usize) (x42 : Usize) (x43 : U64) (x44 : U64) (x45 : U64) (x47 : When) (x48 : When) (w : When) (due : U64) (cache : Slice nd.Neighbour6) (place : Usize) :
    discovery.Link.next_due_loop1 mem x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 resolutionSerial x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 routerTold routerNext x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 w x47 x48 due cache place = nextDueLoop1N mem x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 resolutionSerial x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 routerTold routerNext x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x47 x48 due cache place :=
  nextDueLoop1_mark_meas mem cache _ place x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 resolutionSerial x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 routerTold routerNext x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x47 x48 w due (le_refl _)

end LinkMarkFree
