import StackProofs.Top.Glue.PollBareIpArpTableParts
import FictionetLayerLink.Groups.nd_needs_dad
import FictionetLayerLink.Groups.discovery_Link_withdraw_own_loop
import Library
import FictionetLayerLink.Groups.discovery_Link_install
import FictionetLayerLink.Groups.discovery_Link_new_own
import FictionetLayerLink.Groups.discovery_Link_request
import FictionetLayerLink.Groups.discovery_Link_withdraw

/-! # A request for an IPv6 address reads no ARP table

See `PollBareIpArpTableBase.lean`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link LinkMarkFree

set_option autoImplicit false

namespace StackGlue.Poll.ArpTable

/-- `discovery.Link.next_due_loop1` with an empty ARP table in its arguments. -/
def nextDueLoop1N {M A N O N6 R6 D6 Ow OU : Type} [Inhabited N] (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (x0 : Medium) (x1 : Usize) (x2 : U32) (x3 : Array U8 6#usize) (x4 : A) (x5 : Usize) (x6 : A) (x7 : Usize) (x8 : Usize) (x12 : U64) (x13 : U64) (resolutionSerial : U64) (x14 : O) (x15 : Usize) (x16 : N6) (x17 : R6) (x18 : U64) (x19 : U64) (x20 : U64) (x21 : U8) (x22 : U32) (x23 : U8) (x24 : U8) (x25 : U64) (x26 : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20) (x27 : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20) (x28 : U64) (routerTold : U128) (routerNext : Usize) (x29 : D6) (x30 : nd.Enabled) (x31 : U64) (x32 : U64) (x33 : When) (x34 : unheld.Unheld) (x35 : Usize) (x36 : Ow) (x37 : Usize) (x38 : Usize) (x39 : OU) (x40 : Usize) (x41 : Usize) (x42 : Usize) (x43 : U64) (x44 : U64) (x45 : U64) (x46 : When) (x47 : When) (x48 : When) (due : U64) (cache : Slice nd.Neighbour6) (place : Usize) : Result U64 :=
  discovery.Link.next_due_loop1 mem x0 x1 x2 x3 x4 x5 x6 x7 x8 default 0#usize NeighbourHint.EMPTY x12 x13 resolutionSerial x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 routerTold routerNext x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 due cache place

theorem nextDueLoop1_table_meas {M A N O N6 R6 D6 Ow OU : Type} [Inhabited N] (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (cache : Slice nd.Neighbour6) :
    ∀ (n : Nat) (place : Usize) (x0 : Medium) (x1 : Usize) (x2 : U32) (x3 : Array U8 6#usize) (x4 : A) (x5 : Usize) (x6 : A) (x7 : Usize) (x8 : Usize) (x9 : N) (x10 : Usize) (x11 : NeighbourHint) (x12 : U64) (x13 : U64) (resolutionSerial : U64) (x14 : O) (x15 : Usize) (x16 : N6) (x17 : R6) (x18 : U64) (x19 : U64) (x20 : U64) (x21 : U8) (x22 : U32) (x23 : U8) (x24 : U8) (x25 : U64) (x26 : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20) (x27 : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20) (x28 : U64) (routerTold : U128) (routerNext : Usize) (x29 : D6) (x30 : nd.Enabled) (x31 : U64) (x32 : U64) (x33 : When) (x34 : unheld.Unheld) (x35 : Usize) (x36 : Ow) (x37 : Usize) (x38 : Usize) (x39 : OU) (x40 : Usize) (x41 : Usize) (x42 : Usize) (x43 : U64) (x44 : U64) (x45 : U64) (x46 : When) (x47 : When) (x48 : When) (due : U64), Usize.max - place.val ≤ n →
      discovery.Link.next_due_loop1 mem x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 resolutionSerial x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 routerTold routerNext x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 due cache place = nextDueLoop1N mem x0 x1 x2 x3 x4 x5 x6 x7 x8 x12 x13 resolutionSerial x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 routerTold routerNext x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 due cache place := by
  intro n
  induction n with
  | zero =>
    intro place x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 resolutionSerial x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 routerTold routerNext x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 due hm
    conv_lhs => rw [discovery.Link.next_due_loop1]
    conv_rhs => rw [nextDueLoop1N, discovery.Link.next_due_loop1]
    have hno : ∀ i : Usize, ¬ (place < i) := fun i hi => by scalar_tac
    table_free [nsReadyAt_table, hno]
  | succ n ih =>
    intro place x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 resolutionSerial x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 routerTold routerNext x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 due hm
    conv_lhs => rw [discovery.Link.next_due_loop1]
    conv_rhs => rw [nextDueLoop1N, discovery.Link.next_due_loop1]
    by_cases hlt : place.val < Usize.max
    · obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.add_spec (x := place) (y := 1#usize) (by scalar_tac))
      have ih1 : ∀ (x0 : Medium) (x1 : Usize) (x2 : U32) (x3 : Array U8 6#usize) (x4 : A) (x5 : Usize) (x6 : A) (x7 : Usize) (x8 : Usize) (x9 : N) (x10 : Usize) (x11 : NeighbourHint) (x12 : U64) (x13 : U64) (resolutionSerial : U64) (x14 : O) (x15 : Usize) (x16 : N6) (x17 : R6) (x18 : U64) (x19 : U64) (x20 : U64) (x21 : U8) (x22 : U32) (x23 : U8) (x24 : U8) (x25 : U64) (x26 : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20) (x27 : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20) (x28 : U64) (routerTold : U128) (routerNext : Usize) (x29 : D6) (x30 : nd.Enabled) (x31 : U64) (x32 : U64) (x33 : When) (x34 : unheld.Unheld) (x35 : Usize) (x36 : Ow) (x37 : Usize) (x38 : Usize) (x39 : OU) (x40 : Usize) (x41 : Usize) (x42 : Usize) (x43 : U64) (x44 : U64) (x45 : U64) (x46 : When) (x47 : When) (x48 : When) (due : U64), discovery.Link.next_due_loop1 mem x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 resolutionSerial x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 routerTold routerNext x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 due cache i1 = nextDueLoop1N mem x0 x1 x2 x3 x4 x5 x6 x7 x8 x12 x13 resolutionSerial x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 routerTold routerNext x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 due cache i1 :=
        fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 resolutionSerial x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 routerTold routerNext x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 due => ih i1 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 resolutionSerial x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 routerTold routerNext x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 due (by scalar_tac)
      table_free [nsReadyAt_table, hi1, ih1]
    · have hno : ∀ i : Usize, ¬ (place < i) := fun i hi => hlt (by scalar_tac)
      table_free [nsReadyAt_table, hno]

/-- `discovery.Link.next_due_loop1` reads no ARP table. -/
theorem nextDueLoop1_table {M A N O N6 R6 D6 Ow OU : Type} [Inhabited N] (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (x0 : Medium) (x1 : Usize) (x2 : U32) (x3 : Array U8 6#usize) (x4 : A) (x5 : Usize) (x6 : A) (x7 : Usize) (x8 : Usize) (x9 : N) (x10 : Usize) (x11 : NeighbourHint) (x12 : U64) (x13 : U64) (resolutionSerial : U64) (x14 : O) (x15 : Usize) (x16 : N6) (x17 : R6) (x18 : U64) (x19 : U64) (x20 : U64) (x21 : U8) (x22 : U32) (x23 : U8) (x24 : U8) (x25 : U64) (x26 : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20) (x27 : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20) (x28 : U64) (routerTold : U128) (routerNext : Usize) (x29 : D6) (x30 : nd.Enabled) (x31 : U64) (x32 : U64) (x33 : When) (x34 : unheld.Unheld) (x35 : Usize) (x36 : Ow) (x37 : Usize) (x38 : Usize) (x39 : OU) (x40 : Usize) (x41 : Usize) (x42 : Usize) (x43 : U64) (x44 : U64) (x45 : U64) (x46 : When) (x47 : When) (x48 : When) (due : U64) (cache : Slice nd.Neighbour6) (place : Usize) :
    discovery.Link.next_due_loop1 mem x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 resolutionSerial x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 routerTold routerNext x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 due cache place = nextDueLoop1N mem x0 x1 x2 x3 x4 x5 x6 x7 x8 x12 x13 resolutionSerial x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 routerTold routerNext x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 due cache place :=
  nextDueLoop1_table_meas mem cache _ place x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 resolutionSerial x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 routerTold routerNext x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 due (le_refl _)

/-- `discovery.Link.next_due` on the link: it reads no ARP table. -/
def nextDueN {M A N O N6 R6 D6 Ow OU : Type} [Inhabited N] (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU)  : Result (U64) :=
  discovery.Link.next_due mem self

/-- `discovery.Link.next_due` reads no ARP table. -/
theorem nextDue_table {M A N O N6 R6 D6 Ow OU : Type} [Inhabited N] (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f1 : Usize) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When)  :
    discovery.Link.next_due mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27)  = nextDueN mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 default 0#usize NeighbourHint.EMPTY f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27)  := by
  unfold nextDueN
  table_free [nextDueLoop1_table, discovery.Link.next_due]

/-- `discovery.Link.drop_owed_na_loop` with an empty ARP table in what it returns. -/
def dropOwedNaLoopN {M A N O N6 R6 D6 Ow OU : Type} [Inhabited N] (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (address : U128) (size : Usize) (k : Usize) : Result (Row M A N O N6 R6 D6 Ow OU) :=
  discovery.Link.drop_owed_na_loop mem self address size k >>= fun r => ok (tableRow default 0#usize NeighbourHint.EMPTY r)

/-- `discovery.Link.drop_owed_na_loop` does not read the ARP table and returns the one it got. -/
theorem dropOwedNaLoop_table_meas {M A N O N6 R6 D6 Ow OU : Type} [Inhabited N] (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (address : U128) (size : Usize) :
    ∀ (n : Nat) (k : Usize) (f0 : Medium) (f1 : Usize) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When), f17.val + (Usize.max - k.val) ≤ n →
      discovery.Link.drop_owed_na_loop mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) address size k = (dropOwedNaLoopN mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 default 0#usize NeighbourHint.EMPTY f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) address size k >>= fun r => ok (tableRow f9 f10 f11 r)) := by
  intro n
  induction n with
  | zero =>
    intro k f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 hm
    conv_lhs => rw [discovery.Link.drop_owed_na_loop]
    conv_rhs => rw [dropOwedNaLoopN, discovery.Link.drop_owed_na_loop]
    have hlt : ¬ (k < f17) := by scalar_tac
    table_free [hlt]
  | succ n ih =>
    intro k f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 hm
    conv_lhs => rw [discovery.Link.drop_owed_na_loop]
    conv_rhs => rw [dropOwedNaLoopN, discovery.Link.drop_owed_na_loop]
    by_cases hlt : k < f17
    · obtain ⟨k1, hk1, hk1v⟩ := Library.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.sub_spec (x := f17) (y := 1#usize) (by scalar_tac))
      have ihs : ∀ (f0 : Medium) (f1 : Usize) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When), discovery.Link.drop_owed_na_loop mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) address size k1 = (dropOwedNaLoopN mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 default 0#usize NeighbourHint.EMPTY f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) address size k1 >>= fun r => ok (tableRow f9 f10 f11 r)) :=
        fun f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 => ih k1 f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 (by scalar_tac)
      have ihp : ∀ (f0 : Medium) (f1 : Usize) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When), discovery.Link.drop_owed_na_loop mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 i1 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) address size k = (dropOwedNaLoopN mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 default 0#usize NeighbourHint.EMPTY f12 f13 resolutionSerial f14 f15 f16 i1 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) address size k >>= fun r => ok (tableRow f9 f10 f11 r)) :=
        fun f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 => ih k f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 i1 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 (by scalar_tac)
      table_free [Link.pop_owed, hlt, hk1, hi1, ihs, ihp]
    · table_free [hlt]

/-- `discovery.Link.drop_owed_na_loop` does not read the ARP table and returns the one it got. -/
theorem dropOwedNaLoop_table {M A N O N6 R6 D6 Ow OU : Type} [Inhabited N] (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f1 : Usize) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (address : U128) (size : Usize) (k : Usize) :
    discovery.Link.drop_owed_na_loop mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) address size k = (dropOwedNaLoopN mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 default 0#usize NeighbourHint.EMPTY f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) address size k >>= fun r => ok (tableRow f9 f10 f11 r)) :=
  dropOwedNaLoop_table_meas mem address size _ k f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 (le_refl _)

/-- `discovery.Link.drop_owed_na` with an empty ARP table in what it returns. -/
def dropOwedNaN {M A N O N6 R6 D6 Ow OU : Type} [Inhabited N] (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (address : U128) : Result (Link M A N O N6 R6 D6 Ow OU) :=
  discovery.Link.drop_owed_na mem self address >>= fun r => ok (withTable default 0#usize NeighbourHint.EMPTY r)

/-- `discovery.Link.drop_owed_na` does not read the ARP table and returns the one it got. -/
theorem dropOwedNa_table {M A N O N6 R6 D6 Ow OU : Type} [Inhabited N] (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f1 : Usize) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (address : U128) :
    discovery.Link.drop_owed_na mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) address = (dropOwedNaN mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 default 0#usize NeighbourHint.EMPTY f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) address >>= fun r => ok (withTable f9 f10 f11 r)) := by
  unfold dropOwedNaN
  table_free [dropOwedNaLoop_table, discovery.Link.drop_owed_na]

/-- `discovery.Link.withdraw_own` with an empty ARP table in what it returns. -/
def withdrawOwnN {M A N O N6 R6 D6 Ow OU : Type} [Inhabited N] (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (address : U128) : Result (Link M A N O N6 R6 D6 Ow OU) :=
  discovery.Link.withdraw_own mem self address >>= fun r => ok (withTable default 0#usize NeighbourHint.EMPTY r)

/-- `discovery.Link.withdraw_own` does not read the ARP table and returns the one it got. -/
theorem withdrawOwn_table {M A N O N6 R6 D6 Ow OU : Type} [Inhabited N] (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f1 : Usize) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (address : U128) :
    discovery.Link.withdraw_own mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) address = (withdrawOwnN mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 default 0#usize NeighbourHint.EMPTY f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) address >>= fun r => ok (withTable f9 f10 f11 r)) := by
  unfold withdrawOwnN
  table_free [discovery.Link.withdraw_own, nextDue_table]

/-- `discovery.Link.withdraw` with an empty ARP table in what it returns. -/
def withdrawN {M A N O N6 R6 D6 Ow OU : Type} [Inhabited N] (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (address : U128) : Result (Link M A N O N6 R6 D6 Ow OU) :=
  discovery.Link.withdraw mem self address >>= fun r => ok (withTable default 0#usize NeighbourHint.EMPTY r)

/-- `discovery.Link.withdraw` does not read the ARP table and returns the one it got. -/
theorem withdraw_table {M A N O N6 R6 D6 Ow OU : Type} [Inhabited N] (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f1 : Usize) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (address : U128) :
    discovery.Link.withdraw mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) address = (withdrawN mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 default 0#usize NeighbourHint.EMPTY f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) address >>= fun r => ok (withTable f9 f10 f11 r)) := by
  unfold withdrawN
  table_free [discovery.Link.withdraw, dropOwedNa_table, withdrawOwn_table]

/-- `discovery.Link.new_own` with an empty ARP table in what it returns. -/
def newOwnN {M A N O N6 R6 D6 Ow OU : Type} [Inhabited N] (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (now : U64) (address : U128) (anycast : Bool) : Result (nd.Own × Link M A N O N6 R6 D6 Ow OU) :=
  discovery.Link.new_own mem self now address anycast >>= fun r => ok (tableSnd default 0#usize NeighbourHint.EMPTY r)

/-- `discovery.Link.new_own` does not read the ARP table and returns the one it got. -/
theorem newOwn_table {M A N O N6 R6 D6 Ow OU : Type} [Inhabited N] (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f1 : Usize) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (now : U64) (address : U128) (anycast : Bool) :
    discovery.Link.new_own mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now address anycast = (newOwnN mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 default 0#usize NeighbourHint.EMPTY f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now address anycast >>= fun r => ok (tableSnd f9 f10 f11 r)) := by
  unfold newOwnN
  table_free [discovery.Link.new_own, schedule_table]

/-- `discovery.Link.install` with an empty ARP table in what it returns. -/
def installN {M A N O N6 R6 D6 Ow OU : Type} [Inhabited N] (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (now : U64) (address : U128) (anycast : Bool) : Result (Link M A N O N6 R6 D6 Ow OU) :=
  discovery.Link.install mem self now address anycast >>= fun r => ok (withTable default 0#usize NeighbourHint.EMPTY r)

/-- `discovery.Link.install` does not read the ARP table and returns the one it got. -/
theorem install_table {M A N O N6 R6 D6 Ow OU : Type} [Inhabited N] (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f1 : Usize) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (now : U64) (address : U128) (anycast : Bool) :
    discovery.Link.install mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now address anycast = (installN mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 default 0#usize NeighbourHint.EMPTY f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now address anycast >>= fun r => ok (withTable f9 f10 f11 r)) := by
  unfold installN
  table_free [discovery.Link.install, Link.ipv6_disabled, dropOwedNa_table, withdrawOwn_table, schedule_table, newOwn_table, oweUp_table]

/-- `discovery.Link.request` with an empty ARP table in what it returns. -/
def requestN {M A N O N6 R6 D6 Ow OU : Type} [Inhabited N] (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (now : U64) (request : fictionet_interface_packets.AddressRequest) : Result (Link M A N O N6 R6 D6 Ow OU) :=
  discovery.Link.request mem self now request >>= fun r => ok (withTable default 0#usize NeighbourHint.EMPTY r)

/-- `discovery.Link.request` does not read the ARP table and returns the one it got. -/
theorem request_table {M A N O N6 R6 D6 Ow OU : Type} [Inhabited N] (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f1 : Usize) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (now : U64) (request : fictionet_interface_packets.AddressRequest) :
    discovery.Link.request mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now request = (requestN mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 default 0#usize NeighbourHint.EMPTY f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now request >>= fun r => ok (withTable f9 f10 f11 r)) := by
  unfold requestN
  table_free [discovery.Link.request, install_table, withdraw_table]

end StackGlue.Poll.ArpTable
