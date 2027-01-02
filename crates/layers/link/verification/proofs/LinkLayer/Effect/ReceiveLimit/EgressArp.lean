import LinkLayer.Effect.LoopCongr
import LinkLayer.Effect.ReceiveLimit.TimersBase
import LinkLayer.Effect.ReceiveLimit.TimersNotices

/-! # The ARP requests still wanted or failed: no read of the receive limit

See `TimersBase.lean`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link LinkMarkFree

set_option autoImplicit false

namespace LinkReceiveLimit

open LinkLayerTop (limited)
unseal limited

/-- `Link.next_arp_loop` with the receive limit zero in its arguments. -/
def nextArpLoopN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (y0 : Medium) (y2 : U32) (y3 : Array U8 6#usize) (y4 : A) (y5 : Usize) (y6 : A) (y7 : Usize) (y8 : Usize) (y9 : N) (y10 : Usize) (y11 : NeighbourHint) (y12 : U64) (y13 : U64) (y14 : nd.Nd M A N O N6 R6 D6 Ow OU) (y15 : Ow) (y16 : Usize) (y17 : Usize) (y18 : OU) (y19 : Usize) (y20 : Usize) (y21 : Usize) (y22 : U64) (y23 : U64) (y24 : U64) (y25 : When) (y26 : When) (y27 : When) (y28 : Usize) (y29 : U64) (y30 : Usize) : Result U64 :=
  Link.next_arp_loop mem y0 0#usize y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30

theorem nextArpLoop_limit_meas {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (y28 : Usize) :
    ∀ (k : Nat) (y30 : Usize) (y0 : Medium) (y1 : Usize) (y2 : U32) (y3 : Array U8 6#usize) (y4 : A) (y5 : Usize) (y6 : A) (y7 : Usize) (y8 : Usize) (y9 : N) (y10 : Usize) (y11 : NeighbourHint) (y12 : U64) (y13 : U64) (y14 : nd.Nd M A N O N6 R6 D6 Ow OU) (y15 : Ow) (y16 : Usize) (y17 : Usize) (y18 : OU) (y19 : Usize) (y20 : Usize) (y21 : Usize) (y22 : U64) (y23 : U64) (y24 : U64) (y25 : When) (y26 : When) (y27 : When) (y29 : U64), Usize.max - y30.val ≤ k →
      Link.next_arp_loop mem y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 = nextArpLoopN mem y0 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 := by
  intro k
  induction k with
  | zero =>
    intro y30 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y29 hm
    conv_lhs => rw [Link.next_arp_loop]
    conv_rhs => rw [nextArpLoopN, Link.next_arp_loop]
    have hno : ∀ i : Usize, ¬ (y30 < i) := fun i hi => by scalar_tac
    limit_free [Link.ready_at, hno]
  | succ k ih =>
    intro y30 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y29 hm
    conv_lhs => rw [Link.next_arp_loop]
    conv_rhs => rw [nextArpLoopN, Link.next_arp_loop]
    by_cases hlt : y30.val < Usize.max
    · obtain ⟨next, step, after⟩ := Library.ok_of_spec (Usize.add_spec (x := y30) (y := 1#usize) (by scalar_tac))
      have rest : ∀ (y0 : Medium) (y1 : Usize) (y2 : U32) (y3 : Array U8 6#usize) (y4 : A) (y5 : Usize) (y6 : A) (y7 : Usize) (y8 : Usize) (y9 : N) (y10 : Usize) (y11 : NeighbourHint) (y12 : U64) (y13 : U64) (y14 : nd.Nd M A N O N6 R6 D6 Ow OU) (y15 : Ow) (y16 : Usize) (y17 : Usize) (y18 : OU) (y19 : Usize) (y20 : Usize) (y21 : Usize) (y22 : U64) (y23 : U64) (y24 : U64) (y25 : When) (y26 : When) (y27 : When) (y29 : U64), Link.next_arp_loop mem y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 next = nextArpLoopN mem y0 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 next :=
        fun y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y29 => ih next y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y29 (by scalar_tac)
      limit_free [Link.ready_at, step, rest]
    · have hno : ∀ i : Usize, ¬ (y30 < i) := fun i hi => hlt (by scalar_tac)
      limit_free [Link.ready_at, hno]

/-- `Link.next_arp_loop` reads no receive limit. -/
theorem nextArpLoop_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (y0 : Medium) (y1 : Usize) (y2 : U32) (y3 : Array U8 6#usize) (y4 : A) (y5 : Usize) (y6 : A) (y7 : Usize) (y8 : Usize) (y9 : N) (y10 : Usize) (y11 : NeighbourHint) (y12 : U64) (y13 : U64) (y14 : nd.Nd M A N O N6 R6 D6 Ow OU) (y15 : Ow) (y16 : Usize) (y17 : Usize) (y18 : OU) (y19 : Usize) (y20 : Usize) (y21 : Usize) (y22 : U64) (y23 : U64) (y24 : U64) (y25 : When) (y26 : When) (y27 : When) (y28 : Usize) (y29 : U64) (y30 : Usize) :
    Link.next_arp_loop mem y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 = nextArpLoopN mem y0 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 := by
  exact nextArpLoop_limit_meas mem y28 _ y30 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y29 (le_refl _)

/-- `Link.next_arp` on the link: it reads no receive limit. -/
def nextArpN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) : Result U64 :=
  Link.next_arp mem self

/-- `Link.next_arp` reads no receive limit. -/
theorem nextArp_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize) :
    Link.next_arp mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) = nextArpN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27)  := by
  unfold nextArpN
  limit_free [Link.next_arp, Link.neighbours_len, nextArpLoop_limit]

/-- `Link.first_free_loop` on the link: it reads no receive limit. -/
def firstFreeLoopN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (now : U64) (count : Usize) (slot : Usize) : Result Usize :=
  Link.first_free_loop mem self now count slot

theorem firstFreeLoop_limit_meas {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (now : U64) (count : Usize) :
    ∀ (k : Nat) (slot : Usize) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize), Usize.max - slot.val ≤ k →
      Link.first_free_loop mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now count slot = firstFreeLoopN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now count slot := by
  intro k
  induction k with
  | zero =>
    intro slot f0 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 d hm
    conv_lhs => rw [Link.first_free_loop]
    conv_rhs => rw [firstFreeLoopN, Link.first_free_loop]
    have hno : ∀ i : Usize, ¬ (slot < i) := fun i hi => by scalar_tac
    limit_free [Link.free, Link.held, hno]
  | succ k ih =>
    intro slot f0 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 d hm
    conv_lhs => rw [Link.first_free_loop]
    conv_rhs => rw [firstFreeLoopN, Link.first_free_loop]
    by_cases hlt : slot.val < Usize.max
    · obtain ⟨next, step, after⟩ := Library.ok_of_spec (Usize.add_spec (x := slot) (y := 1#usize) (by scalar_tac))
      have rest : ∀ (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize), Link.first_free_loop mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now count next = firstFreeLoopN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now count next :=
        fun f0 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 d => ih next f0 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 d (by scalar_tac)
      limit_free [Link.free, Link.held, step, rest]
    · have hno : ∀ i : Usize, ¬ (slot < i) := fun i hi => hlt (by scalar_tac)
      limit_free [Link.free, Link.held, hno]

/-- `Link.first_free_loop` does not read the receive limit. -/
theorem firstFreeLoop_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize) (now : U64) (count : Usize) (slot : Usize) :
    Link.first_free_loop mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now count slot = firstFreeLoopN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now count slot := by
  exact firstFreeLoop_limit_meas mem now count _ slot f0 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 d (le_refl _)

/-- `Link.free_place` on the link: it reads no receive limit. -/
def freePlaceN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (now : U64) : Result Usize :=
  Link.free_place mem self now

/-- `Link.free_place` reads no receive limit. -/
theorem freePlace_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize) (now : U64) :
    Link.free_place mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now = freePlaceN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now := by
  unfold freePlaceN
  limit_free [Link.free_place, Link.first_empty, Link.first_free, Link.neighbours_len, firstFreeLoop_limit]

/-- `Link.fail_due_arp_loop` with the receive limit zero in what it returns. -/
def failDueArpLoopN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (now : U64) (slot : Usize) : Result (Link M A N O N6 R6 D6 Ow OU) :=
  Link.fail_due_arp_loop mem self now slot >>= fun r => ok (limited 0#usize r)

theorem failDueArpLoop_limit_meas {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (now : U64) :
    ∀ (k : Nat) (slot : Usize) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize), Usize.max - slot.val ≤ k →
      Link.fail_due_arp_loop mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now slot = (failDueArpLoopN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now slot >>= fun r => ok (limited d r)) := by
  intro k
  induction k with
  | zero =>
    intro slot f0 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 d hm
    conv_lhs => rw [Link.fail_due_arp_loop]
    conv_rhs => rw [failDueArpLoopN, Link.fail_due_arp_loop]
    have hno : ∀ i : Usize, ¬ (slot < i) := fun i hi => by scalar_tac
    limit_free [Link.neighbours_len, upCapacity_limit, queueUp_limit, hno]
  | succ k ih =>
    intro slot f0 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 d hm
    conv_lhs => rw [Link.fail_due_arp_loop]
    conv_rhs => rw [failDueArpLoopN, Link.fail_due_arp_loop]
    by_cases hlt : slot.val < Usize.max
    · obtain ⟨next, step, after⟩ := Library.ok_of_spec (Usize.add_spec (x := slot) (y := 1#usize) (by scalar_tac))
      have rest : ∀ (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize), Link.fail_due_arp_loop mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now next = (failDueArpLoopN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now next >>= fun r => ok (limited d r)) :=
        fun f0 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 d => ih next f0 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 d (by scalar_tac)
      limit_free [Link.neighbours_len, upCapacity_limit, queueUp_limit, step, rest]
    · have hno : ∀ i : Usize, ¬ (slot < i) := fun i hi => hlt (by scalar_tac)
      limit_free [Link.neighbours_len, upCapacity_limit, queueUp_limit, hno]

/-- `Link.fail_due_arp_loop` does not read the receive limit and returns the one it got. -/
theorem failDueArpLoop_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize) (now : U64) (slot : Usize) :
    Link.fail_due_arp_loop mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now slot = (failDueArpLoopN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now slot >>= fun r => ok (limited d r)) := by
  exact failDueArpLoop_limit_meas mem now _ slot f0 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 d (le_refl _)

/-- `Link.wanted` on the link: it reads no receive limit. -/
def wantedN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (now : U64) : Result Usize :=
  Link.wanted mem self now

/-- `Link.wanted` reads no receive limit. -/
theorem wanted_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize) (now : U64) :
    Link.wanted mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now = wantedN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now := by
  unfold wantedN Link.wanted
  refine bind_congr' fun count => ite_congr' (fun _ => rfl) fun _ => ?_
  refine LinkEffect.loop_congr count
    (f := fun place next => Link.wanted_loop mem f0 d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ now count next place)
    (g := fun place next => Link.wanted_loop mem f0 0#usize _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ now count next place)
    ?_ ?_ 0#usize count
  · intro place next past
    conv_lhs => rw [Link.wanted_loop, ite_eq_right past]
    conv_rhs => rw [Link.wanted_loop, ite_eq_right past]
  · intro place place1 next _ inc rest
    conv_lhs => rw [Link.wanted_loop]
    conv_rhs => rw [Link.wanted_loop]
    limit_free [Link.ready_at, inc, rest]

/-- `Link.request_header` with the receive limit zero in what it returns. -/
def requestHeaderN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) : Result (Option (fictionet_core.layer.Header fictionet_interface_frames.Device) × Link M A N O N6 R6 D6 Ow OU) :=
  Link.request_header mem self >>= fun r => ok (limitSnd 0#usize r)

/-- `Link.request_header` does not read the receive limit and returns the one it got. -/
theorem requestHeader_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize) :
    Link.request_header mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) = (requestHeaderN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) >>= fun r => ok (limitSnd d r)) := by
  unfold requestHeaderN
  limit_free [Link.request_header, Link.fail_due_arp, wanted_limit, Link.neighbours_len, failDueArpLoop_limit,
    nextArp_limit, freePlace_limit]

end LinkReceiveLimit
