import LinkLayer.Effect.ReceiveLimit.TimersBase

/-! # The owed ARP frames of a withdrawn address dropped: no read of the receive limit

See `TimersBase.lean`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link LinkMarkFree

set_option autoImplicit false

namespace LinkReceiveLimit

/-- `Link.drop_owed_arp_loop` with the receive limit zero in what it returns. -/
def dropOwedArpLoopN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (address : U32) (size : Usize) (k : Usize) : Result (Row M A N O N6 R6 D6 Ow OU) :=
  Link.drop_owed_arp_loop mem self address size k >>= fun r => ok (limitRow 0#usize r)

/-- `Link.drop_owed_arp_loop` does not read the receive limit and returns the one it got. -/
theorem dropOwedArpLoop_limit_meas {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (address : U32) (size : Usize) :
    ∀ (n : Nat) (k : Usize) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize), f17.val + (Usize.max - k.val) ≤ n →
      Link.drop_owed_arp_loop mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) address size k = (dropOwedArpLoopN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) address size k >>= fun r => ok (limitRow d r)) := by
  intro n
  induction n with
  | zero =>
    intro k f0 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 d hm
    conv_lhs => rw [Link.drop_owed_arp_loop]
    conv_rhs => rw [dropOwedArpLoopN, Link.drop_owed_arp_loop]
    have hlt : ¬ (k < f17) := by scalar_tac
    limit_free [hlt]
  | succ n ih =>
    intro k f0 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 d hm
    conv_lhs => rw [Link.drop_owed_arp_loop]
    conv_rhs => rw [dropOwedArpLoopN, Link.drop_owed_arp_loop]
    by_cases hlt : k < f17
    · obtain ⟨k1, hk1, hk1v⟩ := Library.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.sub_spec (x := f17) (y := 1#usize) (by scalar_tac))
      have ihs : ∀ (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize), Link.drop_owed_arp_loop mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) address size k1 = (dropOwedArpLoopN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) address size k1 >>= fun r => ok (limitRow d r)) :=
        fun f0 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 d => ih k1 f0 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 d (by scalar_tac)
      have ihp : ∀ (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize), Link.drop_owed_arp_loop mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 i1 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) address size k = (dropOwedArpLoopN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 i1 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) address size k >>= fun r => ok (limitRow d r)) :=
        fun f0 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 d => ih k f0 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 i1 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 d (by scalar_tac)
      limit_free [Link.pop_owed, hlt, hk1, hi1, ihs, ihp]
    · limit_free [hlt]

/-- `Link.drop_owed_arp_loop` does not read the receive limit and returns the one it got. -/
theorem dropOwedArpLoop_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize) (address : U32) (size : Usize) (k : Usize) :
    Link.drop_owed_arp_loop mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) address size k = (dropOwedArpLoopN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) address size k >>= fun r => ok (limitRow d r)) :=
  dropOwedArpLoop_limit_meas mem address size _ k f0 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 d (le_refl _)

/-- `Link.drop_owed_arp` with the receive limit zero in what it returns. -/
def dropOwedArpN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (address : U32) : Result (Link M A N O N6 R6 D6 Ow OU) :=
  Link.drop_owed_arp mem self address >>= fun r => ok (withLimit 0#usize r)

/-- `Link.drop_owed_arp` does not read the receive limit and returns the one it got. -/
theorem dropOwedArp_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize) (address : U32) :
    Link.drop_owed_arp mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) address = (dropOwedArpN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) address >>= fun r => ok (withLimit d r)) := by
  unfold dropOwedArpN
  limit_free [dropOwedArpLoop_limit, Link.drop_owed_arp]

end LinkReceiveLimit
