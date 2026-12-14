import LinkLayer.Effect.MarkFree.Base
import LinkLayer.Effect.MarkFree.DeferredBefore

/-! # `discovery.Link.resolve_owed_na_loop` reads no deferral mark

See `MarkFree/Base.lean`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkMarkFree

/-- `discovery.Link.resolve_owed_na_loop` with the deferral mark cleared on what it returns. -/
def resolveOwedNaLoopN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (now : U64) (destination : U128) (link : Array U8 6#usize) (size : Usize) (k : Usize) : Result (Row M A N O N6 R6 D6 Ow OU) :=
  discovery.Link.resolve_owed_na_loop mem self now destination link size k >>= fun r => ok (markRow .Never r)

/-- `discovery.Link.resolve_owed_na_loop` is mark-free. -/
theorem resolveOwedNaLoop_mark_meas {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (now : U64) (destination : U128) (link : Array U8 6#usize) (size : Usize) :
    ∀ (n : Nat) (k : Usize) (f0 : Medium) (f1 : Usize) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f26 : When) (f27 : When) (d : When), f17.val + (Usize.max - k.val) ≤ n →
      discovery.Link.resolve_owed_na_loop mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 d f26 f27) now destination link size k = (resolveOwedNaLoopN mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 .Never f26 f27) now destination link size k >>= fun r => ok (markRow d r)) := by
  intro n
  induction n with
  | zero =>
    intro k f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f26 f27 d hm
    conv_lhs => rw [discovery.Link.resolve_owed_na_loop]
    conv_rhs => rw [resolveOwedNaLoopN, discovery.Link.resolve_owed_na_loop]
    have hlt : ¬ (k < f17) := by scalar_tac
    mark_free [deferredBefore_mark, hlt]
  | succ n ih =>
    intro k f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f26 f27 d hm
    conv_lhs => rw [discovery.Link.resolve_owed_na_loop]
    conv_rhs => rw [resolveOwedNaLoopN, discovery.Link.resolve_owed_na_loop]
    by_cases hlt : k < f17
    · obtain ⟨k1, hk1, hk1v⟩ := Library.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.sub_spec (x := f17) (y := 1#usize) (by scalar_tac))
      have ihs : ∀ (f0 : Medium) (f1 : Usize) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f26 : When) (f27 : When) (d : When), discovery.Link.resolve_owed_na_loop mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 d f26 f27) now destination link size k1 = (resolveOwedNaLoopN mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 .Never f26 f27) now destination link size k1 >>= fun r => ok (markRow d r)) :=
        fun f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f18 f19 f20 f21 f22 f23 f24 f26 f27 d => ih k1 f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f26 f27 d (by scalar_tac)
      have ihp : ∀ (f0 : Medium) (f1 : Usize) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f26 : When) (f27 : When) (d : When), discovery.Link.resolve_owed_na_loop mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 i1 f18 f19 f20 f21 f22 f23 f24 d f26 f27) now destination link size k = (resolveOwedNaLoopN mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 i1 f18 f19 f20 f21 f22 f23 f24 .Never f26 f27) now destination link size k >>= fun r => ok (markRow d r)) :=
        fun f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f18 f19 f20 f21 f22 f23 f24 f26 f27 d => ih k f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 i1 f18 f19 f20 f21 f22 f23 f24 f26 f27 d (by scalar_tac)
      mark_free [deferredBefore_mark, Link.pop_owed, hlt, hk1, hi1, ihs, ihp]
    · mark_free [deferredBefore_mark, hlt]

/-- `discovery.Link.resolve_owed_na_loop` is mark-free. -/
theorem resolveOwedNaLoop_mark {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f1 : Usize) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f26 : When) (f27 : When) (d : When) (now : U64) (destination : U128) (link : Array U8 6#usize) (size : Usize) (k : Usize) :
    discovery.Link.resolve_owed_na_loop mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 d f26 f27) now destination link size k = (resolveOwedNaLoopN mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 .Never f26 f27) now destination link size k >>= fun r => ok (markRow d r)) :=
  resolveOwedNaLoop_mark_meas mem now destination link size _ k f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f26 f27 d (le_refl _)

end LinkMarkFree
