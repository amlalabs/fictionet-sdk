import FictionetCoreCounted.siphash_siphash24_loop0_body
import TcpWork.Keep.Walk

/-! # Rounds of `siphash.siphash24_loop1`

One octet a round while `at + rem` is below `len`: at most
`len - (at + rem) + 1` rounds of the round's fixed cost. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_core.Counted

theorem siphash.siphash24_loop1.work (message : Slice Std.U8) (len «at» : Std.Usize)
    (last : Std.U64) (rem : Std.Usize) :
    Bounded (siphash.siphash24_loop1 message len «at» last rem)
      ((len.val - («at».val + rem.val) + 1) * siphash.siphash24_loop1.body.cost) := by
  unfold siphash.siphash24_loop1
  refine Bounded.loop (fun p : Std.U64 × Std.Usize => len.val - («at».val + p.2.val))
    (by rintro ⟨s, a⟩; exact siphash.siphash24_loop1.body.bounded message len «at» s a) ?_ (last, rem)
  rintro ⟨l, r⟩ y c h
  dsimp only at h ⊢
  unfold siphash.siphash24_loop1.body at h
  run_walk h
  all_goals obtain ⟨hy, -⟩ := Counted.run_pure_value_ok h
  all_goals keep_arith
  all_goals simp only [ControlFlow.cont.injEq, reduceCtorEq] at hy
  all_goals subst hy
  all_goals simp only
  all_goals scalar_tac

end fictionet_core.Counted
