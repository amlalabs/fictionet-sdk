import FictionetCoreCounted.siphash_siphash24_loop0_body
import TcpWork.Keep.Walk

/-! # Rounds of `siphash.siphash24_loop0`

One eight-octet block a round, from `at` up to `full`: at most
`full - at + 1` rounds of the round's fixed cost. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_core.Counted

theorem siphash.siphash24_loop0.work (message : Slice Std.U8) (state : siphash.State)
    (full «at» : Std.Usize) :
    Bounded (siphash.siphash24_loop0 message state full «at»)
      ((full.val - «at».val + 1) * siphash.siphash24_loop0.body.cost) := by
  unfold siphash.siphash24_loop0
  refine Bounded.loop (fun p : siphash.State × Std.Usize => full.val - p.2.val)
    (by rintro ⟨s, a⟩; exact siphash.siphash24_loop0.body.bounded message full s a) ?_ (state, «at»)
  rintro ⟨s, a⟩ y c h
  dsimp only at h ⊢
  unfold siphash.siphash24_loop0.body at h
  run_walk h
  all_goals obtain ⟨hy, -⟩ := Counted.run_pure_value_ok h
  all_goals keep_arith
  all_goals simp only [ControlFlow.cont.injEq, reduceCtorEq] at hy
  all_goals subst hy
  all_goals simp only
  all_goals scalar_tac

end fictionet_core.Counted
