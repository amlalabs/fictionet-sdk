import FictionetCoreCounted.endpoints_put_address_loop0_body
import TcpWork.Keep.Walk

/-! # Rounds of `endpoints.put_address_loop1`

One of the sixteen octets of an IPv6 address a round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_core.Counted

theorem endpoints.put_address_loop1.work (out : Array Std.U8 40#usize) («at» : Std.Usize)
    (a : Array Std.U8 16#usize) (i : Std.Usize) :
    Bounded (endpoints.put_address_loop1 out «at» a i)
      ((16 - i.val + 1) * endpoints.put_address_loop1.body.cost) := by
  unfold endpoints.put_address_loop1
  refine Bounded.loop (fun p : Array Std.U8 40#usize × Std.Usize => 16 - p.2.val)
    (by rintro ⟨s, j⟩; exact endpoints.put_address_loop1.body.bounded «at» a s j) ?_ (out, i)
  rintro ⟨o, j⟩ y c h
  dsimp only at h ⊢
  unfold endpoints.put_address_loop1.body at h
  run_walk h
  all_goals obtain ⟨hy, -⟩ := Counted.run_pure_value_ok h
  all_goals keep_arith
  all_goals simp only [ControlFlow.cont.injEq, reduceCtorEq] at hy
  all_goals subst hy
  all_goals simp only
  all_goals scalar_tac

end fictionet_core.Counted
