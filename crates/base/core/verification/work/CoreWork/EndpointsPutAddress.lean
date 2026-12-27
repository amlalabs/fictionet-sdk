import FictionetCoreCounted.endpoints_put_address_loop0_body
import CoreProofs.Lemmas.CountedBound

/-! # The work of `endpoints.put_address`

An address's octets copied one a round: 4 rounds for IPv4, 16 for IPv6. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace CoreWork

theorem put_address_loop0_dec («at» : Usize) (a : Array U8 4#usize) :
    ∀ (x y : Array U8 40#usize × Usize) (c : Nat),
      ((fun (p : Array U8 40#usize × Usize) =>
        match p with
        | (out1, i1) => fictionet_core.Counted.endpoints.put_address_loop0.body «at» a out1 i1)
        x).run = ok (ControlFlow.cont y, c) → 4 - y.2.val < 4 - x.2.val := by
  intro x y c h
  obtain ⟨o, i⟩ := x
  dsimp only at h
  unfold fictionet_core.Counted.endpoints.put_address_loop0.body at h
  run_walk h
  all_goals first
    | (obtain ⟨hy, -⟩ := Counted.run_pure_ok ‹_›; cases hy; done)
    | (obtain ⟨hy, -⟩ := Counted.run_pure_ok ‹_›; cases hy; bound_prep; scalar_tac)

theorem put_address_loop1_dec («at» : Usize) (a : Array U8 16#usize) :
    ∀ (x y : Array U8 40#usize × Usize) (c : Nat),
      ((fun (p : Array U8 40#usize × Usize) =>
        match p with
        | (out1, i1) => fictionet_core.Counted.endpoints.put_address_loop1.body «at» a out1 i1)
        x).run = ok (ControlFlow.cont y, c) → 16 - y.2.val < 16 - x.2.val := by
  intro x y c h
  obtain ⟨o, i⟩ := x
  dsimp only at h
  unfold fictionet_core.Counted.endpoints.put_address_loop1.body at h
  run_walk h
  all_goals first
    | (obtain ⟨hy, -⟩ := Counted.run_pure_ok ‹_›; cases hy; done)
    | (obtain ⟨hy, -⟩ := Counted.run_pure_ok ‹_›; cases hy; bound_prep; scalar_tac)

end CoreWork

namespace fictionet_core.Counted

theorem endpoints.put_address_loop0_rounds_le (out : Array U8 40#usize) («at» : Usize)
    (a : Array U8 4#usize) (i : Usize) :
    Bounded (endpoints.put_address_loop0 out «at» a i)
      ((4 - i.val + 1) * endpoints.put_address_loop0.body.cost) := by
  unfold endpoints.put_address_loop0
  exact Bounded.loop (fun p => 4 - p.2.val)
    (fun ⟨o, j⟩ => endpoints.put_address_loop0.body.bounded «at» a o j)
    (CoreWork.put_address_loop0_dec «at» a) (out, i)

theorem endpoints.put_address_loop1_rounds_le (out : Array U8 40#usize) («at» : Usize)
    (a : Array U8 16#usize) (i : Usize) :
    Bounded (endpoints.put_address_loop1 out «at» a i)
      ((16 - i.val + 1) * endpoints.put_address_loop1.body.cost) := by
  unfold endpoints.put_address_loop1
  exact Bounded.loop (fun p => 16 - p.2.val)
    (fun ⟨o, j⟩ => endpoints.put_address_loop1.body.bounded «at» a o j)
    (CoreWork.put_address_loop1_dec «at» a) (out, i)

end fictionet_core.Counted

counted_work fictionet_core.Counted.endpoints.put_address
