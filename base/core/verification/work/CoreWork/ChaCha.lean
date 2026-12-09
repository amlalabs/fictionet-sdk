import FictionetCoreCounted.entropy_ChaCha20_Insts_Fictionet_coreEntropyGenerator_block_loop0_body
import CoreProofs.Lemmas.CountedBound

/-! # The work of a ChaCha20 block

`block` loads the key (8 rounds), runs the 10 double rounds and writes the
64 octets out (16 rounds): its work is a numeral. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace CoreWork

/-- What a counted run answers, from the `pure` that ends it. -/
macro "run_close" : tactic => `(tactic| first
  | (obtain ⟨hy, -⟩ := Counted.run_pure_ok ‹_›; cases hy; done)
  | (obtain ⟨hy, -⟩ := Counted.run_pure_ok ‹_›; cases hy; bound_prep; scalar_tac))

theorem block_loop0_dec (seed : Array U8 32#usize) :
    ∀ (x y : Array U32 16#usize × Usize) (c : Nat),
      ((fun (p : Array U32 16#usize × Usize) =>
        match p with | (init1, i1) => fictionet_core.Counted.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop0.body seed init1 i1) x).run =
        ok (ControlFlow.cont y, c) → 8 - y.2.val < 8 - x.2.val := by
  intro x y c h
  obtain ⟨init, i⟩ := x
  dsimp only at h
  unfold fictionet_core.Counted.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop0.body at h
  run_walk h
  all_goals run_close

theorem block_loop1_dec :
    ∀ (x y : Array U32 16#usize × I32) (c : Nat),
      ((fun (p : Array U32 16#usize × I32) =>
        match p with | (s1, r1) => fictionet_core.Counted.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop1.body s1 r1) x).run =
        ok (ControlFlow.cont y, c) → (10 - y.2.val).toNat < (10 - x.2.val).toNat := by
  intro x y c h
  obtain ⟨st, r⟩ := x
  dsimp only at h
  unfold fictionet_core.Counted.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop1.body at h
  run_walk h
  all_goals run_close

theorem block_loop2_dec (init state : Array U32 16#usize) :
    ∀ (x y : Array U8 64#usize × Usize) (c : Nat),
      ((fun (p : Array U8 64#usize × Usize) =>
        match p with | (o1, i1) => fictionet_core.Counted.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop2.body init state o1 i1) x).run =
        ok (ControlFlow.cont y, c) → 16 - y.2.val < 16 - x.2.val := by
  intro x y c h
  obtain ⟨o, i⟩ := x
  dsimp only at h
  unfold fictionet_core.Counted.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop2.body at h
  run_walk h
  all_goals run_close

end CoreWork

namespace fictionet_core.Counted.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator

theorem block_loop0_rounds_le (seed : Array U8 32#usize) (init : Array U32 16#usize) (i : Usize) :
    Bounded (block_loop0 seed init i) ((8 - i.val + 1) * block_loop0.body.cost) := by
  unfold block_loop0
  exact Bounded.loop (fun p => 8 - p.2.val) (fun ⟨a, b⟩ => block_loop0.body.bounded seed a b)
    (CoreWork.block_loop0_dec seed) (init, i)

theorem block_loop1_rounds_le (state : Array U32 16#usize) (round : I32) :
    Bounded (block_loop1 state round) (((10 - round.val).toNat + 1) * block_loop1.body.cost) := by
  unfold block_loop1
  exact Bounded.loop (fun p => (10 - p.2.val).toNat) (fun ⟨a, b⟩ => block_loop1.body.bounded a b)
    CoreWork.block_loop1_dec (state, round)

theorem block_loop2_rounds_le (init state : Array U32 16#usize) (out : Array U8 64#usize)
    (i : Usize) :
    Bounded (block_loop2 init state out i) ((16 - i.val + 1) * block_loop2.body.cost) := by
  unfold block_loop2
  exact Bounded.loop (fun p => 16 - p.2.val)
    (fun ⟨a, b⟩ => block_loop2.body.bounded init state a b)
    (CoreWork.block_loop2_dec init state) (out, i)

end fictionet_core.Counted.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator

counted_cost fictionet_core.Counted.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block

#print fictionet_core.Counted.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block.cost
