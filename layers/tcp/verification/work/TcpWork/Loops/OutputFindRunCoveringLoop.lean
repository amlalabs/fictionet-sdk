import FictionetLayerTcpCounted.output_find_run_covering_loop
import CoreProofs.Lemmas.CountedBound

/-! # Rounds of `output.find_run_covering_loop`

A binary search: each round at least halves `hi - lo`, so a range below
`2 ^ k` takes at most `k` rounds of `1` step, and a range `n` at most
`log2 n + 1`. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem output.find_run_covering_loop_rounds_pow (rows : Slice assemble.Run) (pos : Std.U64)
    (k : Nat) : ∀ lo hi : Std.Usize, hi.val - lo.val < 2 ^ k →
      Bounded (output.find_run_covering_loop rows pos lo hi) (k * 1) := by
  induction k with
  | zero =>
    intro lo hi range
    simp only [Nat.pow_zero] at range
    rw [output.find_run_covering_loop]
    bound_done
  | succ k ih =>
    intro lo hi range
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have half : ∀ a c : Std.Usize, a / 2#usize = ok c → c.val = a.val / 2 := by
      intro a c h
      obtain ⟨z, hz, hzv⟩ := UScalar.div_spec a (y := 2#usize) (by simp)
      rw [hz, ok.injEq] at h
      subst h
      simpa using hzv
    rw [Nat.add_mul, Nat.one_mul, output.find_run_covering_loop]
    bound_done

theorem output.find_run_covering_loop_rounds_le (rows : Slice assemble.Run) (pos : Std.U64)
    (lo hi : Std.Usize) :
    Bounded (output.find_run_covering_loop rows pos lo hi) ((Nat.log2 (hi.val - lo.val) + 1) * 1) :=
  output.find_run_covering_loop_rounds_pow rows pos _ lo hi Nat.lt_log2_self

end fictionet_layer_tcp.Counted
