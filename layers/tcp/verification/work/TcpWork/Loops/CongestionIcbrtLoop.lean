import FictionetLayerTcpCounted.congestion_icbrt_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Rounds of `congestion.icbrt_loop`

A bisection of `[lo, hi)` while `lo + 1 < hi`: each round takes the upper or
the lower half, so a range of at most `2 ^ k` takes at most `k` rounds, one
step each. A `u64` range is at most `2 ^ 64`. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem congestion.icbrt_loop_rounds_pow (n : Std.U64) (k : Nat) :
    ∀ (lo hi : Std.U64), hi.val - lo.val ≤ 2 ^ k → Bounded (congestion.icbrt_loop n lo hi) k := by
  induction k with
  | zero =>
    intro lo hi hd
    simp only [Nat.pow_zero] at hd
    rw [congestion.icbrt_loop]
    bound_done
  | succ k ih =>
    intro lo hi hd
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    have IH1 : ∀ i1 i2 mid, hi - lo = ok i1 → i1 / 2#u64 = ok i2 → lo + i2 = ok mid →
        Bounded (congestion.icbrt_loop n mid hi) k := by
      intro i1 i2 mid h1 h2 hm
      apply ih
      have e1 := Counted.uscalar_sub_ok h1
      obtain ⟨q, hq, hqv⟩ := Library.ok_of_spec (U64.div_spec i1 (y := 2#u64) (by simp))
      rw [hq] at h2
      simp only [ok.injEq] at h2
      subst h2
      have em := Counted.uscalar_add_ok hm
      scalar_tac
    have IH2 : ∀ i1 i2 mid, hi - lo = ok i1 → i1 / 2#u64 = ok i2 → lo + i2 = ok mid →
        Bounded (congestion.icbrt_loop n lo mid) k := by
      intro i1 i2 mid h1 h2 hm
      apply ih
      have e1 := Counted.uscalar_sub_ok h1
      obtain ⟨q, hq, hqv⟩ := Library.ok_of_spec (U64.div_spec i1 (y := 2#u64) (by simp))
      rw [hq] at h2
      simp only [ok.injEq] at h2
      subst h2
      have em := Counted.uscalar_add_ok hm
      scalar_tac
    clear ih
    rw [congestion.icbrt_loop]
    bound_done

/-- At most `64` rounds over any `u64` range. -/
theorem congestion.icbrt_loop_rounds_le (n : Std.U64) (lo hi : Std.U64) :
    Bounded (congestion.icbrt_loop n lo hi) 64 :=
  congestion.icbrt_loop_rounds_pow n 64 lo hi (by scalar_tac)

end fictionet_layer_tcp.Counted
