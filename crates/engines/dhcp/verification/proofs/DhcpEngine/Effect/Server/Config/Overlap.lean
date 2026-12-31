import FictionetEngineDhcp

/-! # `config::overlap`, the one place proofs read it

`overlap a b`: either pool's subnet number lies on the other pool.

Form: straight-line (one outcome). `overlap_eq` is its equation lemma;
`overlap_false` reads it. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- The effect lemma of `config::overlap`. -/
theorem overlap_eq (a b : server.config.PoolRow) :
    server.config.overlap a b =
      ok (decide (a.network &&& b.mask = b.network) || decide (b.network &&& a.mask = a.network)) :=
          by
  simp only [server.config.overlap, lift, bind_ok]

/-- Two pools `overlap` does not join: neither subnet number lies on the other pool. -/
theorem overlap_false {a b : server.config.PoolRow} (h : server.config.overlap a b = ok false) :
    a.network &&& b.mask ≠ b.network ∧ b.network &&& a.mask ≠ a.network := by
  rw [overlap_eq, ok.injEq, Bool.or_eq_false_iff, decide_eq_false_iff_not,
    decide_eq_false_iff_not] at h
  exact h

end DhcpServerEffect
