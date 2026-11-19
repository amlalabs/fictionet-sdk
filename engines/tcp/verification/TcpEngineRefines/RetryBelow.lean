import TcpEngineRefines.Basic
import TcpEngineSpec.RetryBelow

/-! # The translated retry-duration comparison is the spec's `retryBelow`

RFC 9293 section 3.8.3. `control::retry_below` (`engines/tcp/src/control.rs`)
compares the time `count` retransmissions take with a bound, adding one
backed-off RTO at a time in 128 bits. `retry_below_spec`: for every RTO,
ceiling, count and bound, it returns `TcpSpec.retryBelow` of the spec's
estimator, which `TcpSpec.retryBelow_eq` proves is the spec's
`retryDuration r count < bound`. No machine operation overflows: the first
test saturates the partial sum, the sum stays below the bound (below
`2^64`), and a term is doubled only once it is below the bound. The RTO is
any 128-bit value.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open fictionet_engine_tcp

namespace TcpEngineRefines

local macro "tomega" : tactic => `(tactic| ((try simp only [TcpSpec.Tick] at *) <;> omega))

/-- The value `bound_rto_wide` computes. -/
theorem bound_rto_wide_post (ceiling : Option U64) (x : U128) :
    control.bound_rto_wide ceiling x ⦃ y => y.val = (match ceiling with
      | none => max 1000 x.val
      | some cap => min (max 60000 cap.val) (max 1000 x.val)) ⦄ := by
  unfold control.bound_rto_wide
  cases ceiling <;> repeat' split
  all_goals simp
  all_goals (repeat' split) <;> simp_all
  all_goals scalar_tac

theorem bound_rto_wide_val (ceiling : Option U64) (x : U128) :
    ∃ y, control.bound_rto_wide ceiling x = ok y ∧ y.val = (match ceiling with
      | none => max 1000 x.val
      | some cap => min (max 60000 cap.val) (max 1000 x.val)) :=
  TableProofs.ok_of_spec (bound_rto_wide_post ceiling x)

/-- RFC 6298 sections 2.4 and 2.5: `bound_rto_wide` is `TcpSpec.boundRto`. -/
theorem bound_rto_wide_spec (ceiling : Option U64) (x : U128) (r : TcpSpec.Rtt)
    (hc : r.ceiling = ceiling.map (·.val)) :
    ∃ y, control.bound_rto_wide ceiling x = ok y ∧ y.val = TcpSpec.boundRto r x.val := by
  obtain ⟨y, hy, hv⟩ := bound_rto_wide_val ceiling x
  refine ⟨y, hy, ?_⟩
  rw [hv]
  unfold TcpSpec.boundRto
  rw [hc]
  cases ceiling <;> rfl

theorem boundRto_le (r : TcpSpec.Rtt) (x : Nat) : TcpSpec.boundRto r x ≤ max 1000 x := by
  unfold TcpSpec.boundRto
  cases r.ceiling <;> simp only <;> tomega

theorem boundRto_ge (r : TcpSpec.Rtt) (x : Nat) : 1000 ≤ TcpSpec.boundRto r x := by
  unfold TcpSpec.boundRto
  cases r.ceiling <;> simp only <;> tomega

/-- The loop of `retry_below` is `TcpSpec.retryBelowFrom`, term for term:
the same early exit once the partial sum reaches the bound, and the same
answer at once when the backoff stops growing. -/
theorem retry_below_loop_spec (ceiling : Option U64) (bound : U128) (hb : bound.val < 2 ^ 64) :
    ∀ (left : Nat) (r : TcpSpec.Rtt) (sum current : U128) (l : U64),
      r.ceiling = ceiling.map (·.val) → l.val = left → current.val = r.rto →
      sum.val ≤ bound.val →
      control.retry_below_loop ceiling bound sum current l =
        ok (TcpSpec.retryBelowFrom r sum.val bound.val left) := by
  intro left
  induction left with
  | zero =>
    intro r sum current l hc hl hcur hs
    unfold control.retry_below_loop
    have : ¬(l > 0#u64) := by scalar_tac
    simp only [this, ↓reduceIte, TcpSpec.retryBelowFrom]
    congr 1
  | succ left ih =>
    intro r sum current l hc hl hcur hs
    unfold control.retry_below_loop
    have lpos : l > 0#u64 := by scalar_tac
    -- The partial sum saturates: past the bound it answers as the exact sum would.
    have hiv := core.num.U128.saturating_add_val_eq sum current
    have umax : UScalar.max .U128 = 2 ^ 128 - 1 := by
      simp only [UScalar.max, UScalarTy.numBits]
    simp only [lpos, ↓reduceIte, lift, bind_ok]
    unfold TcpSpec.retryBelowFrom
    by_cases over : bound.val ≤ sum.val + current.val
    · have ge : core.num.U128.saturating_add sum current ≥ bound := by
        show bound.val ≤ (core.num.U128.saturating_add sum current).val
        rw [hiv, umax]; omega
      have over' : bound.val ≤ sum.val + r.rto := by rw [← hcur]; exact over
      simp only [ge, ↓reduceIte, over']
    · have nge : ¬(core.num.U128.saturating_add sum current ≥ bound) := by
        show ¬(bound.val ≤ (core.num.U128.saturating_add sum current).val)
        rw [hiv, umax]; omega
      have cur64 : current.val < 2 ^ 64 := by
        have : ¬(bound.val ≤ sum.val + current.val) := over
        omega
      have over' : ¬(bound.val ≤ sum.val + r.rto) := by rw [← hcur]; exact over
      simp only [nge, ↓reduceIte, over']
      obtain ⟨i1, hi1, hi1v⟩ := TableProofs.ok_of_spec (U128.mul_spec (x := 2#u128) (y := current)
        (by scalar_tac))
      obtain ⟨next, hn, hnv⟩ := bound_rto_wide_spec ceiling i1 r hc
      simp only [hi1, hn, bind_ok]
      have hnv' : next.val = TcpSpec.boundRto r (2 * r.rto) := by
        rw [hnv, hi1v, show (2#u128 : U128).val = 2 from rfl, hcur]
      by_cases fixed : TcpSpec.boundRto r (2 * r.rto) = r.rto
      · have eq : next = current := by
          apply UScalar.eq_of_val_eq; rw [hnv', fixed, hcur]
        have cpos : 0 < current.val := by
          have := boundRto_ge r (2 * r.rto); rw [hcur]; tomega
        obtain ⟨i2, hi2, hi2v⟩ := TableProofs.ok_of_spec (U128.sub_spec (x := bound) (y := sum)
          (by scalar_tac))
        obtain ⟨i3, hi3, hi3v⟩ := TableProofs.ok_of_spec (U128.sub_spec (x := i2) (y := 1#u128)
          (by scalar_tac))
        obtain ⟨i4, hi4, hi4v⟩ := TableProofs.ok_of_spec (U128.div_spec (x := i3) (y := current)
          (by scalar_tac))
        simp only [eq, ↓reduceIte, hi2, hi3, hi4, bind_ok, fixed]
        congr 1
        simp only [decide_eq_decide]
        have e5 : (UScalar.cast .U128 l).val = left + 1 := by rw [U64.cast_U128_val_eq, hl]
        have key : left + 1 ≤ i4.val ↔ (left + 1) * current.val ≤ bound.val - sum.val - 1 := by
          rw [hi4v, hi3v.1, hi2v.1]
          exact Nat.le_div_iff_mul_le cpos
        constructor
        · intro h
          have h' : left + 1 ≤ i4.val := by scalar_tac
          have := key.mp h'
          rw [← hcur]; tomega
        · intro h
          have : (left + 1) * current.val ≤ bound.val - sum.val - 1 := by rw [hcur]; tomega
          have := key.mpr this
          scalar_tac
      · have ne : ¬(next = current) := by
          intro e; apply fixed; rw [← hnv', e, hcur]
        obtain ⟨sm, hsm, hsmv⟩ := TableProofs.ok_of_spec (U128.add_spec (x := sum) (y := current)
          (by scalar_tac))
        obtain ⟨l1, hl1, hl1v⟩ := TableProofs.ok_of_spec (U64.sub_spec (x := l) (y := 1#u64)
          (by scalar_tac))
        simp only [ne, ↓reduceIte, fixed, hsm, hl1, bind_ok]
        have := ih { r with rto := TcpSpec.boundRto r (2 * r.rto) } sm next l1 hc
          (by rw [hl1v.1, hl]; simp) hnv' (by scalar_tac)
        rw [this, hsmv, hcur]

/-- RFC 9293 section 3.8.3: the translated `retry_below` is the spec's
`retryBelow`, hence `decide (retryDuration r count < bound)`
(`TcpSpec.retryBelow_eq`), for every 128-bit RTO. -/
theorem retry_below_spec (rto : U128) (ceiling : Option U64) (count bound : U64) (r : TcpSpec.Rtt)
    (hr : r.rto = rto.val) (hc : r.ceiling = ceiling.map (·.val)) :
    control.retry_below rto ceiling count bound =
      ok (decide (TcpSpec.retryDuration r count.val < bound.val)) := by
  unfold control.retry_below
  simp only [lift, bind_ok]
  rw [retry_below_loop_spec ceiling _ (by simp; scalar_tac) count.val r
    _ _ count hc rfl hr.symm (by simp)]
  rw [← TcpSpec.retryBelow_eq]
  simp [TcpSpec.retryBelow]

#print axioms retry_below_spec

end TcpEngineRefines
