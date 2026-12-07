import FictionetEngineDns.Groups.responder_rate_signed
import Library

/-! # `rate::debit`, the one place proofs read it

`debit` subtracts one token from `account.balance`. If the remaining balance is
at least `0`, it returns `Send`. Otherwise it clamps the balance at
`-(responses_per_second * window_s)` (`DebitFloor`), returns `Drop` when
`slip = 0`, or advances `slipped` modulo `slip` and returns `Slip` when
`slipped = 0` and `Drop` otherwise. `debit_effect` states each outcome as
`DebitRun`; this file is the only one that unfolds `responder.rate.debit`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Responder.Rate

/-- The negative balance floor `-(responses_per_second * window_s)` computed by
`debit` when the balance drops below zero. -/
inductive DebitFloor (config : responder.rate.RateConfig) (floor : Std.I64) : Prop
  | mk {rate window prod : Std.I64}
      (rate_eq : responder.rate.signed config.responses_per_second = ok rate)
      (window_eq : responder.rate.signed config.window_s = ok window)
      (prod_eq : rate * window = ok prod)
      (neg_eq : -. prod = ok floor) :
      DebitFloor config floor

/-- A run of `rate::debit` on `account` with `config`. -/
inductive DebitRun (account : responder.rate.Account) (config : responder.rate.RateConfig) :
    responder.rate.Verdict → responder.rate.Account → Prop
  /-- At least one token was available: `Send` with balance decremented by 1. -/
  | send {next : Std.I64}
      (dec : account.balance - 1#i64 = ok next)
      (nonneg : next ≥ 0#i64) :
      DebitRun account config .Send { account with balance := next }
  /-- Over limit with `slip = 0`: `Drop` with balance clamped to `floor`. -/
  | dropNoSlip {next floor clamped : Std.I64}
      (dec : account.balance - 1#i64 = ok next)
      (neg : ¬ next ≥ 0#i64)
      (floor_of : DebitFloor config floor)
      (clamped_eq : clamped = if next < floor then floor else next)
      (no_slip : config.slip = 0#u32) :
      DebitRun account config .Drop { account with balance := clamped }
  /-- Over limit with `slip > 0` and `account.slipped = 0`: `Slip` (truncate). -/
  | slip {next floor clamped : Std.I64} {next_slipped slipped' : Std.U32}
      (dec : account.balance - 1#i64 = ok next)
      (neg : ¬ next ≥ 0#i64)
      (floor_of : DebitFloor config floor)
      (clamped_eq : clamped = if next < floor then floor else next)
      (slip_pos : config.slip ≠ 0#u32)
      (inc : account.slipped + 1#u32 = ok next_slipped)
      (wrapped : slipped' = if next_slipped ≥ config.slip then 0#u32 else next_slipped)
      (due : account.slipped = 0#u32) :
      DebitRun account config .Slip { account with balance := clamped, slipped := slipped' }
  /-- Over limit with `slip > 0` and `account.slipped ≠ 0`: `Drop`. -/
  | dropSlipped {next floor clamped : Std.I64} {next_slipped slipped' : Std.U32}
      (dec : account.balance - 1#i64 = ok next)
      (neg : ¬ next ≥ 0#i64)
      (floor_of : DebitFloor config floor)
      (clamped_eq : clamped = if next < floor then floor else next)
      (slip_pos : config.slip ≠ 0#u32)
      (inc : account.slipped + 1#u32 = ok next_slipped)
      (wrapped : slipped' = if next_slipped ≥ config.slip then 0#u32 else next_slipped)
      (not_due : account.slipped ≠ 0#u32) :
      DebitRun account config .Drop { account with balance := clamped, slipped := slipped' }

/-- The effect lemma of `rate::debit`. -/
theorem debit_effect (account : responder.rate.Account) (config : responder.rate.RateConfig)
    (verdict : responder.rate.Verdict) (account' : responder.rate.Account) :
    responder.rate.debit account config = ok (verdict, account') ↔
      DebitRun account config verdict account' := by
  unfold responder.rate.debit
  constructor
  · intro h
    obtain ⟨next, hdec, h⟩ := Library.bind_ok_inv h
    by_cases hnonneg : next ≥ 0#i64
    · simp only [hnonneg, ↓reduceIte] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj h)
      exact .send hdec hnonneg
    · simp only [hnonneg, ↓reduceIte] at h
      obtain ⟨rate, hrate, h⟩ := Library.bind_ok_inv h
      obtain ⟨win, hwin, h⟩ := Library.bind_ok_inv h
      obtain ⟨prod, hprod, h⟩ := Library.bind_ok_inv h
      obtain ⟨floor, hfloor, h⟩ := Library.bind_ok_inv h
      have hfl : DebitFloor config floor := .mk hrate hwin hprod hfloor
      obtain ⟨clamped, hclamp, h⟩ := Library.bind_ok_inv h
      have hcl : clamped = if next < floor then floor else next := by
        by_cases hlt : next < floor <;> simp only [hlt, ↓reduceIte] at hclamp ⊢ <;>
          exact (Library.ok_inj hclamp).symm
      by_cases hslip0 : config.slip = 0#u32
      · simp only [hslip0, ↓reduceIte] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj h)
        exact .dropNoSlip hdec hnonneg hfl hcl hslip0
      · simp only [hslip0, ↓reduceIte] at h
        obtain ⟨next_slipped, hinc, h⟩ := Library.bind_ok_inv h
        obtain ⟨slipped', hwrap, h⟩ := Library.bind_ok_inv h
        have hwr : slipped' = if next_slipped ≥ config.slip then 0#u32 else next_slipped := by
          by_cases hge : next_slipped ≥ config.slip <;> simp only [hge, ↓reduceIte] at hwrap ⊢ <;>
            exact (Library.ok_inj hwrap).symm
        by_cases hdue : account.slipped = 0#u32
        · simp only [hdue, ↓reduceIte] at h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj h)
          exact .slip hdec hnonneg hfl hcl hslip0 hinc hwr hdue
        · simp only [hdue, ↓reduceIte] at h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj h)
          exact .dropSlipped hdec hnonneg hfl hcl hslip0 hinc hwr hdue
  · intro run
    cases run with
    | send dec nonneg =>
      simp only [dec, bind_ok, nonneg, ↓reduceIte]
    | @dropNoSlip next floor clamped dec neg floor_of clamped_eq no_slip =>
      cases floor_of with
      | mk rate_eq window_eq prod_eq neg_eq =>
        have hcl : (if next < floor then ok floor else ok next) = ok clamped := by
          rw [clamped_eq]; split <;> rfl
        simp only [dec, bind_ok, neg, ↓reduceIte, rate_eq, window_eq, prod_eq, neg_eq, hcl, no_slip]
    | @slip next floor clamped next_slipped slipped' dec neg floor_of clamped_eq slip_pos inc
        wrapped due =>
      cases floor_of with
      | mk rate_eq window_eq prod_eq neg_eq =>
        have hcl : (if next < floor then ok floor else ok next) = ok clamped := by
          rw [clamped_eq]; split <;> rfl
        have hwr : (if next_slipped ≥ config.slip then ok 0#u32 else ok next_slipped) =
            ok slipped' := by
          rw [wrapped]; split <;> rfl
        simp only [dec, bind_ok, neg, ↓reduceIte, rate_eq, window_eq, prod_eq, neg_eq, hcl,
          slip_pos, inc, hwr]
        simp only [due, ↓reduceIte]
    | @dropSlipped next floor clamped next_slipped slipped' dec neg floor_of clamped_eq slip_pos inc
        wrapped not_due =>
      cases floor_of with
      | mk rate_eq window_eq prod_eq neg_eq =>
        have hcl : (if next < floor then ok floor else ok next) = ok clamped := by
          rw [clamped_eq]; split <;> rfl
        have hwr : (if next_slipped ≥ config.slip then ok 0#u32 else ok next_slipped) =
            ok slipped' := by
          rw [wrapped]; split <;> rfl
        simp only [dec, bind_ok, neg, ↓reduceIte, rate_eq, window_eq, prod_eq, neg_eq, hcl,
          slip_pos, inc, hwr, not_due]

end DnsEffect.Responder.Rate
