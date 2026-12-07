import FictionetEngineDns.Groups.responder_rate_signed
import Library

/-! # `rate::credit`, the one place proofs read it

`credit` adds one second's allowance (`responses_per_second`) per elapsed
second to `account`, resets the balance to `rate` and clears `slipped` when the
age exceeds `window_s` or when the credited balance reaches `rate`, and leaves
`account` unchanged if the clock has not advanced. `credit_effect` states each
outcome as `CreditRun`; this file is the only one that unfolds
`responder.rate.credit`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Responder.Rate

/-- A run of `rate::credit` on `account` with `config` at second `now_s`. -/
inductive CreditRun (account : responder.rate.Account) (config : responder.rate.RateConfig)
    (now_s : Std.U64) : responder.rate.Account → Prop
  /-- The clock has not moved past `account.second`: unchanged. -/
  | stale (le : now_s ≤ account.second) :
      CreditRun account config now_s account
  /-- More than `window_s` seconds have passed: reset to `rate`, `slipped := 0`. -/
  | reset {rate : Std.I64} {age : Std.U64}
      (gt : ¬ now_s ≤ account.second)
      (rate_eq : responder.rate.signed config.responses_per_second = ok rate)
      (age_eq : now_s - account.second = ok age)
      (over : age > core.convert.num.FromU64U32.from config.window_s) :
      CreditRun account config now_s
        { account with balance := rate, second := now_s, slipped := 0#u32 }
  /-- Within `window_s`, earned tokens bring balance to at least `rate`: cap at
  `rate` and reset `slipped := 0`. -/
  | capped {rate earned balance : Std.I64} {age : Std.U64}
      (gt : ¬ now_s ≤ account.second)
      (rate_eq : responder.rate.signed config.responses_per_second = ok rate)
      (age_eq : now_s - account.second = ok age)
      (within : ¬ age > core.convert.num.FromU64U32.from config.window_s)
      (earned_eq : rate * UScalar.hcast .I64 age = ok earned)
      (sum_eq : account.balance + earned = ok balance)
      (at_cap : balance ≥ rate) :
      CreditRun account config now_s
        { account with balance := rate, second := now_s, slipped := 0#u32 }
  /-- Within `window_s`, earned tokens leave balance strictly below `rate`. -/
  | earned {rate earned balance : Std.I64} {age : Std.U64}
      (gt : ¬ now_s ≤ account.second)
      (rate_eq : responder.rate.signed config.responses_per_second = ok rate)
      (age_eq : now_s - account.second = ok age)
      (within : ¬ age > core.convert.num.FromU64U32.from config.window_s)
      (earned_eq : rate * UScalar.hcast .I64 age = ok earned)
      (sum_eq : account.balance + earned = ok balance)
      (below_cap : ¬ balance ≥ rate) :
      CreditRun account config now_s
        { account with balance := balance, second := now_s }

/-- The effect lemma of `rate::credit`. -/
theorem credit_effect (account : responder.rate.Account) (config : responder.rate.RateConfig)
    (now_s : Std.U64) (account' : responder.rate.Account) :
    responder.rate.credit account config now_s = ok account' ↔
      CreditRun account config now_s account' := by
  unfold responder.rate.credit
  constructor
  · intro h
    by_cases hle : now_s ≤ account.second
    · simp only [hle, ↓reduceIte] at h
      rw [← Library.ok_inj h]
      exact .stale hle
    · simp only [hle, ↓reduceIte] at h
      obtain ⟨rate, hrate, h⟩ := Library.bind_ok_inv h
      obtain ⟨age, hage, h⟩ := Library.bind_ok_inv h
      simp only [lift, bind_ok] at h
      by_cases hover : age > core.convert.num.FromU64U32.from config.window_s
      · simp only [hover, ↓reduceIte] at h
        rw [← Library.ok_inj h]
        exact .reset hle hrate hage hover
      · simp only [hover, ↓reduceIte] at h
        obtain ⟨earned, hearned, h⟩ := Library.bind_ok_inv h
        obtain ⟨balance, hbal, h⟩ := Library.bind_ok_inv h
        by_cases hcap : balance ≥ rate
        · simp only [hcap, ↓reduceIte] at h
          rw [← Library.ok_inj h]
          exact .capped hle hrate hage hover hearned hbal hcap
        · simp only [hcap, ↓reduceIte] at h
          rw [← Library.ok_inj h]
          exact .earned hle hrate hage hover hearned hbal hcap
  · intro run
    cases run with
    | stale le =>
      simp only [le, ↓reduceIte]
    | reset gt rate_eq age_eq over =>
      simp only [gt, ↓reduceIte, rate_eq, age_eq, lift, bind_ok, over]
    | capped gt rate_eq age_eq within earned_eq sum_eq at_cap =>
      simp only [gt, ↓reduceIte, rate_eq, age_eq, lift, bind_ok, within, earned_eq, sum_eq, at_cap]
    | earned gt rate_eq age_eq within earned_eq sum_eq below_cap =>
      simp only [gt, ↓reduceIte, rate_eq, age_eq, lift, bind_ok, within, earned_eq, sum_eq, below_cap]

end DnsEffect.Responder.Rate
