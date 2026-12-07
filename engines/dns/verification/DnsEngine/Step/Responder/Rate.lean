import DnsEngine.Inv.Rate
import DnsEngine.Effect.Responder.Rate.Constants
import DnsEngine.Effect.Responder.Rate.Signed
import DnsEngine.Effect.Responder.Rate.Credit
import DnsEngine.Effect.Responder.Rate.Debit
import DnsEngine.Effect.Responder.Rate.New
import DnsEngine.Effect.Responder.Rate.WithRate
import Library

/-! # Step proofs for DNS response rate limiting

Reads `rate::credit`, `rate::debit`, `RateLimit::new`, and `RateConfig::with_rate`
strictly through their effect lemmas in `Effect/Responder/Rate/` and proves that
the token-bucket balance and slip-counter bounds (`AccountInv`) are preserved and
that over-limit verdicts obey the configured slip rule. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Responder.Rate

set_option autoImplicit false

namespace DnsResponderRate

/-- `RateConfig::DEFAULT` satisfies `RateConfigOk`. -/
theorem rateConfigOk_default : RateConfigOk responder.rate.RateConfig.DEFAULT := by
  rw [RateConfig_DEFAULT_eq]
  exact { window_pos := by decide, window_le := by decide, slip_le := by decide,
          ipv4_le := by decide, ipv6_le := by decide }

/-- `RateConfig::with_rate` produces a `RateConfigOk` configuration. -/
theorem with_rate_ok (rps : Std.U32) (cfg : responder.rate.RateConfig)
    (h : responder.rate.RateConfig.with_rate rps = ok cfg) :
    RateConfigOk cfg ∧ cfg.responses_per_second = rps := by
  rw [with_rate_eq] at h
  have heq := Library.ok_inj h
  subst heq
  rw [RateConfig_DEFAULT_eq]
  exact ⟨{ window_pos := by simp, window_le := by simp, slip_le := by simp,
           ipv4_le := by simp, ipv6_le := by simp }, rfl⟩

/-- Every rate limiter constructed by `RateLimit::new` has a `RateConfigOk`
configuration. -/
theorem new_config_ok {T : Type}
    (asRef : core.convert.AsRef T (Slice responder.rate.Account))
    (asMut : core.convert.AsMut T (Slice responder.rate.Account))
    (config : responder.rate.RateConfig) (accounts : T)
    (lim : responder.rate.RateLimit T)
    (h : responder.rate.RateLimit.new asRef asMut config accounts = ok (some lim)) :
    RateConfigOk lim.config := by
  cases (new_effect asRef asMut config accounts (some lim)).mp h with
  | created valid _ _ _ =>
    obtain ⟨hw0, hwmax, hslip, hv4, hv6⟩ := valid
    rw [WINDOW_S_MAX_eq] at hwmax
    rw [SLIP_MAX_eq] at hslip
    have hw_ne : config.window_s.val ≠ 0 := fun hz =>
      hw0 (UScalar.eq_of_val_eq (by simpa using hz))
    exact {
      window_pos := Nat.pos_of_ne_zero hw_ne
      window_le := by scalar_tac
      slip_le := by scalar_tac
      ipv4_le := by scalar_tac
      ipv6_le := by scalar_tac }

/-- `rate::credit` preserves `AccountInv` and the `used` bit. -/
theorem credit_keeps_inv (account account' : responder.rate.Account)
    (config : responder.rate.RateConfig) (now_s : Std.U64)
    (hcfg : RateConfigOk config) (hinv : AccountInv config account)
    (h : responder.rate.credit account config now_s = ok account') :
    AccountInv config account' ∧ account'.used = account.used := by
  cases (credit_effect account config now_s account').mp h with
  | stale _ =>
    exact ⟨hinv, rfl⟩
  | @reset rate _ _ rate_eq _ _ =>
    rw [signed_eq] at rate_eq
    have hrv : rate.val = (config.responses_per_second.val : Int) := by
      rw [← Library.ok_inj rate_eq]; exact signed_val config.responses_per_second
    have hnonneg : 0 ≤ (config.responses_per_second.val : Int) * (config.window_s.val : Int) :=
      Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    exact ⟨{
      floor_le := fun _ => by simp only [hrv]; omega
      le_rate := fun _ => by simp only [hrv]; omega
      slipped_lt := fun _ hs => by simp only [show (0#u32 : Std.U32).val = 0 from rfl]; omega }, rfl⟩
  | @capped rate _ _ _ _ rate_eq _ _ _ _ _ =>
    rw [signed_eq] at rate_eq
    have hrv : rate.val = (config.responses_per_second.val : Int) := by
      rw [← Library.ok_inj rate_eq]; exact signed_val config.responses_per_second
    have hnonneg : 0 ≤ (config.responses_per_second.val : Int) * (config.window_s.val : Int) :=
      Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    exact ⟨{
      floor_le := fun _ => by simp only [hrv]; omega
      le_rate := fun _ => by simp only [hrv]; omega
      slipped_lt := fun _ hs => by simp only [show (0#u32 : Std.U32).val = 0 from rfl]; omega }, rfl⟩
  | @earned rate earned balance age _ rate_eq _ within earned_eq sum_eq below_cap =>
    rw [signed_eq] at rate_eq
    have hrv : rate.val = (config.responses_per_second.val : Int) := by
      rw [← Library.ok_inj rate_eq]; exact signed_val config.responses_per_second
    have hwin_val : (core.convert.num.FromU64U32.from config.window_s).val = config.window_s.val := by
      simp only [core.convert.num.FromU64U32.from, UScalar.val, BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (Nat.lt_trans config.window_s.bv.isLt (by decide))
    have hage_le : age.val ≤ 3600 := by
      have h1 : age.val ≤ (core.convert.num.FromU64U32.from config.window_s).val := by scalar_tac
      have h2 := hcfg.window_le
      omega
    have hage_cast : (UScalar.hcast .I64 age).val = (age.val : Int) := by
      have hc := UScalar.hcast_inBounds_spec .I64 age (by scalar_tac)
      simpa [lift] using hc
    have hage_nonneg : 0 ≤ (UScalar.hcast .I64 age).val := by
      rw [hage_cast]; exact Int.natCast_nonneg _
    have hearned_val : earned.val = rate.val * (UScalar.hcast .I64 age).val := by
      have heq := IScalar.mul_equiv rate (UScalar.hcast .I64 age)
      change IScalar.mul rate (UScalar.hcast .I64 age) = ok earned at earned_eq
      simp only [earned_eq] at heq
      exact heq.2.2.1
    have hearned_nonneg : 0 ≤ earned.val := by
      rw [hearned_val, hrv]
      exact Int.mul_nonneg (Int.natCast_nonneg _) hage_nonneg
    have hsum_val : balance.val = account.balance.val + earned.val := by
      have heq := IScalar.add_equiv account.balance earned
      simp only [sum_eq] at heq
      exact heq.2.1
    have hlt : balance.val < rate.val := by scalar_tac
    exact ⟨{
      floor_le := fun hu => by
        have hf := hinv.floor_le hu
        simp only [hsum_val]; omega
      le_rate := fun _ => by simp only [← hrv]; omega
      slipped_lt := fun hu hs => hinv.slipped_lt hu hs }, rfl⟩

private theorem debitFloor_val {config : responder.rate.RateConfig} {floor : Std.I64}
    (hf : DebitFloor config floor) :
    floor.val = -((config.responses_per_second.val : Int) * (config.window_s.val : Int)) := by
  cases hf with
  | @mk rate win prod rate_eq window_eq prod_eq neg_eq =>
    rw [signed_eq] at rate_eq
    have hrv : rate.val = (config.responses_per_second.val : Int) := by
      rw [← Library.ok_inj rate_eq]; exact signed_val config.responses_per_second
    rw [signed_eq] at window_eq
    have hwv : win.val = (config.window_s.val : Int) := by
      rw [← Library.ok_inj window_eq]; exact signed_val config.window_s
    have hp : prod.val = rate.val * win.val := by
      have heq := IScalar.mul_equiv rate win
      change IScalar.mul rate win = ok prod at prod_eq
      simp only [prod_eq] at heq
      exact heq.2.2.1
    have hnonneg : 0 ≤ prod.val := by
      rw [hp, hrv, hwv]
      exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have hnot_min : prod ≠ IScalar.min .I64 := by
      intro same
      rw [same] at hnonneg
      scalar_tac
    obtain ⟨actual, result, hneg⟩ := Library.ok_of_spec (IScalar.neg_step prod hnot_min)
    change IScalar.neg prod = ok floor at neg_eq
    rw [result, ok.injEq] at neg_eq
    subst neg_eq
    rw [hneg, hp, hrv, hwv]

/-- `rate::debit` preserves `AccountInv` and the `used` bit. -/
theorem debit_keeps_inv (account account' : responder.rate.Account)
    (config : responder.rate.RateConfig) (verdict : responder.rate.Verdict)
    (hinv : AccountInv config account)
    (h : responder.rate.debit account config = ok (verdict, account')) :
    AccountInv config account' ∧ account'.used = account.used := by
  have hnonneg_prod : 0 ≤ (config.responses_per_second.val : Int) * (config.window_s.val : Int) :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  cases (debit_effect account config verdict account').mp h with
  | @send next dec nonneg =>
    have hdec : next.val = account.balance.val - 1 := by
      have heq := IScalar.sub_equiv account.balance 1#i64
      simp only [dec] at heq
      exact heq.2.1
    have hge0 : (0 : Int) ≤ next.val := by scalar_tac
    exact ⟨{
      floor_le := fun _ => by simp only; omega
      le_rate := fun hu => by
        have hr := hinv.le_rate hu
        simp only [hdec]; omega
      slipped_lt := fun hu hs => hinv.slipped_lt hu hs }, rfl⟩
  | @dropNoSlip next floor clamped dec neg floor_of clamped_eq no_slip =>
    have hfv := debitFloor_val floor_of
    have hcl_ge : floor.val ≤ clamped.val := by
      rw [clamped_eq]; split <;> scalar_tac
    have hcl_le : clamped.val ≤ (config.responses_per_second.val : Int) := by
      rw [clamped_eq]
      split
      · rw [hfv]; omega
      · have hneg : next.val < 0 := by scalar_tac
        omega
    exact ⟨{
      floor_le := fun _ => by simp only [← hfv]; exact hcl_ge
      le_rate := fun _ => hcl_le
      slipped_lt := fun _ hs => by
        have h0 : config.slip.val = 0 := by rw [no_slip]; rfl
        omega }, rfl⟩
  | @slip next floor clamped next_slipped slipped' dec neg floor_of clamped_eq _ _ wrapped _ =>
    have hfv := debitFloor_val floor_of
    have hcl_ge : floor.val ≤ clamped.val := by
      rw [clamped_eq]; split <;> scalar_tac
    have hcl_le : clamped.val ≤ (config.responses_per_second.val : Int) := by
      rw [clamped_eq]
      split
      · rw [hfv]; omega
      · have hneg : next.val < 0 := by scalar_tac
        omega
    have hsl_lt : 0 < config.slip.val → slipped'.val < config.slip.val := by
      intro hs
      rw [wrapped]
      split
      · simp only [show (0#u32 : Std.U32).val = 0 from rfl]; omega
      · scalar_tac
    exact ⟨{
      floor_le := fun _ => by simp only [← hfv]; exact hcl_ge
      le_rate := fun _ => hcl_le
      slipped_lt := fun _ hs => hsl_lt hs }, rfl⟩
  | @dropSlipped next floor clamped next_slipped slipped' dec neg floor_of clamped_eq _ _ wrapped _ =>
    have hfv := debitFloor_val floor_of
    have hcl_ge : floor.val ≤ clamped.val := by
      rw [clamped_eq]; split <;> scalar_tac
    have hcl_le : clamped.val ≤ (config.responses_per_second.val : Int) := by
      rw [clamped_eq]
      split
      · rw [hfv]; omega
      · have hneg : next.val < 0 := by scalar_tac
        omega
    have hsl_lt : 0 < config.slip.val → slipped'.val < config.slip.val := by
      intro hs
      rw [wrapped]
      split
      · simp only [show (0#u32 : Std.U32).val = 0 from rfl]; omega
      · scalar_tac
    exact ⟨{
      floor_le := fun _ => by simp only [← hfv]; exact hcl_ge
      le_rate := fun _ => hcl_le
      slipped_lt := fun _ hs => hsl_lt hs }, rfl⟩

/-- Behavioral rules of `rate::debit`: `Send` requires positive balance and
decrements it by 1; `Slip` requires `slip ≠ 0` and `slipped = 0`. -/
theorem debit_verdict_rules (account account' : responder.rate.Account)
    (config : responder.rate.RateConfig) (verdict : responder.rate.Verdict)
    (h : responder.rate.debit account config = ok (verdict, account')) :
    (verdict = .Send → account'.balance.val = account.balance.val - 1 ∧ 0 ≤ account'.balance.val) ∧
    (verdict = .Slip → config.slip ≠ 0#u32 ∧ account.slipped = 0#u32) ∧
    (account.balance.val ≤ 0 → verdict ≠ .Send) := by
  cases (debit_effect account config verdict account').mp h with
  | @send next dec nonneg =>
    have hdec : next.val = account.balance.val - 1 := by
      have heq := IScalar.sub_equiv account.balance 1#i64
      simp only [dec] at heq
      exact heq.2.1
    have hge0 : (0 : Int) ≤ next.val := by scalar_tac
    refine ⟨fun _ => ⟨hdec, hge0⟩, fun hv => ?_, fun hle _ => by omega⟩
    cases hv
  | dropNoSlip _ _ _ _ _ =>
    refine ⟨fun hv => ?_, fun hv => ?_, fun _ hv => ?_⟩ <;> cases hv
  | slip _ _ _ _ slip_pos _ _ due =>
    refine ⟨fun hv => ?_, fun _ => ⟨slip_pos, due⟩, fun _ hv => ?_⟩ <;> cases hv
  | dropSlipped _ _ _ _ _ _ _ _ =>
    refine ⟨fun hv => ?_, fun hv => ?_, fun _ hv => ?_⟩ <;> cases hv

end DnsResponderRate
