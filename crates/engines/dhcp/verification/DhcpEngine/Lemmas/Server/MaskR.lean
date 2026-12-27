import DhcpEngine.Lemmas.Server.TableR
import DhcpEngine.Effect.Server.Config.Contiguous

/-! # Contiguous subnet masks

`config::contiguous` accepts the masks that are ones followed by zeros
(`contiguous_true`: `2^32 - 2^k`). Two such masks are nested
(`nested`), so two subnets that share an address are one inside the
other (`shared_overlap`), which `config::overlap` detects: the pools of a
sound configuration share no address. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerTableR

namespace DhcpServerMaskR

/-- `x &&& (x + 1) = 0`: `x` is a run of low ones. -/
theorem low_ones (x : Nat) (h : x &&& (x + 1) = 0) : ∃ k, x = 2 ^ k - 1 := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rcases Nat.even_or_odd' x with ⟨y, hy | hy⟩
    · by_cases hy0 : y = 0
      · exact ⟨0, by subst hy0; simp [hy]⟩
      · exfalso
        apply hy0
        apply Nat.eq_of_testBit_eq
        intro i
        have := congrArg (fun n => n.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this
        have h1 : x / 2 = y := by omega
        have h2 : (x + 1) / 2 = y := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, h1, h2, Bool.and_self] at this
        rw [this, Nat.zero_testBit]
    · have hlt : y < x := by omega
      have hy' : y &&& (y + 1) = 0 := by
        apply Nat.eq_of_testBit_eq
        intro i
        have := congrArg (fun n => n.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this
        have h1 : x / 2 = y := by omega
        have h2 : (x + 1) / 2 = y + 1 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, h1, h2] at this
        rw [Nat.testBit_and, this, Nat.zero_testBit]
      obtain ⟨k, hk⟩ := ih y hlt hy'
      refine ⟨k + 1, ?_⟩
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [Nat.pow_succ]
      omega

theorem not_val (m : U32) : (~~~m).val = 2 ^ 32 - 1 - m.val := by
  rw [← UScalar.bv_toNat, UScalar.bv_not, BitVec.toNat_not, UScalar.bv_toNat]
  rfl

theorem contiguous_true (m : U32) (h : server.config.contiguous m = ok true) :
    ∃ k, k ≤ 32 ∧ m.val = 2 ^ 32 - 2 ^ k := by
  simp only [DhcpServerEffect.contiguous_eq, ok.injEq, decide_eq_true_eq] at h
  have hv := congrArg UScalar.val h
  rw [UScalar.val_and, core.num.U32.wrapping_add_val_eq, not_val, UScalar.size_def] at hv
  have e1 : (1#u32).val = 1 := rfl
  have e0 : (0#u32).val = 0 := rfl
  have es : (2 : Nat) ^ UScalarTy.U32.numBits = 2 ^ 32 := rfl
  rw [e1, e0, es] at hv
  have hm : m.val < 2 ^ 32 := by have := m.hBounds; simpa using this
  by_cases hm0 : m.val = 0
  · exact ⟨32, le_refl _, by omega⟩
  · have hmod : (2 ^ 32 - 1 - m.val + 1) % 2 ^ 32 = 2 ^ 32 - 1 - m.val + 1 :=
      Nat.mod_eq_of_lt (by omega)
    rw [hmod] at hv
    obtain ⟨k, hk⟩ := low_ones _ hv
    have hk32 : k ≤ 32 := by
      by_contra hgt
      have : 2 ^ 33 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    exact ⟨k, hk32, by omega⟩

theorem testBit_mask (k i : Nat) (hk : k ≤ 32) :
    (2 ^ 32 - 2 ^ k).testBit i = decide (k ≤ i ∧ i < 32) := by
  have heq : 2 ^ 32 - 2 ^ k = (2 ^ (32 - k) - 1) <<< k := by
    rw [Nat.shiftLeft_eq, Nat.sub_mul, one_mul, ← Nat.pow_add, Nat.sub_add_cancel hk]
  rw [heq, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  by_cases hki : k ≤ i
  · have : (i - k < 32 - k) ↔ i < 32 := by omega
    simp [hki, this]
  · simp [hki]

theorem nested (m1 m2 : U32) (h1 : server.config.contiguous m1 = ok true)
    (h2 : server.config.contiguous m2 = ok true) :
    (m1 &&& m2) = m1 ∨ (m1 &&& m2) = m2 := by
  obtain ⟨a, ha, hav⟩ := contiguous_true m1 h1
  obtain ⟨b, hb, hbv⟩ := contiguous_true m2 h2
  rcases Nat.le_total a b with hab | hab
  · right
    apply (UScalar.eq_equiv _ _).2
    rw [UScalar.val_and, hav, hbv]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, testBit_mask a i ha, testBit_mask b i hb]
    by_cases h : b ≤ i ∧ i < 32
    · have : a ≤ i ∧ i < 32 := ⟨by omega, h.2⟩
      simp [h, this]
    · simp [h]
  · left
    apply (UScalar.eq_equiv _ _).2
    rw [UScalar.val_and, hav, hbv]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, testBit_mask a i ha, testBit_mask b i hb]
    by_cases h : a ≤ i ∧ i < 32
    · have : b ≤ i ∧ i < 32 := ⟨by omega, h.2⟩
      simp [h, this]
    · simp [h]

theorem and_assoc' (x y z : U32) : ((x &&& y) &&& z) = (x &&& (y &&& z)) := by
  apply (UScalar.eq_equiv _ _).2
  simp only [UScalar.val_and, Nat.land_assoc]

theorem and_comm' (x y : U32) : (x &&& y) = (y &&& x) := by
  apply (UScalar.eq_equiv _ _).2
  simp only [UScalar.val_and, Nat.land_comm]

/-- Two subnets under contiguous masks that share the address `a`
overlap, as `config::overlap` tests. -/
theorem shared_overlap (pn pm qn qm a : U32) (hp : server.config.contiguous pm = ok true)
    (hq : server.config.contiguous qm = ok true)
    (hap : (a &&& pm) = pn) (haq : (a &&& qm) = qn) :
    (pn &&& qm) = qn ∨ (qn &&& pm) = pn := by
  rcases nested pm qm hp hq with h | h
  · right
    rw [← haq, and_assoc', and_comm' qm pm, h, hap]
  · left
    rw [← hap, and_assoc', h, haq]

end DhcpServerMaskR
