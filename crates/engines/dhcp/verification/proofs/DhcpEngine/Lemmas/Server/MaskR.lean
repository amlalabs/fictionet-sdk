import DhcpEngine.Lemmas.Server.TableR
import DhcpEngine.Lemmas.Server.CfgOk

/-! # Contiguous subnet masks

A mask is ones followed by zeros (`Contiguous`). Two such masks are nested
(`nested`), so two subnets that share an address are one inside the
other (`shared_overlap`), which `config::overlap` detects: the pools of a
sound configuration share no address (`on_one_pool`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerTableR DhcpServerReplyCfg

namespace DhcpServerMaskR

theorem testBit_mask (k i : Nat) (hk : k ≤ 32) :
    (2 ^ 32 - 2 ^ k).testBit i = decide (k ≤ i ∧ i < 32) := by
  have heq : 2 ^ 32 - 2 ^ k = (2 ^ (32 - k) - 1) <<< k := by
    rw [Nat.shiftLeft_eq, Nat.sub_mul, one_mul, ← Nat.pow_add, Nat.sub_add_cancel hk]
  rw [heq, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  by_cases hki : k ≤ i
  · have : (i - k < 32 - k) ↔ i < 32 := by omega
    simp [hki, this]
  · simp [hki]

theorem nested (m1 m2 : U32) (h1 : Contiguous m1) (h2 : Contiguous m2) :
    (m1 &&& m2) = m1 ∨ (m1 &&& m2) = m2 := by
  obtain ⟨a, ha, hav⟩ := h1
  obtain ⟨b, hb, hbv⟩ := h2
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
theorem shared_overlap (pn pm qn qm a : U32) (hp : Contiguous pm) (hq : Contiguous qm)
    (hap : (a &&& pm) = pn) (haq : (a &&& qm) = qn) :
    (pn &&& qm) = qn ∨ (qn &&& pm) = pn := by
  rcases nested pm qm hp hq with h | h
  · right
    rw [← haq, and_assoc', and_comm' qm pm, h, hap]
  · left
    rw [← hap, and_assoc', h, haq]

/-- Pools with an address in common are not disjoint. -/
theorem not_on_both {p q : server.config.PoolRow} (hp : Contiguous p.mask) (hq : Contiguous q.mask)
    (hd : Disjoint p q) (a : U32) (hap : (a &&& p.mask) = p.network)
    (haq : (a &&& q.mask) = q.network) : False :=
  (shared_overlap _ _ _ _ a hp hq hap haq).elim hd.1 hd.2

/-- No address is on two pools of a sound configuration. -/
theorem on_one_pool {c : server.config.Config} (h : CfgOk c) {i j : Nat}
    (hi : i < c.pools.val.length) (hj : j < c.pools.val.length) {a : U32}
    (hai : (a &&& c.pools.val[i].mask) = c.pools.val[i].network)
    (haj : (a &&& c.pools.val[j].mask) = c.pools.val[j].network) : i = j := by
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · exact (not_on_both (h.pool hi).mask (h.pool hj).mask (h.disjoint i j hi hj hij) a hai haj).elim
  · exact hij
  · exact (not_on_both (h.pool hj).mask (h.pool hi).mask (h.disjoint j i hj hi hij) a haj hai).elim

end DhcpServerMaskR
