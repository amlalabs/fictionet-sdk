import Library
import CoreProofs.Lemmas.Loop.For
import DhcpEngine.Lemmas.Server.Lib

/-! # `server::quota::same_hardware` effect lemma

Compares two `Hardware` values by their 16-octet normalized `'chaddr'`, treating
octets at or beyond `length` as `0`, ignoring `htype` and `length`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerQuota

/-- Normalized octet `i` of `hw`: `hw.octets[i]` when `i < hw.length` and `i < 16`, else `0`. -/
def normOctet (hw : server.Hardware) (i : Nat) : U8 :=
  if h : i < hw.length.val ∧ i < 16 then
    hw.octets.val[i]'(by rw [hw.octets.property]; exact h.2)
  else 0#u8

/-- Whether `a` and `b` match on all normalized octets below `k`. -/
def normPrefixEq (a b : server.Hardware) : Nat → Bool
  | 0 => true
  | k + 1 => normPrefixEq a b k && decide (normOctet a k = normOctet b k)

private theorem normPrefixEq_iff (a b : server.Hardware) (k : Nat) :
    normPrefixEq a b k = true ↔ ∀ i < k, normOctet a i = normOctet b i := by
  induction k with
  | zero => simp [normPrefixEq]
  | succ k ih =>
    simp only [normPrefixEq, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      by_cases hik : i < k
      · exact h1 i hik
      · have : i = k := by omega
        subst this; exact h2
    · intro h
      exact ⟨fun i hi => h i (by omega), h k (by omega)⟩

/-- Whether `a` and `b` have the same 16-octet normalized `'chaddr'`. -/
def sameHardware (a b : server.Hardware) : Bool :=
  normPrefixEq a b 16

private theorem norm_octet_read (hw : server.Hardware) (i : Usize) (hi : i.val < 16) :
    (if i < UScalar.cast .Usize hw.length then Array.index_usize hw.octets i else ok 0#u8) =
      ok (normOctet hw i.val) := by
  have hc : (UScalar.cast .Usize hw.length).val = hw.length.val :=
    Library.cast_u8_usize_val hw.length
  unfold normOctet
  by_cases hlt : i.val < hw.length.val
  · have hlt' : i < UScalar.cast .Usize hw.length := (UScalar.lt_equiv _ _).2 (by omega)
    have hcond : i.val < hw.length.val ∧ i.val < 16 := ⟨hlt, hi⟩
    have hidx : i.val < hw.octets.val.length := by rw [hw.octets.property]; exact hi
    have hread : Array.index_usize hw.octets i = ok (hw.octets.val[i.val]'hidx) := by
      have ⟨v, hv, hveq⟩ := Library.ok_of_spec (Array.index_usize_spec hw.octets i (by
        simp [Array.length]; exact hi))
      rw [hv, hveq]
    simp only [hlt', ↓reduceIte, hread]
    rw [dite_eq_left hcond]
  · have hlt' : ¬ (i < UScalar.cast .Usize hw.length) := fun h =>
      hlt (by have := (UScalar.lt_equiv _ _).1 h; omega)
    have hcond : ¬ (i.val < hw.length.val ∧ i.val < 16) := fun h => hlt h.1
    simp only [hlt', ↓reduceIte]
    rw [dite_eq_right hcond]

private theorem same_hardware_loop_effect (a b : server.Hardware) (i : Usize) (r : Bool) :
    server.quota.same_hardware_loop a b i = ok r ↔
      Loop.LoopFirst 16#usize
        (fun j => normOctet a j.val = normOctet b j.val)
        (fun j res => normOctet a j.val ≠ normOctet b j.val ∧ res = false)
        true i r := by
  apply Loop.loopSearch_iff (fun i => server.quota.same_hardware_loop a b i) 16#usize
    (fun j => normOctet a j.val = normOctet b j.val)
    (fun j res => normOctet a j.val ≠ normOctet b j.val ∧ res = false)
    true
  · intro j res hge
    rw [server.quota.same_hardware_loop]
    have hnot : ¬ (j < 16#usize) := fun h => hge ((UScalar.lt_equiv _ _).1 h)
    simp only [hnot, ↓reduceIte, ok.injEq, eq_comm]
  · intro j j1 res hlt hj1
    have hlt' : j < 16#usize := (UScalar.lt_equiv _ _).2 hlt
    rw [server.quota.same_hardware_loop]
    simp only [hlt', ↓reduceIte, lift, bind_ok, norm_octet_read a j hlt, norm_octet_read b j hlt]
    by_cases he : normOctet a j.val = normOctet b j.val
    · have hne : (normOctet a j.val != normOctet b j.val) = false := by simp [he]
      rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte, hj1, bind_ok, he, ne_eq, not_true_eq_false,
        false_and, true_and, false_or]
    · have hne : (normOctet a j.val != normOctet b j.val) = true := bne_iff_ne.2 he
      rw [hne]
      simp only [↓reduceIte, ok.injEq, he, ne_eq, not_false_eq_true, true_and, false_and,
        or_false, eq_comm]

/-- The effect lemma of `quota::same_hardware`. -/
theorem same_hardware_eq (a b : server.Hardware) :
    server.quota.same_hardware a b = ok (sameHardware a b) := by
  unfold server.quota.same_hardware sameHardware
  rw [same_hardware_loop_effect]
  cases h : normPrefixEq a b 16 with
  | true =>
    have hall := (normPrefixEq_iff a b 16).1 h
    exact .none (fun j _ hj => hall j.val hj)
  | false =>
    have hex : ∃ n, n < 16 ∧ normOctet a n ≠ normOctet b n := by
      by_contra hno
      have hall : ∀ n < 16, normOctet a n = normOctet b n := fun n hn => by
        by_contra hne
        exact hno ⟨n, hn, hne⟩
      have htrue := (normPrefixEq_iff a b 16).2 hall
      rw [h] at htrue
      cases htrue
    classical
    let m := Nat.find hex
    have hm : m < 16 ∧ normOctet a m ≠ normOctet b m := Nat.find_spec hex
    have hmin : ∀ n < m, normOctet a n = normOctet b n := fun n hn => by
      by_contra hne
      exact Nat.find_min hex hn ⟨by omega, hne⟩
    let mu : Usize := UScalar.ofNatCore m (by scalar_tac)
    have hmu : mu.val = m := UScalar.ofNatCore_val_eq _
    exact .hit (i := mu) (by simp) (by rw [hmu]; exact hm.1)
      (fun j _ hj => hmin j.val (by omega))
      ⟨by rw [hmu]; exact hm.2, rfl⟩

end DhcpServerQuota
