import FictionetEngineDns

/-! # `responder::read::Opt::dnssec_ok`, the one place proofs read it

`dnssec_ok` reads the DO bit, bit 15 of the OPT record's TTL (RFC 3225
section 3). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Responder.Read

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

/-- The effect lemma of `Opt::dnssec_ok`: the TTL's bit 15. -/
theorem dnssec_ok_eq (o : responder.read.Opt) :
    responder.read.Opt.dnssec_ok o = ok (o.ttl.val / 2 ^ 15 % 2 == 1) := by
  unfold responder.read.Opt.dnssec_ok
  obtain ⟨i, hi, hiv, -⟩ := ok_of_spec
    (UScalar.ShiftRight_IScalar_spec (x := o.ttl) (y := 15#i32) (by decide) (by decide))
  have hiv' : i.val = o.ttl.val / 2 ^ 15 := by
    rw [hiv, Nat.shiftRight_eq_div_pow]; rfl
  have hand : (i &&& 1#u32).val = o.ttl.val / 2 ^ 15 % 2 := by
    rw [UScalar.val_and, show (1#u32).val = 1 from rfl, hiv',
      show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [hi, bind_ok, lift]
  congr 1
  by_cases hb : i &&& 1#u32 = 1#u32
  · have : o.ttl.val / 2 ^ 15 % 2 = 1 := by rw [← hand, hb]; rfl
    simp only [hb, this]; rfl
  · have : (i &&& 1#u32).val ≠ 1 := fun h => hb (UScalar.eq_of_val_eq (by rw [h]; rfl))
    rw [hand] at this
    have h0 : o.ttl.val / 2 ^ 15 % 2 = 0 := by omega
    simp only [hb, h0]; rfl

@[step] theorem dnssec_ok_spec (o : responder.read.Opt) :
    responder.read.Opt.dnssec_ok o ⦃ b => b = (o.ttl.val / 2 ^ 15 % 2 == 1) ⦄ := by
  rw [dnssec_ok_eq]; simp

end DnsEffect.Responder.Read
