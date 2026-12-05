import FictionetEngineDns

/-! # `responder::read::Opt::version`, the one place proofs read it

`version` reads VERSION, the second octet of the OPT record's TTL (RFC 6891
section 6.1.3). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Responder.Read

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem version_ok (o : responder.read.Opt) :
    ∃ v, responder.read.Opt.version o = ok v ∧ v.val = o.ttl.val / 2 ^ 16 % 256 := by
  unfold responder.read.Opt.version
  obtain ⟨sh, hshr, hshv, -⟩ := ok_of_spec
    (UScalar.ShiftRight_IScalar_spec (x := o.ttl) (y := 16#i32) (by decide) (by decide))
  have hv : sh.val = o.ttl.val / 2 ^ 16 := by
    simpa [Nat.shiftRight_eq_div_pow] using hshv
  refine ⟨sh &&& 255#u32, by simp [hshr], ?_⟩
  rw [UScalar.val_and, show (255#u32).val = 255 from rfl, hv,
    show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- The effect lemma of `Opt::version`: the TTL's second octet; it never fails. -/
theorem version_effect (o : responder.read.Opt) (v : Std.U32) :
    responder.read.Opt.version o = ok v ↔ v.val = o.ttl.val / 2 ^ 16 % 256 := by
  obtain ⟨v0, h0, hv⟩ := version_ok o
  rw [h0, ok.injEq]
  constructor
  · intro e; subst e; exact hv
  · intro e; exact UScalar.eq_of_val_eq (hv.trans e.symm)

@[step] theorem version_spec (o : responder.read.Opt) :
    responder.read.Opt.version o ⦃ v => v.val = o.ttl.val / 2 ^ 16 % 256 ⦄ := by
  obtain ⟨v0, h0, hv⟩ := version_ok o
  rw [h0]; simpa using hv

end DnsEffect.Responder.Read
