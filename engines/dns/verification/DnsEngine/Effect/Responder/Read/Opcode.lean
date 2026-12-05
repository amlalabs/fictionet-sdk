import FictionetEngineDns

/-! # `responder::read::Query::opcode`, the one place proofs read it

`opcode` reads the OPCODE, bits 11 to 14 of the query's flag word. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Responder.Read

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem opcode_ok (q : responder.read.Query) :
    ∃ o, responder.read.Query.opcode q = ok o ∧ o.val = q.flags.val / 2048 % 16 := by
  unfold responder.read.Query.opcode
  obtain ⟨sh, hshr, hshv0, -⟩ := ok_of_spec
    (UScalar.ShiftRight_IScalar_spec (x := q.flags) (y := 11#i32) (by decide) (by decide))
  have hv : sh.val = q.flags.val / 2048 := by
    simpa [Nat.shiftRight_eq_div_pow] using hshv0
  refine ⟨sh &&& 15#u16, by simp [hshr], ?_⟩
  rw [UScalar.val_and, show (15#u16).val = 15 from rfl, hv,
    show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- The effect lemma of `Query::opcode`: the OPCODE of the flag word; it never fails. -/
theorem opcode_effect (q : responder.read.Query) (o : Std.U16) :
    responder.read.Query.opcode q = ok o ↔ o.val = q.flags.val / 2048 % 16 := by
  obtain ⟨o0, h0, hv⟩ := opcode_ok q
  rw [h0, ok.injEq]
  constructor
  · intro e; subst e; exact hv
  · intro e; exact UScalar.eq_of_val_eq (hv.trans e.symm)

@[step] theorem opcode_spec (q : responder.read.Query) :
    responder.read.Query.opcode q ⦃ o => o.val = q.flags.val / 2048 % 16 ⦄ := by
  obtain ⟨o0, h0, hv⟩ := opcode_ok q
  rw [h0]; simpa using hv

/-- `opcode` reads only the flag word. -/
theorem opcode_flags {q q' : responder.read.Query} (h : q'.flags = q.flags) :
    responder.read.Query.opcode q' = responder.read.Query.opcode q := by
  obtain ⟨o0, h0, hv⟩ := opcode_ok q
  rw [h0, (opcode_effect q' o0).mpr (by rw [h]; exact hv)]

end DnsEffect.Responder.Read
