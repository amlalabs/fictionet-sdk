import FictionetEngineDns

/-! # `responder::write::Server::flags`, the one place proofs read it

The second 16-bit word of a reply's header (RFC 1035 4.1.1): QR set, the
query's OPCODE, RD and CD copied, AA and TC as given, and the RCODE's low four
bits. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Responder.Write

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem ok_iff_val {ty : UScalarTy} {m : Result (UScalar ty)} {v : Nat}
    (h : m ⦃ x => x.val = v ⦄) (x : UScalar ty) : m = ok x ↔ x.val = v := by
  obtain ⟨y, hy, hyv⟩ := ok_of_spec h
  rw [hy, ok.injEq]
  constructor
  · rintro rfl; exact hyv
  · intro e; exact UScalar.eq_of_val_eq (hyv.trans e.symm)


variable {M Z R B O S X : Type} (mem : responder.Memory M Z R B O S X)

/-- The flag word, as a number, from the query's flags `q`, AA, TC and the
RCODE `r`. -/
def flagsVal (q : Nat) (aa tc : Bool) (r : Nat) : Nat :=
  (((((32768 ||| (q &&& 30720)) ||| (q &&& 256)) ||| (q &&& 16)) |||
    (if aa then 1024 else 0)) ||| (if tc then 512 else 0)) ||| (r &&& 15)

@[step] theorem flags_spec (q : responder.read.Query) (rp : responder.write.Reply) (tc : Bool) :
    responder.write.Server.flags mem q rp tc ⦃ F =>
      F.val = flagsVal q.flags.val rp.aa tc rp.rcode.val ⦄ := by
  unfold responder.write.Server.flags flagsVal
  cases rp.aa <;> cases tc <;> simp [lift, UScalar.val_or, UScalar.val_and]

/-- The effect lemma of `Server::flags`: it answers the flag word `flagsVal`. -/
theorem flags_effect (q : responder.read.Query) (rp : responder.write.Reply) (tc : Bool)
    (F : Std.U16) :
    responder.write.Server.flags mem q rp tc = ok F ↔
      F.val = flagsVal q.flags.val rp.aa tc rp.rcode.val :=
  ok_iff_val (flags_spec mem q rp tc) F

end DnsEffect.Responder.Write
