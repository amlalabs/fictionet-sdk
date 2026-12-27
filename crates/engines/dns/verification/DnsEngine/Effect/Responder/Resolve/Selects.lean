import FictionetEngineDns

/-! # `responder::resolve::selects` and `ANY`, the one place proofs read them

`selects qtype kind` is `QuestionSelectsType` (RFC 1035 3.2.3): the QTYPE
itself, every TYPE for `*` (`ANY`, 255), MB, MG and MR (7, 8, 9) for MAILB
(253), MD and MF (3, 4) for MAILA (254). `selects_eq` is the only proof that
unfolds it; `selectsB` is its answer. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Resolve

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

theorem ANY_eq : responder.resolve.ANY = 255#u16 := by unfold responder.resolve.ANY; rfl

theorem ANY_val : responder.resolve.ANY.val = 255 := by rw [ANY_eq]; rfl

/-- The answer of `selects qtype kind`. -/
def selectsB (qtype kind : Std.U16) : Bool :=
  if qtype.val = kind.val ∨ qtype.val = 255 then true
  else if qtype.val = 253 then kind.val = 7 ∨ kind.val = 8 ∨ kind.val = 9
  else if qtype.val = 254 then kind.val = 3 ∨ kind.val = 4
  else false

/-- The effect lemma of `selects`. -/
theorem selects_eq (qtype kind : Std.U16) :
    responder.resolve.selects qtype kind = ok (selectsB qtype kind) := by
  unfold responder.resolve.selects selectsB
  rw [ANY_eq]
  simp only [UScalar.eq_equiv]
  split_ifs <;> simp_all [Bool.or_assoc]

/-- `selects` in numbers: the QTYPE matches the TYPE, or is `*`, or is MAILB
and the TYPE MB, MG or MR, or is MAILA and the TYPE MD or MF. -/
theorem selectsB_iff (qtype kind : Std.U16) :
    selectsB qtype kind = true ↔
      (qtype.val = kind.val ∨ qtype.val = 255 ∨
        (qtype.val = 253 ∧ (kind.val = 7 ∨ kind.val = 8 ∨ kind.val = 9)) ∨
        (qtype.val = 254 ∧ (kind.val = 3 ∨ kind.val = 4))) := by
  unfold selectsB
  split_ifs <;> simp_all
  all_goals omega

end DnsEffect.Responder.Resolve
