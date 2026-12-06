import FictionetEngineDns
import Library

/-! # `reply::cased_attempt`, the one place proofs read it

`cased_attempt` checks whether lookup `p` has an in-flight transmission
(`at < p.attempt_count` and `at < A`) accepted by `test` whose outgoing cased
name (`Name::with_case p.current row.case`) matches the reply's question exact
case (`Message::question_name_exact`), or any matching transmission when the
reply carries no question (`question_count = 0`). `cased_attempt_effect` is
the only proof that unfolds `reply.cased_attempt` or `reply.cased_attempt_loop`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Reply

variable {B : Type} {R S A : Usize}

/-- The walk of `reply::cased_attempt_loop` from index `at_`. -/
inductive CasedAttemptWalk (octInst : message.Octets B) (p : Pending S A)
    (msg : message.Message B R) (test : reply.Answers) (echoed : Bool) : Usize → Bool → Prop
  /-- Reached `attempt_count` without finding a matching transmission. -/
  | done {at_ : Usize} (past : p.attempt_count.val ≤ at_.val) :
      CasedAttemptWalk octInst p msg test echoed at_ false
  /-- Index `at_` is outside the array `A`: skip to `at_ + 1`. -/
  | outside {at_ next : Usize} {b : Bool}
      (below : at_.val < p.attempt_count.val)
      (geA : A.val ≤ at_.val)
      (succ : next.val = at_.val + 1)
      (rest : CasedAttemptWalk octInst p msg test echoed next b) :
      CasedAttemptWalk octInst p msg test echoed at_ b
  /-- Transmission `at_` failed `test`: continue at `at_ + 1`. -/
  | other {at_ next : Usize} {row : Attempt} {b : Bool}
      (below : at_.val < p.attempt_count.val)
      (inA : at_.val < A.val)
      (read : Array.index_usize p.attempts at_ = ok row)
      (failed : reply.Answers.Insts.Fictionet_engine_dnsTableTestAttempt.test test row = ok false)
      (succ : next.val = at_.val + 1)
      (rest : CasedAttemptWalk octInst p msg test echoed next b) :
      CasedAttemptWalk octInst p msg test echoed at_ b
  /-- Transmission `at_` passed `test` and the reply echoed no question. -/
  | matched_no_echo {at_ : Usize} {row : Attempt}
      (below : at_.val < p.attempt_count.val)
      (inA : at_.val < A.val)
      (read : Array.index_usize p.attempts at_ = ok row)
      (passed : reply.Answers.Insts.Fictionet_engine_dnsTableTestAttempt.test test row = ok true)
      (no_echo : echoed = false) :
      CasedAttemptWalk octInst p msg test echoed at_ true
  /-- Transmission `at_` passed `test` and its cased name matched the echoed question. -/
  | matched_exact {at_ : Usize} {row : Attempt} {cased : names.Name}
      (below : at_.val < p.attempt_count.val)
      (inA : at_.val < A.val)
      (read : Array.index_usize p.attempts at_ = ok row)
      (passed : reply.Answers.Insts.Fictionet_engine_dnsTableTestAttempt.test test row = ok true)
      (has_echo : echoed = true)
      (with_case : names.Name.with_case p.current row.case = ok cased)
      (exact_match : message.Message.question_name_exact octInst msg cased = ok true) :
      CasedAttemptWalk octInst p msg test echoed at_ true
  /-- Transmission `at_` passed `test` but its cased name did not match: continue at `at_ + 1`. -/
  | case_mismatch {at_ next : Usize} {row : Attempt} {cased : names.Name} {b : Bool}
      (below : at_.val < p.attempt_count.val)
      (inA : at_.val < A.val)
      (read : Array.index_usize p.attempts at_ = ok row)
      (passed : reply.Answers.Insts.Fictionet_engine_dnsTableTestAttempt.test test row = ok true)
      (has_echo : echoed = true)
      (with_case : names.Name.with_case p.current row.case = ok cased)
      (mismatch : message.Message.question_name_exact octInst msg cased = ok false)
      (succ : next.val = at_.val + 1)
      (rest : CasedAttemptWalk octInst p msg test echoed next b) :
      CasedAttemptWalk octInst p msg test echoed at_ b

private theorem loop_iff (octInst : message.Octets B) (p : Pending S A)
    (msg : message.Message B R) (test : reply.Answers) (echoed : Bool) :
    ∀ (n : Nat) (at_ : Usize), p.attempt_count.val - at_.val = n → ∀ b,
      reply.cased_attempt_loop octInst p msg test echoed at_ = ok b ↔
        CasedAttemptWalk octInst p msg test echoed at_ b := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro at_ hn b
  unfold reply.cased_attempt_loop
  by_cases hlt : at_ < p.attempt_count
  · have hlt' : at_.val < p.attempt_count.val := by scalar_tac
    simp only [hlt, ↓reduceIte]
    by_cases hA : at_ < A
    · have hA' : at_.val < A.val := by scalar_tac
      simp only [hA, ↓reduceIte]
      constructor
      · intro h
        obtain ⟨row, hread, h⟩ := Library.bind_ok_inv h
        obtain ⟨okTest, htest, h⟩ := Library.bind_ok_inv h
        cases okTest with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨next, hnext, h⟩ := Library.bind_ok_inv h
          have hnv : next.val = at_.val + 1 := by simpa using (Library.add_iff _ _ _).mp hnext
          exact .other hlt' hA' hread htest hnv
            ((ih (p.attempt_count.val - next.val) (by omega) next rfl b).mp h)
        | true =>
          simp only [↓reduceIte] at h
          by_cases hech : echoed = true
          · simp only [hech, ↓reduceIte] at h
            obtain ⟨cased, hwc, h⟩ := Library.bind_ok_inv h
            obtain ⟨okExact, hexact, h⟩ := Library.bind_ok_inv h
            cases okExact with
            | true =>
              simp only [↓reduceIte, ok.injEq] at h
              subst h
              exact .matched_exact hlt' hA' hread htest hech hwc hexact
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              obtain ⟨next, hnext, h⟩ := Library.bind_ok_inv h
              have hnv : next.val = at_.val + 1 := by simpa using (Library.add_iff _ _ _).mp hnext
              rw [← hech] at h
              exact .case_mismatch hlt' hA' hread htest hech hwc hexact hnv
                ((ih (p.attempt_count.val - next.val) (by omega) next rfl b).mp h)
          · have hechf : echoed = false := Bool.eq_false_iff.mpr hech
            simp only [hechf, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
            subst h
            exact .matched_no_echo hlt' hA' hread htest hechf
      · intro w
        match w with
        | .done (past := past) => omega
        | .outside (geA := geA) .. => omega
        | .other (next := next) (read := hread) (failed := htest) (succ := hnv) (rest := rest) .. =>
          rw [hread, bind_ok, htest, bind_ok]
          simp only [Bool.false_eq_true, ↓reduceIte, Library.bind_eq_ok]
          exact ⟨next, (Library.add_iff _ _ _).mpr (by simpa using hnv),
            (ih (p.attempt_count.val - next.val) (by omega) next rfl b).mpr rest⟩
        | .matched_no_echo (read := hread) (passed := htest) (no_echo := hech) .. =>
          rw [hread, bind_ok, htest, bind_ok, hech]
          simp only [↓reduceIte, Bool.false_eq_true]
        | .matched_exact (read := hread) (passed := htest) (has_echo := hech) (with_case := hwc)
            (exact_match := hexact) .. =>
          rw [hread, bind_ok, htest, bind_ok, hech]
          simp only [↓reduceIte, hwc, bind_ok, hexact]
        | .case_mismatch (next := next) (read := hread) (passed := htest) (has_echo := hech)
            (with_case := hwc) (mismatch := hexact) (succ := hnv) (rest := rest) .. =>
          rw [hread, bind_ok, htest, bind_ok]
          simp only [↓reduceIte, hech, hwc, bind_ok, hexact, Bool.false_eq_true, Library.bind_eq_ok]
          exact ⟨next, (Library.add_iff _ _ _).mpr (by simpa using hnv),
            by rw [← hech]; exact (ih (p.attempt_count.val - next.val) (by omega) next rfl b).mpr rest⟩
    · have hgeA : A.val ≤ at_.val := by scalar_tac
      simp only [hA, ↓reduceIte]
      constructor
      · intro h
        obtain ⟨next, hnext, h⟩ := Library.bind_ok_inv h
        have hnv : next.val = at_.val + 1 := by simpa using (Library.add_iff _ _ _).mp hnext
        exact .outside hlt' hgeA hnv
          ((ih (p.attempt_count.val - next.val) (by omega) next rfl b).mp h)
      · intro w
        match w with
        | .done (past := past) => omega
        | .outside (next := next) (succ := hnv) (rest := rest) .. =>
          rw [Library.bind_eq_ok]
          exact ⟨next, (Library.add_iff _ _ _).mpr (by simpa using hnv),
            (ih (p.attempt_count.val - next.val) (by omega) next rfl b).mpr rest⟩
        | .other (inA := inA) .. => omega
        | .matched_no_echo (inA := inA) .. => omega
        | .matched_exact (inA := inA) .. => omega
        | .case_mismatch (inA := inA) .. => omega
  · have hge : p.attempt_count.val ≤ at_.val := by scalar_tac
    simp only [hlt, ↓reduceIte, ok.injEq]
    constructor
    · intro h; subst h; exact .done hge
    · intro w
      match w with
      | .done .. => rfl
      | .outside (below := below) .. => omega
      | .other (below := below) .. => omega
      | .matched_no_echo (below := below) .. => omega
      | .matched_exact (below := below) .. => omega
      | .case_mismatch (below := below) .. => omega

/-- A run of `reply::cased_attempt`. -/
inductive CasedAttemptRun (octInst : message.Octets B) (p : Pending S A)
    (msg : message.Message B R) (test : reply.Answers) : Bool → Prop
  | run {qcount : U16} {b : Bool}
      (question_count : message.Message.question_count octInst msg = ok qcount)
      (walk : CasedAttemptWalk octInst p msg test (qcount != 0#u16) 0#usize b) :
      CasedAttemptRun octInst p msg test b

/-- The effect lemma of `reply::cased_attempt`. -/
theorem cased_attempt_effect (octInst : message.Octets B) (p : Pending S A)
    (msg : message.Message B R) (test : reply.Answers) (b : Bool) :
    reply.cased_attempt octInst p msg test = ok b ↔
      CasedAttemptRun octInst p msg test b := by
  unfold reply.cased_attempt
  rw [Library.bind_eq_ok]
  constructor
  · rintro ⟨qcount, hqc, hwalk⟩
    exact .run hqc ((loop_iff octInst p msg test (qcount != 0#u16) _ 0#usize rfl b).mp hwalk)
  · intro run
    match run with
    | .run (qcount := qcount) (question_count := hqc) (walk := walk) =>
      exact ⟨qcount, hqc, (loop_iff octInst p msg test (qcount != 0#u16) _ 0#usize rfl b).mpr walk⟩

end DnsEffect.Reply
