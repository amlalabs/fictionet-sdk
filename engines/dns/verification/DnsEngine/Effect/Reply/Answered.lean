import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind

/-! # `reply::answered`, the one place proofs read it

`answered` is whether lookup `p` is within its deadline at clock `now`, has
a transmission the test `test` picks (`table::any` with `Answers`'s test),
and asks the reply's question (`question_fits`). `answered_effect` states a
run as `AnsweredRun`, one constructor per outcome; it is the only proof that
unfolds `reply.answered`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Reply

variable {B : Type} {R S A : Usize}

/-- What a run of `answered` answered. -/
inductive AnsweredRun (octInst : message.Octets B) (p : Pending S A) (now : U64)
    (route : Route) (msg : message.Message B R) (test : reply.Answers) : Bool → Prop
  | late (due : p.request.deadline ≤ now) :
      AnsweredRun octInst p now route msg test false
  | unsent (live : ¬ p.request.deadline ≤ now)
      (none : table.any reply.Answers.Insts.Fictionet_engine_dnsTableTestAttempt
        p.attempts p.attempt_count test = ok false) :
      AnsweredRun octInst p now route msg test false
  | sent {b : Bool} (live : ¬ p.request.deadline ≤ now)
      (some : table.any reply.Answers.Insts.Fictionet_engine_dnsTableTestAttempt
        p.attempts p.attempt_count test = ok true)
      (fits : reply.question_fits octInst msg route p = ok b) :
      AnsweredRun octInst p now route msg test b

private theorem answered_of_run {octInst : message.Octets B} {p : Pending S A} {now : U64}
    {route : Route} {msg : message.Message B R} {test : reply.Answers} {b : Bool}
    (run : AnsweredRun octInst p now route msg test b) :
    reply.answered octInst p now route msg test = ok b := by
  cases run with
  | late due =>
    unfold reply.answered
    simp only [due, ↓reduceIte]
  | unsent live none =>
    unfold reply.answered
    simp only [live, ↓reduceIte, none, bind_ok, bind_tc_ok, Bool.false_eq_true]
  | sent live some fits =>
    unfold reply.answered
    simp only [live, ↓reduceIte, some, bind_ok, bind_tc_ok, fits]

private theorem run_of_answered {octInst : message.Octets B} {p : Pending S A} {now : U64}
    {route : Route} {msg : message.Message B R} {test : reply.Answers} {b : Bool}
    (h : reply.answered octInst p now route msg test = ok b) :
    AnsweredRun octInst p now route msg test b := by
  unfold reply.answered at h
  by_cases due : p.request.deadline ≤ now
  · simp only [due, ↓reduceIte] at h
    rw [← ok_inj h]
    exact .late due
  · simp only [due, ↓reduceIte] at h
    obtain ⟨any, hany, h⟩ := bind_ok_inv h
    cases any with
    | true =>
      simp only [↓reduceIte] at h
      exact .sent due hany h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [← ok_inj h]
      exact .unsent due hany

/-- The effect lemma of `reply::answered`. -/
theorem answered_effect (octInst : message.Octets B) (p : Pending S A) (now : U64)
    (route : Route) (msg : message.Message B R) (test : reply.Answers) (b : Bool) :
    reply.answered octInst p now route msg test = ok b ↔
      AnsweredRun octInst p now route msg test b :=
  ⟨run_of_answered, answered_of_run⟩

end DnsEffect.Reply
