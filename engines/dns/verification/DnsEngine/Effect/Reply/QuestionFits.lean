import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind

/-! # `reply::question_fits`, the one place proofs read it

`question_fits` is whether a reply's question section fits lookup `p`'s
current question: one question that matches it, or none on TCP (RFC 7766
section 7). `question_fits_effect` states a run as `QuestionFitsRun`, one
constructor per outcome; it is the only proof that unfolds
`reply.question_fits`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Reply

variable {B : Type} {R S A : Usize}

/-- Whether a reply with no question fits: on TCP only. -/
def emptyQuestionFits (route : Route) : Bool :=
  match route with
  | .Udp _ _ => false
  | .Tcp _ => true

/-- What a run of `question_fits` answered: by the route with no question,
no with more than one, and whether the one question is the lookup's. -/
inductive QuestionFitsRun (octInst : message.Octets B) (msg : message.Message B R)
    (route : Route) (p : Pending S A) : Bool → Prop
  | empty (count : message.Message.question_count octInst msg = ok 0#u16) :
      QuestionFitsRun octInst msg route p (emptyQuestionFits route)
  | many {n : U16} (count : message.Message.question_count octInst msg = ok n)
      (some : n ≠ 0#u16) (more : n ≠ 1#u16) :
      QuestionFitsRun octInst msg route p false
  | one {b : Bool} (count : message.Message.question_count octInst msg = ok 1#u16)
      (is : message.Message.question_is octInst msg p.current p.request.question.qtype
        p.request.question.qclass = ok b) :
      QuestionFitsRun octInst msg route p b

private theorem question_fits_of_run {octInst : message.Octets B} {msg : message.Message B R}
    {route : Route} {p : Pending S A} {b : Bool} (run : QuestionFitsRun octInst msg route p b) :
    reply.question_fits octInst msg route p = ok b := by
  cases run with
  | empty count =>
    unfold reply.question_fits
    simp only [count, bind_ok, bind_tc_ok, ↓reduceIte]
    cases route <;> rfl
  | many count some more =>
    unfold reply.question_fits
    simp only [count, bind_ok, bind_tc_ok, some, more, ↓reduceIte, bne_iff_ne, ne_eq,
      not_false_eq_true]
  | one count is =>
    unfold reply.question_fits
    simp only [count, bind_ok, bind_tc_ok, is]
    rfl

private theorem run_of_question_fits {octInst : message.Octets B} {msg : message.Message B R}
    {route : Route} {p : Pending S A} {b : Bool}
    (h : reply.question_fits octInst msg route p = ok b) :
    QuestionFitsRun octInst msg route p b := by
  unfold reply.question_fits at h
  obtain ⟨n, count, h⟩ := bind_ok_inv h
  by_cases h0 : n = 0#u16
  · subst h0
    simp only [↓reduceIte] at h
    have : b = emptyQuestionFits route := by
      cases route <;> exact (ok_inj h).symm
    rw [this]
    exact .empty count
  · simp only [h0, ↓reduceIte] at h
    by_cases h1 : n = 1#u16
    · subst h1
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
      exact .one count h
    · have hne : (n != 1#u16) = true := by simpa [bne_iff_ne] using h1
      simp only [hne, ↓reduceIte] at h
      rw [← ok_inj h]
      exact .many count h0 h1

/-- The effect lemma of `reply::question_fits`. -/
theorem question_fits_effect (octInst : message.Octets B) (msg : message.Message B R)
    (route : Route) (p : Pending S A) (b : Bool) :
    reply.question_fits octInst msg route p = ok b ↔ QuestionFitsRun octInst msg route p b :=
  ⟨run_of_question_fits, question_fits_of_run⟩

end DnsEffect.Reply
