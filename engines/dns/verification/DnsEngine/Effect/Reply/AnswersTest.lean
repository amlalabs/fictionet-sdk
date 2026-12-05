import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Reply.Offered

/-! # `Answers`'s test on a transmission, the one place proofs read it

A reply with ID `t.id`, on route `t.route` and of `t.size` octets answers a
transmission (`Answers`'s `Test<Attempt>` instance) when it has the same ID
and route, and the size is within the transmission's offer on UDP
(`offered`) or within 65,535 octets on TCP. `answers_test_effect` states a
run as `AnswersTestRun`; it is the only proof that unfolds
`reply.Answers.Insts.Fictionet_engine_dnsTableTestAttempt.test`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Reply

/-- Whether the reply's size fits what transmission `row` allows on the
reply's route. -/
def answersSizeFits (t : reply.Answers) (row : Attempt) : Bool :=
  match t.route with
  | .Udp _ _ => decide (t.size ≤ offeredSize row.opt)
  | .Tcp _ => decide (t.size ≤ 65535#usize)

/-- What a run of `Answers`'s test on transmission `row` answered. -/
inductive AnswersTestRun (t : reply.Answers) (row : Attempt) : Bool → Prop
  | other_id (ne : row.id ≠ t.id) : AnswersTestRun t row false
  | other_route (id : row.id = t.id) (same : Route.same row.route t.route = ok false) :
      AnswersTestRun t row false
  | matched (id : row.id = t.id) (same : Route.same row.route t.route = ok true) :
      AnswersTestRun t row (answersSizeFits t row)

private theorem answers_test_size (t : reply.Answers) (row : Attempt) :
    (match t.route with
      | Route.Udp _ _ => do
        let i ← reply.offered row.opt
        ok (decide (t.size ≤ i))
      | Route.Tcp _ => ok (decide (t.size ≤ 65535#usize)) : Result Bool) =
      ok (answersSizeFits t row) := by
  unfold answersSizeFits
  cases t.route <;> simp [offered_eq]

private theorem answers_test_of_run {t : reply.Answers} {row : Attempt} {b : Bool}
    (run : AnswersTestRun t row b) :
    reply.Answers.Insts.Fictionet_engine_dnsTableTestAttempt.test t row = ok b := by
  cases run with
  | other_id ne =>
    unfold reply.Answers.Insts.Fictionet_engine_dnsTableTestAttempt.test
    have hne : (row.id != t.id) = true := by simpa [bne_iff_ne] using ne
    simp only [hne, ↓reduceIte]
  | other_route id same =>
    unfold reply.Answers.Insts.Fictionet_engine_dnsTableTestAttempt.test
    simp only [id, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, same, bind_ok, bind_tc_ok]
  | matched id same =>
    unfold reply.Answers.Insts.Fictionet_engine_dnsTableTestAttempt.test
    simp only [id, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, same, bind_ok, bind_tc_ok]
    exact answers_test_size t row

private theorem run_of_answers_test {t : reply.Answers} {row : Attempt} {b : Bool}
    (h : reply.Answers.Insts.Fictionet_engine_dnsTableTestAttempt.test t row = ok b) :
    AnswersTestRun t row b := by
  unfold reply.Answers.Insts.Fictionet_engine_dnsTableTestAttempt.test at h
  by_cases ne : row.id = t.id
  · simp only [ne, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨same, hsame, h⟩ := bind_ok_inv h
    cases same with
    | true =>
      simp only [↓reduceIte] at h
      have hb : b = answersSizeFits t row := by
        unfold answersSizeFits
        cases hr : t.route with
        | Udp l r =>
          rw [hr] at h
          simp only [offered_eq, bind_ok, bind_tc_ok] at h
          exact (ok_inj h).symm
        | Tcp k =>
          rw [hr] at h
          exact (ok_inj h).symm
      rw [hb]
      exact .matched ne hsame
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [← ok_inj h]
      exact .other_route ne hsame
  · have hne : (row.id != t.id) = true := by simpa [bne_iff_ne] using ne
    simp only [hne, ↓reduceIte] at h
    rw [← ok_inj h]
    exact .other_id ne

/-- The effect lemma of `Answers`'s test. -/
theorem answers_test_effect (t : reply.Answers) (row : Attempt) (b : Bool) :
    reply.Answers.Insts.Fictionet_engine_dnsTableTestAttempt.test t row = ok b ↔
      AnswersTestRun t row b :=
  ⟨run_of_answers_test, answers_test_of_run⟩

end DnsEffect.Reply
