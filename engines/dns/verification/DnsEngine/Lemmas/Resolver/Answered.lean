import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Lib.RouteSame
import DnsEngine.Effect.Table.Any
import DnsEngine.Effect.Reply.AnswersTest
import DnsEngine.Effect.Reply.Answered

/-! # What `reply::answered` shows

`answers_of_eq` states `Answers`'s test on one transmission as `answersOf`
(same ID, same route, a size the route allows), read through
`DnsEffect.Reply.answers_test_effect`; `answered_true` says what
`reply::answered` answering true shows (`AnsweredTrue`): the lookup is within
its deadline, a transmission in flight passes the test, and the reply fits
its question. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEngineReplyLookup

variable {B : Type} {S A R : Std.Usize}

/-- What `Answers`'s test answers on transmission `row`: same ID, same route,
and a size the route allows. -/
def answersOf (t : reply.Answers) (row : Attempt) : Bool :=
  if row.id = t.id then
    DnsEffect.Lib.routeSame row.route t.route && DnsEffect.Reply.answersSizeFits t row
  else false

theorem answers_of_eq (t : reply.Answers) (row : Attempt) :
    reply.Answers.Insts.Fictionet_engine_dnsTableTestAttempt.test t row = ok (answersOf t row) := by
  rw [DnsEffect.Reply.answers_test_effect]
  unfold answersOf
  split
  · rename_i hid
    cases hs : DnsEffect.Lib.routeSame row.route t.route with
    | true => exact .matched hid (by rw [DnsEffect.Lib.route_same_eq, hs])
    | false => exact .other_route hid (by rw [DnsEffect.Lib.route_same_eq, hs])
  · rename_i hid
    exact .other_id hid

/-- A transmission the test takes has the reply's ID. -/
theorem answers_id {t : reply.Answers} {row : Attempt}
    (h : reply.Answers.Insts.Fictionet_engine_dnsTableTestAttempt.test t row = ok true) :
    row.id = t.id := by
  obtain ⟨b, hbt, run⟩ : ∃ b, b = true ∧ DnsEffect.Reply.AnswersTestRun t row b :=
    ⟨_, rfl, (DnsEffect.Reply.answers_test_effect t row true).mp h⟩
  cases run with
  | other_id _ => cases hbt
  | other_route _ _ => cases hbt
  | matched id _ => exact id

/-- What `answered` returning true shows: the client's deadline has not
passed, a transmission in flight passes the test, and the reply's question
fits the lookup. -/
structure AnsweredTrue (octInst : message.Octets B) (p : Pending S A) (now : Std.U64)
    (route : Route) (msg : message.Message B R) (test : reply.Answers) : Prop where
  live : now.val < p.request.deadline.val
  sent : ∃ (i : Nat) (hi : i < A.val), i < p.attempt_count.val ∧
    reply.Answers.Insts.Fictionet_engine_dnsTableTestAttempt.test test
      (p.attempts.val[i]'(by rw [p.attempts.property]; exact hi)) = ok true
  fits : reply.question_fits octInst msg route p = ok true

/-- `reply::answered` holds only for a lookup within its deadline, with a
transmission the test takes, whose question the reply fits. -/
theorem answered_true (octInst : message.Octets B)
    (p : Pending S A) (now : Std.U64) (route : Route) (msg : message.Message B R)
    (test : reply.Answers)
    (h : reply.answered octInst p now route msg test = ok true) :
    AnsweredTrue octInst p now route msg test := by
  cases (DnsEffect.Reply.answered_effect octInst p now route msg test true).mp h with
  | sent live hsome fits =>
    have hany := DnsEffect.Table.any_eq reply.Answers.Insts.Fictionet_engine_dnsTableTestAttempt
      p.attempts p.attempt_count test (answersOf test)
      (fun a _ => answers_of_eq test a)
    have htrue := DnsEffect.Lib.ok_inj (hsome.symm.trans hany)
    obtain ⟨a, ha, hpa⟩ := List.any_eq_true.mp htrue.symm
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ha
    have hlen : p.attempts.val.length = A.val := p.attempts.property
    simp only [DnsEffect.Table.live, List.length_take, hlen] at hi
    simp only [DnsEffect.Table.live, List.getElem_take] at hget
    exact {
      live := by scalar_tac
      sent := ⟨i, by omega, by omega, by rw [answers_of_eq, hget, hpa]⟩
      fits := fits }

end DnsEngineReplyLookup
