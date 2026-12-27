import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Lib.Scalar
import DnsEngine.Effect.Route.Same
import DnsEngine.Effect.Reply.AnswersTest
import DnsEngine.Effect.Reply.CasedAttempt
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

private theorem cased_attempt_walk_true {octInst : message.Octets B}
    {p : Pending S A} {msg : message.Message B R} {test : reply.Answers} {echoed : Bool}
    {at_ : Std.Usize} {b : Bool}
    (w : DnsEffect.Reply.CasedAttemptWalk octInst p msg test echoed at_ b) (hb : b = true) :
    ∃ (i : Nat) (hi : i < A.val), i < p.attempt_count.val ∧
      reply.Answers.Insts.Fictionet_engine_dnsTableTestAttempt.test test
        (p.attempts.val[i]'(by rw [p.attempts.property]; exact hi)) = ok true := by
  match w with
  | .done .. => cases hb
  | .outside (rest := rest) .. => exact cased_attempt_walk_true rest hb
  | .other (rest := rest) .. => exact cased_attempt_walk_true rest hb
  | .matched_no_echo (at_ := at_) (row := row) (below := below) (inA := inA) (read := read)
      (passed := passed) .. =>
    have hl : at_.val < p.attempts.val.length := by rw [p.attempts.property]; exact inA
    have hidx := DnsEffect.Lib.array_index_ok p.attempts at_ hl
    have hrow : p.attempts.val[at_.val]'hl = row := DnsEffect.Lib.ok_inj (hidx.symm.trans read)
    exact ⟨at_.val, inA, below, by rw [hrow]; exact passed⟩
  | .matched_exact (at_ := at_) (row := row) (below := below) (inA := inA) (read := read)
      (passed := passed) .. =>
    have hl : at_.val < p.attempts.val.length := by rw [p.attempts.property]; exact inA
    have hidx := DnsEffect.Lib.array_index_ok p.attempts at_ hl
    have hrow : p.attempts.val[at_.val]'hl = row := DnsEffect.Lib.ok_inj (hidx.symm.trans read)
    exact ⟨at_.val, inA, below, by rw [hrow]; exact passed⟩
  | .case_mismatch (rest := rest) .. => exact cased_attempt_walk_true rest hb

/-- `reply::answered` holds only for a lookup within its deadline, with a
transmission the test takes, whose question the reply fits. -/
theorem answered_true (octInst : message.Octets B)
    (p : Pending S A) (now : Std.U64) (route : Route) (msg : message.Message B R)
    (test : reply.Answers)
    (h : reply.answered octInst p now route msg test = ok true) :
    AnsweredTrue octInst p now route msg test := by
  match (DnsEffect.Reply.answered_effect octInst p now route msg test true).mp h with
  | .sent (live := live) (some := hsome) (fits := fits) .. =>
    match (DnsEffect.Reply.cased_attempt_effect octInst p msg test true).mp hsome with
    | .run (walk := walk) .. =>
      exact {
        live := by scalar_tac
        sent := cased_attempt_walk_true walk rfl
        fits := fits }

end DnsEngineReplyLookup
