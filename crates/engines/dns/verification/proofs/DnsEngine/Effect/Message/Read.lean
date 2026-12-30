import DnsMessage
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Message.Take
import DnsEngine.Effect.Responder.Read.Read

/-! # `Message::read`, the one place proofs read it

`read` runs the codec's reader, turn by turn, and keeps each event with `take`. The codec's
theorems speak of the same turns as steps of a fold (`DnsMessage.parseStep`), so the loop
gives the end of that fold and what `take` made of its events (`read_follows`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib
open fictionet_proto_dns.dns_message (Event ReadMessage)

set_option autoImplicit false

namespace DnsEffect.Message

/-- How the loop ended, by the last state of the fold. -/
def turnOf (error : Option fictionet_proto_dns.dns_message.Error) (done : Bool) : message.Turn :=
  if done then (if error.isSome then .Failed else .Last) else .More

/-- `take` for one event after another. -/
def takes (kept : message.Reading × Slice message.RecordAt) (events : List Event) :
    Result (message.Reading × Slice message.RecordAt) :=
  events.foldlM (fun kept event => message.take kept.1 kept.2 event) kept

private theorem loop_stops {ended : message.Turn} {octets : Slice U8}
    {table : Slice message.RecordAt} {reader : ReadMessage} {reading : message.Reading}
    {place turns : Usize} (done : ended ≠ .More ∨ turns.val = 0) :
    message.Message.read_loop ended octets table reader reading place turns =
      ok (table, reading, place, ended) := by
  rw [message.Message.read_loop.eq_def]
  cases ended with
  | More =>
    have none_ : ¬ turns > 0#usize := by
      rcases done with done | done
      · exact absurd rfl done
      · scalar_tac
    simp [none_]
  | Last | Failed => simp

private theorem read_follows {octets : Slice U8} (steps : List Nat) :
    ∀ {place : Usize} {reader : ReadMessage} {events : List Event} {last : DnsMessage.ParseState},
      steps.foldlM (DnsMessage.parseStep octets) (place, reader, events, none, false) = ok last →
      ∃ new, last.2.2.1 = events ++ new ∧ new.length ≤ steps.length ∧
        ∀ {kept kept' : message.Reading × Slice message.RecordAt} {turns : Usize},
          turns.val = steps.length → takes kept new = ok kept' →
          message.Message.read_loop .More octets kept.2 reader kept.1 place turns =
            ok (kept'.2, kept'.1, last.1, turnOf last.2.2.2.1 last.2.2.2.2) := by
  induction steps with
  | nil =>
    rintro place reader events last fold
    obtain rfl := ok_inj fold
    refine ⟨[], by simp, le_refl _, fun count taken => ?_⟩
    obtain rfl := ok_inj taken
    exact loop_stops (.inr count)
  | cons step steps ih =>
    intro place reader events last fold
    rw [List.foldlM_cons] at fold
    obtain ⟨state, one, fold⟩ := bind_ok_inv fold
    simp only [DnsMessage.parseStep, Bool.false_eq_true, ↓reduceIte] at one
    obtain ⟨⟨eaten, reader1⟩, ran, one⟩ := bind_ok_inv one
    obtain ⟨⟨polled, reader2⟩, next, one⟩ := bind_ok_inv one
    -- One turn of the loop: the reader runs and is asked for an event.
    have turn {turns : Usize} (count : turns.val = (step :: steps).length) :
        ∃ less, less.val = steps.length ∧ turns - 1#usize = ok less ∧ turns > 0#usize := by
      obtain ⟨less, isLess, lessVal⟩ := usize_pred turns (by simp [count])
      exact ⟨less, by simp [lessVal, count], isLess, by scalar_tac⟩
    have ends {state' : DnsMessage.ParseState} (same : state' = state) (done : state'.2.2.2.2 = true) :
        last = state' := by
      subst same
      rw [DnsMessage.fold_stopped _ _ _ done] at fold
      exact (ok_inj fold).symm
    cases polled with
    | none =>
      obtain ⟨⟨result, reader3⟩, ended, one⟩ := bind_ok_inv one
      cases result <;>
      · obtain rfl := ends (ok_inj one) rfl
        refine ⟨[], by simp, by simp, fun count taken => ?_⟩
        obtain rfl := ok_inj taken
        obtain ⟨less, -, isLess, some_⟩ := turn count
        rw [message.Message.read_loop.eq_def]
        simp only [some_, Responder.Read.rest_eq]
        simp [ran, next, ended, isLess, lift, loop_stops, turnOf]
    | some polled =>
      cases polled with
      | Err error =>
        obtain rfl := ends (ok_inj one) rfl
        refine ⟨[], by simp, by simp, fun count taken => ?_⟩
        obtain rfl := ok_inj taken
        obtain ⟨less, -, isLess, some_⟩ := turn count
        rw [message.Message.read_loop.eq_def]
        simp only [some_, Responder.Read.rest_eq]
        simp [ran, next, isLess, lift, loop_stops, turnOf]
      | Ok fed =>
        cases fed with
        | Last event =>
          obtain rfl := ends (ok_inj one) rfl
          refine ⟨[event], rfl, by simp, fun count taken => ?_⟩
          obtain ⟨⟨reading, table⟩, one, rest⟩ := bind_ok_inv taken
          obtain rfl := ok_inj rest
          obtain ⟨less, -, isLess, some_⟩ := turn count
          rw [message.Message.read_loop.eq_def]
          simp only [some_, Responder.Read.rest_eq]
          simp [ran, next, isLess, lift, one, loop_stops, turnOf]
        | More event =>
          obtain rfl := ok_inj one
          obtain ⟨new, isNew, few, rest⟩ := ih fold
          refine ⟨event :: new, by simp [isNew], by simpa using few, fun count taken => ?_⟩
          obtain ⟨⟨reading, table⟩, one, taken⟩ := bind_ok_inv taken
          obtain ⟨less, lessVal, isLess, some_⟩ := turn count
          rw [message.Message.read_loop.eq_def]
          simp only [some_, Responder.Read.rest_eq]
          simp [ran, next, isLess, lift, one, rest lessVal taken]

private theorem takes_ok {rows : Slice message.RecordAt} {events : List Event} :
    ∀ {seen reading table}, Taken rows seen reading table →
      (∀ question, .Question question ∈ events → question.name.wire.end.val + 4 ≤ Usize.max) →
      seen.length + events.length ≤ Usize.max →
      ∃ kept, takes (reading, table) events = ok kept ∧ Taken rows (seen ++ events) kept.1 kept.2 := by
  induction events with
  | nil => exact fun taken _ _ => ⟨_, rfl, by simpa using taken⟩
  | cons event events ih =>
    intro seen reading table taken fits room
    simp only [List.length_cons] at room
    obtain ⟨reading1, table1, one, taken⟩ :=
      take_ok taken (event := event) (fun _ is_ => fits _ (is_ ▸ List.mem_cons_self)) (by omega)
    obtain ⟨kept, rest, taken⟩ := ih taken (fun _ mem => fits _ (List.mem_cons_of_mem _ mem))
      (by simp; omega)
    exact ⟨kept, by simpa [takes, one] using rest, by simpa using taken⟩

/-- What `read` returns, from the end of the codec's fold. -/
theorem read_ends {octets : Slice U8} {rows : Slice message.RecordAt} {reader reader' : ReadMessage}
    {place : Usize} {events : List Event} {error : Option fictionet_proto_dns.dns_message.Error}
    (least : 12 ≤ octets.val.length) (most : octets.val.length ≤ 65535)
    (start : fictionet_proto_dns.dns_message.Message.parser = ok reader)
    (fold : (List.range (octets.val.length + 2)).foldlM (DnsMessage.parseStep octets)
      (0#usize, reader, [], none, false) = ok (place, reader', events, error, true))
    (fits : ∀ question, .Question question ∈ events →
      question.name.wire.end.val + 4 ≤ octets.val.length) :
    ∃ reading table, Taken rows events reading table ∧
      message.Message.read octets rows = ok (
        if error.isSome ∨ place.val ≠ octets.val.length then .Err .Malformed
        else if reading.full then .Err (.Records (Slice.len table))
        else .Ok {
          octets, records := table, question_at := reading.question_at
          question_end := reading.question_end, answers := reading.answers
          authorities := reading.authorities, additionals := reading.additionals }, table) := by
  obtain ⟨_, rfl, few, follows⟩ := read_follows _ fold
  simp only [List.length_range] at few
  obtain ⟨turns, isTurns, turnsVal⟩ := add_ok (a := Slice.len octets) (b := 2#usize) (by scalar_tac)
  obtain ⟨⟨reading, table⟩, taken, is_⟩ := takes_ok (rows := rows) (seen := [])
    (reading := ⟨0#usize, 0#usize, 0#usize, 0#usize, 0#usize, 0#usize, false⟩) (table := rows)
    (by constructor <;> simp [recordsOf, questionsOf])
    (fun question mem => (fits question mem).trans (by scalar_tac)) (by simp; scalar_tac)
  refine ⟨reading, table, by simpa using is_, ?_⟩
  have loop := follows (turns := turns) (by simpa using turnsVal) taken
  have inside : ¬ (Slice.len octets < 12#usize) ∧ ¬ (Slice.len octets > 65535#usize) := by
    constructor <;> scalar_tac
  simp only [message.Message.read, inside, start, isTurns, loop, bind_ok]
  cases error <;> by_cases whole : place.val = octets.val.length <;> cases full : reading.full <;>
    simp [turnOf, whole, full]

end DnsEffect.Message
