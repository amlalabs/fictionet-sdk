import FictionetEngineDns
import DnsEngine.Effect.Lib.Search

/-! # `message::take`, the one place proofs read it

`take` keeps what the resolver needs of one event of the codec: where the first question
starts and the last one ends, and a row for each record, counted by its section. `Taken`
says what it kept of the events so far. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib
open fictionet_proto_dns.dns_message (Event Record Section)

set_option autoImplicit false

namespace DnsEffect.Message

/-- The row that is kept of a record. -/
def rowOf (record : Record) : message.RecordAt :=
  { kind := record.kind, «class» := record.class, ttl_s := record.ttl,
    name_at := UScalar.cast .U16 record.name.wire.start,
    data_start := UScalar.cast .U16 record.data.start, data_end := UScalar.cast .U16 record.data.end }

/-- The records among the events, each with its section. -/
def recordsOf (events : List Event) : List (Section × Record) :=
  events.filterMap fun | .Record part record => some (part, record) | _ => none

/-- The questions among the events. -/
def questionsOf (events : List Event) : List fictionet_proto_dns.dns_message.Question :=
  events.filterMap fun | .Question question => some question | _ => none

/-- What is kept of the events `seen`, in a table that held `rows`. -/
structure Taken (rows : Slice message.RecordAt) (seen : List Event) (reading : message.Reading)
    (table : Slice message.RecordAt) : Prop where
  size : table.val.length = rows.val.length
  few : reading.answers.val + reading.authorities.val + reading.additionals.val ≤ rows.val.length
  over : reading.full = true → rows.val.length < (recordsOf seen).length ∧
    reading.answers.val + reading.authorities.val + reading.additionals.val = rows.val.length
  kept : reading.full = false →
    (∃ left, table.val = (recordsOf seen).map (fun each => rowOf each.2) ++ left) ∧
    reading.answers.val = (recordsOf seen).countP (· matches (.Answer, _)) ∧
    reading.authorities.val = (recordsOf seen).countP (· matches (.Authority, _)) ∧
    reading.additionals.val = (recordsOf seen).countP (· matches (.Additional, _))
  asked : reading.questions.val = (questionsOf seen).length
  first : ∀ question ∈ (questionsOf seen).head?, reading.question_at = question.name.wire.start
  last : ∀ question ∈ (questionsOf seen).getLast?,
    reading.question_end.val = question.name.wire.end.val + 4

theorem add_ok {a b : Usize} (fits : a.val + b.val ≤ Usize.max) :
    ∃ c, a + b = ok c ∧ c.val = a.val + b.val := by
  simpa using ok_of_spec (UScalar.add_spec (x := a) (y := b) (by scalar_tac))

private theorem counted (records : List (Section × Record)) :
    records.countP (· matches (.Answer, _)) + records.countP (· matches (.Authority, _)) +
      records.countP (· matches (.Additional, _)) = records.length := by
  induction records with
  | nil => rfl
  | cons each rest ih =>
    obtain ⟨part, record⟩ := each
    cases part <;> simp <;> omega

variable {rows table : Slice message.RecordAt} {seen : List Event} {reading : message.Reading}

private theorem keep_ok (taken : Taken rows seen reading table) (part : Section) (record : Record) :
    ∃ reading' table', message.keep reading table part record = ok (reading', table') ∧
      Taken rows (seen ++ [.Record part record]) reading' table' := by
  have most := table.property
  have size := taken.size
  have few := taken.few
  obtain ⟨sum, isSum, sumVal⟩ :=
    add_ok (a := reading.answers) (b := reading.authorities) (by scalar_tac)
  obtain ⟨place, isPlace, placeVal⟩ := add_ok (a := sum) (b := reading.additionals) (by scalar_tac)
  have more : recordsOf (seen ++ [.Record part record]) = recordsOf seen ++ [(part, record)] := by
    simp [recordsOf]
  have same : questionsOf (seen ++ [.Record part record]) = questionsOf seen := by
    simp [questionsOf]
  simp only [message.keep, isSum, isPlace, bind_ok]
  by_cases past : place ≥ Slice.len table
  · have past' : rows.val.length ≤ place.val := by scalar_tac
    refine ⟨_, _, by rw [ite_eq_left past], ?_⟩
    exact {
      size, few
      over := fun _ => by
        refine ⟨?_, by dsimp only; omega⟩
        rw [more, List.length_append]
        cases full : reading.full with
        | true => have := (taken.over full).1; simp; omega
        | false =>
          obtain ⟨-, answers, authorities, additionals⟩ := taken.kept full
          have := counted (recordsOf seen)
          simp; omega
      kept := nofun
      asked := same ▸ taken.asked, first := same ▸ taken.first, last := same ▸ taken.last }
  · have free : place.val < table.val.length := by scalar_tac
    have open_ : reading.full = false := by
      cases full : reading.full with
      | true => have := (taken.over full).2; omega
      | false => rfl
    obtain ⟨⟨left, tableVal⟩, answers, authorities, additionals⟩ := taken.kept open_
    have total := counted (recordsOf seen)
    have at_ : place.val = ((recordsOf seen).map fun each => rowOf each.2).length := by simp; omega
    have written : ∃ left, (Slice.set table place (rowOf record)).val =
        (recordsOf (seen ++ [.Record part record])).map (fun each => rowOf each.2) ++ left := by
      cases left with
      | nil => simp [tableVal] at free; omega
      | cons _ left => exact ⟨left, by simp [more, tableVal, at_]⟩
    rw [ite_eq_right past]
    have fits : ∀ {n : Usize}, n.val ≤ place.val → ∃ c, n + 1#usize = ok c ∧ c.val = n.val + 1 :=
      fun below => by simpa using add_ok (b := 1#usize) (by scalar_tac)
    obtain ⟨answers', isAnswers, answersVal⟩ := fits (n := reading.answers) (by omega)
    obtain ⟨authorities', isAuthorities, authoritiesVal⟩ := fits (n := reading.authorities) (by omega)
    obtain ⟨additionals', isAdditionals, additionalsVal⟩ := fits (n := reading.additionals) (by omega)
    have slot : Slice.index_mut_usize table place = ok (table.val[place.val], Slice.set table place) := by
      simp [Slice.index_mut_usize, index_eq _ _ free]
    simp only [lift, bind_ok, slot]
    cases part <;> simp only [isAnswers, isAuthorities, isAdditionals, bind_ok]
    all_goals
      refine ⟨_, _, rfl, ?_⟩
      exact {
        size := by simpa using size
        few := by dsimp only; omega
        over := by simp [open_]
        kept := fun _ => ⟨written, by simp [more, answers, answersVal],
          by simp [more, authorities, authoritiesVal], by simp [more, additionals, additionalsVal]⟩
        asked := same ▸ taken.asked, first := same ▸ taken.first, last := same ▸ taken.last }

/-- `take` keeps an event, whatever the message is. -/
theorem take_ok (taken : Taken rows seen reading table) {event : Event}
    (fits : ∀ question, event = .Question question → question.name.wire.end.val + 4 ≤ Usize.max)
    (room : seen.length < Usize.max) :
    ∃ reading' table', message.take reading table event = ok (reading', table') ∧
      Taken rows (seen ++ [event]) reading' table' := by
  cases event with
  | Header header =>
    have records : recordsOf (seen ++ [.Header header]) = recordsOf seen := by simp [recordsOf]
    have same : questionsOf (seen ++ [.Header header]) = questionsOf seen := by simp [questionsOf]
    exact ⟨_, _, rfl, {
      size := taken.size, few := taken.few
      over := records ▸ taken.over, kept := records ▸ taken.kept
      asked := same ▸ taken.asked, first := same ▸ taken.first, last := same ▸ taken.last }⟩
  | Record part record => exact keep_ok taken part record
  | Question question =>
    have same : recordsOf (seen ++ [.Question question]) = recordsOf seen := by simp [recordsOf]
    have more : questionsOf (seen ++ [.Question question]) = questionsOf seen ++ [question] := by
      simp [questionsOf]
    have few : (questionsOf seen).length ≤ seen.length := List.length_filterMap_le _ _
    obtain ⟨last, isLast, lastVal⟩ :=
      add_ok (a := question.name.wire.end) (b := 4#usize) (by simpa using fits _ rfl)
    have asked := taken.asked
    obtain ⟨count, isCount, countVal⟩ :=
      add_ok (a := reading.questions) (b := 1#usize) (by scalar_tac)
    refine ⟨{ reading with
      questions := count, question_end := last
      question_at := if reading.questions = 0#usize then question.name.wire.start
        else reading.question_at }, table, ?_, ?_⟩
    · simp only [message.take]
      split <;> simp [isLast, isCount]
    · exact {
        size := taken.size, few := taken.few
        over := same ▸ taken.over, kept := same ▸ taken.kept
        asked := by simp [more, countVal, asked]
        first := by
          intro head isHead
          cases before : questionsOf seen with
          | nil =>
            have zero : reading.questions = 0#usize := UScalar.eq_of_val_eq (by simp [asked, before])
            simp_all
          | cons one rest =>
            have some_ : reading.questions ≠ 0#usize := fun zero => by simp [zero, before] at asked
            have := taken.first head
            simp_all
        last := by simp [more, lastVal] }

end DnsEffect.Message
