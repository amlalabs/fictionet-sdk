import DnsEngine.Effect.Message.Read
import DnsEngine.Record.Resolver.Tables
import DnsMessage.Lists

/-! # What a message that was read holds

`Message::read` takes the octets that are one message and keeps a row for each of its
records. The codec's events come between the two: `Holds` keeps them, and the lemmas on the
rows and on the question are read from it. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNotation DnsEffect.Message
open fictionet_proto_dns (dns_message.Record dns_message.Question dns_message.Section)

set_option autoImplicit false

namespace DnsResolver

/-- `kept` are the records of one section, as the codec gave them. -/
abbrev Section (octets : Slice U8) (part : dns_message.Section) :=
  List.Forall₂ fun event record => DnsMessage.RecordsMatch octets part [.Record part event] [record]

/-- `msg` keeps of `octets` what the resolver reads of the message `m`. -/
structure Holds (octets : Slice U8) (msg : message.Message) (m : Dns.Message) : Prop where
  same : msg.octets = octets
  least : 12 ≤ octets.val.length
  most : octets.val.length ≤ 65535
  rows : ∃ answers authorities additionals left,
    msg.records.val = (answers ++ authorities ++ additionals).map rowOf ++ left ∧
    answers.length = msg.answers.val ∧ authorities.length = msg.authorities.val ∧
    additionals.length = msg.additionals.val ∧
    Section octets .Answer answers (m.answer.map .rr) ∧
    Section octets .Authority authorities (m.authority.map .rr) ∧
    Section octets .Additional additionals m.additional
  question : ∃ asked, List.Forall₂
      (fun event question => DnsMessage.QuestionsMatch octets [.Question event] [question])
      asked m.question ∧
    ∀ one, asked = [one] → msg.question_at = one.name.wire.start ∧
      msg.question_end.val = one.name.wire.end.val + 4

/-- What each record of a section tells of its event, the row of that event tells too. -/
theorem Section.rows {octets : Slice U8} {part : dns_message.Section} {α : Type}
    {of : α → Dns.AdditionalRecord} {R : message.RecordAt → α → Prop} {kept : List dns_message.Record}
    {records : List α} (each : Section octets part kept (records.map of))
    (tells : ∀ event, ∀ a ∈ records,
      DnsMessage.RecordsMatch octets part [.Record part event] [of a] → R (rowOf event) a) :
    List.Forall₂ R (kept.map rowOf) records := by
  induction records generalizing kept with
  | nil => cases each; exact .nil
  | cons a records ih =>
    obtain ⟨⟩ | ⟨one, rest⟩ := each
    exact .cons (tells _ a List.mem_cons_self one)
      (ih rest fun event a mem => tells event a (List.mem_cons_of_mem _ mem))

private theorem question_fits {octets : Slice U8} {events : List _} {questions : List Dns.Question}
    (match_ : DnsMessage.QuestionsMatch octets events questions) {question : dns_message.Question}
    (mem : .Question question ∈ events) : question.name.wire.end.val + 4 ≤ octets.val.length := by
  obtain ⟨asked, rfl, each⟩ := match_.list
  obtain ⟨_, mem, ⟨⟩⟩ := List.mem_map.1 mem
  obtain ⟨i, below, rfl⟩ := List.mem_iff_getElem.1 mem
  exact (each.get below (each.length_eq ▸ below)).2.2.2.1

/-- RFC 1035 4.1 and 4.2.2: `read` returns, and what it returns is what the octets are. -/
theorem read_meets (octets : Slice U8) (rows : Slice message.RecordAt) :
    ∃ r left, message.Message.read octets rows = ok (r, left) ∧
      match r with
      | .Err .Malformed => 65535 < octets.val.length ∨
          ∃ e, Dns.decodeLenient wire(octets.val) = .error e
      | .Err (.Records places) => places.val = rows.val.length ∧
          ∃ m, Dns.decodeLenient wire(octets.val) = .ok m ∧
            places.val < m.answer.length + m.authority.length + m.additional.length
      | .Ok msg => ∃ m, Dns.decodeLenient wire(octets.val) = .ok m ∧ Holds octets msg m := by
  by_cases least : 12 ≤ octets.val.length; swap
  · refine ⟨.Err .Malformed, rows, ?_, .inr ?_⟩
    · have : Slice.len octets < 12#usize := by scalar_tac
      simp [message.Message.read, this]
    · simp [Dns.decodeLenient, Dns.decodeWith, Nat.lt_of_not_le least, Bind.bind, Except.bind, throw,
        throwThe, MonadExceptOf.throw]
  by_cases most : octets.val.length ≤ 65535; swap
  · refine ⟨.Err .Malformed, rows, ?_, .inl (Nat.lt_of_not_le most)⟩
    have : Slice.len octets > 65535#usize := by scalar_tac
    simp [message.Message.read, this]
  obtain ⟨reader, place, reader', events, error, start, fold, -, decoded, received, -⟩ :=
    DnsMessage.parse_message_full octets (by scalar_tac)
  have received := received least
  have fits : ∀ question, .Question question ∈ events →
      question.name.wire.end.val + 4 ≤ octets.val.length := by
    intro question mem
    cases got : Dns.receivedQuestions wire(octets.val) with
    | none => rw [got] at received; exact received.2.2.1 _ mem
    | some questions =>
      rw [got] at received
      obtain ⟨_, asked, rest, rfl, -, match_, -, records⟩ := received
      simp only [List.mem_cons, reduceCtorEq, List.mem_append, false_or] at mem
      exact mem.elim (question_fits match_) fun mem => (records _ mem).elim
  obtain ⟨reading, table, taken, run⟩ := read_ends (rows := rows) least most start fold fits
  refine ⟨_, _, run, ?_⟩
  have some_ : events ≠ [] := by
    cases got : Dns.receivedQuestions wire(octets.val) <;> rw [got] at received
    · obtain ⟨-, -, -, _, _, rfl, -⟩ := received; simp
    · obtain ⟨_, _, _, rfl, -⟩ := received; simp
  cases isM : Dns.decodeLenient wire(octets.val) with
  | error e =>
    rw [isM] at decoded
    rw [ite_eq_left (decoded.imp_right fun bad => bad.resolve_right some_)]
    exact .inr ⟨e, rfl⟩
  | ok m =>
    rw [isM] at decoded
    obtain ⟨rfl, whole, h, asked, answers, authorities, additionals, rfl, -, isAsked, -,
      isAnswers, isAuthorities, isAdditionals, -, -, -⟩ := decoded
    obtain ⟨asked, rfl, eachAsked⟩ := isAsked.list
    obtain ⟨answers, rfl, eachAnswer⟩ := isAnswers.list
    obtain ⟨authorities, rfl, eachAuthority⟩ := isAuthorities.list
    obtain ⟨additionals, rfl, eachAdditional⟩ := isAdditionals.list
    have records : recordsOf (.Header h :: (asked.map .Question ++ answers.map (.Record .Answer) ++
        authorities.map (.Record .Authority) ++ additionals.map (.Record .Additional))) =
        answers.map (.Answer, ·) ++ authorities.map (.Authority, ·) ++
          additionals.map (.Additional, ·) := by
      simp [recordsOf, List.filterMap_map]
    have questions : questionsOf (.Header h :: (asked.map .Question ++ answers.map (.Record .Answer) ++
        authorities.map (.Record .Authority) ++ additionals.map (.Record .Additional))) = asked := by
      simp [questionsOf, List.filterMap_map]
    have sizes := eachAnswer.length_eq
    have sizes' := eachAuthority.length_eq
    have sizes'' := eachAdditional.length_eq
    simp only [List.length_map] at sizes sizes'
    cases full : reading.full with
    | true =>
      have over := (taken.over full).1
      rw [records] at over
      simp at over
      simp [whole, taken.size]
      omega
    | false =>
      obtain ⟨⟨left, isTable⟩, isAnswer, isAuthority, isAdditional⟩ := taken.kept full
      rw [records] at isTable isAnswer isAuthority isAdditional
      have asks := taken.first
      have ends := taken.last
      rw [questions] at asks ends
      simp only [Option.isSome_none, Bool.false_eq_true, ne_eq, whole, not_true_eq_false, or_self, ↓reduceIte]
      refine ⟨m, rfl, rfl, least, most, ⟨answers, authorities, additionals, left, ?_, ?_, ?_, ?_,
        eachAnswer, eachAuthority, eachAdditional⟩, asked, eachAsked, ?_⟩
      · simpa [Function.comp_def] using isTable
      · simpa [List.countP_map, Function.comp_def] using isAnswer.symm
      · simpa [List.countP_map, Function.comp_def] using isAuthority.symm
      · simpa [List.countP_map, Function.comp_def] using isAdditional.symm
      · rintro one rfl
        exact ⟨asks one rfl, ends one rfl⟩

/-- A message that was read holds what it was read from. -/
theorem ReadFrom.holds {octets : Slice U8} {msg : message.Message} {m : Dns.Message}
    (read : ReadFrom octets msg m) : Holds octets msg m := by
  obtain ⟨⟨rows, left, run⟩, isM⟩ := read
  obtain ⟨r, left', run', meets⟩ := read_meets octets rows
  obtain ⟨rfl, -⟩ := Prod.mk.inj (DnsEffect.Lib.ok_inj (run.symm.trans run'))
  obtain ⟨m', isM', holds⟩ := meets
  obtain rfl := Except.ok.inj (isM.symm.trans isM')
  exact holds

end DnsResolver
