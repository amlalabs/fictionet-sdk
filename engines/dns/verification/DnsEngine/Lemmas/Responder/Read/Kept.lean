import FictionetEngineDns
import DnsMessage
import DnsEngine.Effect.Responder.Read.Take

/-! # What the responder's query keeps of the reader's events

`Kept query evs` says the query read from the events `evs` holds their first
question and how many questions, and their first OPT record of the
additional section and how many. `take_kept`: `responder::read::take` keeps
`Kept` as the events grow by one (read through `take_effect`).
`KeptFields` names `Kept`'s four facts. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResponderRead

/-- The fields of a question `take` keeps: its name's span, QTYPE and QCLASS. -/
def askedFields (a : responder.read.Asked) : fictionet_codec.parse.Span × Std.U16 × Std.U16 :=
  (a.name, a.kind, a.class)

/-- The fields of an OPT record `take` keeps: its CLASS (the payload size) and TTL. -/
def optFields (o : responder.read.Opt) : Std.U16 × Std.U32 :=
  (o.payload, o.ttl)

/-- The first question among events, the fields `take` keeps of it. -/
def firstAsked (evs : List fictionet_proto_dns.dns_message.Event) :
    Option (fictionet_codec.parse.Span × Std.U16 × Std.U16) :=
  evs.findSome? fun e => match e with
    | .Question a => some (a.name.wire, a.kind, a.class)
    | _ => none

/-- Whether an event is an OPT record of the additional section. -/
def isOptEvent : fictionet_proto_dns.dns_message.Event → Bool
  | .Record .Additional r => r.kind == 41#u16
  | _ => false

/-- Whether an event is a question. -/
def isQuestionEvent : fictionet_proto_dns.dns_message.Event → Bool
  | .Question _ => true
  | _ => false

/-- The first OPT record among events, the fields `take` keeps of it. -/
def firstOpt (evs : List fictionet_proto_dns.dns_message.Event) : Option (Std.U16 × Std.U32) :=
  evs.findSome? fun e => match e with
    | .Record .Additional r => if r.kind = 41#u16 then some (r.class, r.ttl) else none
    | _ => none

/-- What a query read from the events `evs` holds: their first question
and how many questions, their first OPT record of the additional section
and how many. -/
def Kept (query : responder.read.Query) (evs : List fictionet_proto_dns.dns_message.Event) : Prop :=
  query.first.map askedFields = firstAsked evs ∧ query.questions.val = evs.countP isQuestionEvent ∧
  query.opt.map optFields = firstOpt evs ∧ query.opts.val = evs.countP isOptEvent

theorem firstAsked_none (evs : List fictionet_proto_dns.dns_message.Event)
    (h : evs.countP isQuestionEvent = 0) : firstAsked evs = none := by
  induction evs with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | Question a => simp [List.countP_cons, isQuestionEvent] at h
    | Header _ =>
      simp only [List.countP_cons, isQuestionEvent] at h
      simp [firstAsked] at ih ⊢
      exact ih (by simpa using h)
    | Record _ _ =>
      simp only [List.countP_cons, isQuestionEvent] at h
      simp [firstAsked] at ih ⊢
      exact ih (by simpa using h)

theorem firstOpt_none (evs : List fictionet_proto_dns.dns_message.Event)
    (h : evs.countP isOptEvent = 0) : firstOpt evs = none := by
  induction evs with
  | nil => rfl
  | cons e es ih =>
    have h' : es.countP isOptEvent = 0 := by
      rw [List.countP_cons] at h; omega
    have hih := ih h'
    cases e with
    | Header _ => simpa [firstOpt, List.findSome?_cons] using hih
    | Question _ => simpa [firstOpt, List.findSome?_cons] using hih
    | Record sec r =>
      cases sec with
      | Answer => simpa [firstOpt, List.findSome?_cons] using hih
      | Authority => simpa [firstOpt, List.findSome?_cons] using hih
      | Additional =>
        by_cases hk : r.kind = 41#u16
        · simp [isOptEvent, hk] at h
        · simpa [firstOpt, List.findSome?_cons, hk] using hih

theorem firstAsked_append (evs : List fictionet_proto_dns.dns_message.Event)
    (e : fictionet_proto_dns.dns_message.Event) :
    firstAsked (evs ++ [e]) = (firstAsked evs).or (firstAsked [e]) := by
  unfold firstAsked
  rw [List.findSome?_append]

theorem firstOpt_append (evs : List fictionet_proto_dns.dns_message.Event)
    (e : fictionet_proto_dns.dns_message.Event) :
    firstOpt (evs ++ [e]) = (firstOpt evs).or (firstOpt [e]) := by
  unfold firstOpt
  rw [List.findSome?_append]

theorem firstAsked_some (evs : List fictionet_proto_dns.dns_message.Event)
    (h : 0 < evs.countP isQuestionEvent) : (firstAsked evs).isSome := by
  obtain ⟨e, he, hq⟩ := List.countP_pos_iff.mp h
  unfold firstAsked
  rw [List.findSome?_isSome_iff]
  refine ⟨e, he, ?_⟩
  cases e <;> simp_all [isQuestionEvent]

theorem firstOpt_some (evs : List fictionet_proto_dns.dns_message.Event)
    (h : 0 < evs.countP isOptEvent) : (firstOpt evs).isSome := by
  obtain ⟨e, he, hq⟩ := List.countP_pos_iff.mp h
  unfold firstOpt
  rw [List.findSome?_isSome_iff]
  refine ⟨e, he, ?_⟩
  cases e with
  | Header _ => simp [isOptEvent] at hq
  | Question _ => simp [isOptEvent] at hq
  | Record sec r =>
    cases sec <;> simp_all [isOptEvent]

/-- `take` keeps `Kept` as the events grow by one. -/
theorem take_kept (query query' : responder.read.Query) (evs : List fictionet_proto_dns.dns_message.Event)
    (ev : fictionet_proto_dns.dns_message.Event) (hk : Kept query evs)
    (ht : responder.read.take query ev = ok query') : Kept query' (evs ++ [ev]) := by
  obtain ⟨hf, hqc, hop, hoc⟩ := hk
  cases (DnsEffect.Responder.Read.take_effect query ev query').mp ht with
  | header =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [firstAsked_append, ← hf]; simp [firstAsked]
    · rw [List.countP_append, hqc]; simp [isQuestionEvent]
    · rw [firstOpt_append, ← hop]; simp [firstOpt]
    · rw [List.countP_append, hoc]; simp [isOptEvent]
  | @question asked n o count first =>
    have hop' : firstOpt (evs ++ [fictionet_proto_dns.dns_message.Event.Question asked]) = firstOpt evs := by
      rw [firstOpt_append]; simp [firstOpt]
    have hoc' : (evs ++ [fictionet_proto_dns.dns_message.Event.Question asked]).countP isOptEvent = evs.countP isOptEvent := by
      rw [List.countP_append]; simp [isOptEvent]
    have hqc' : (evs ++ [fictionet_proto_dns.dns_message.Event.Question asked]).countP isQuestionEvent = evs.countP isQuestionEvent + 1 := by
      rw [List.countP_append]; simp [isQuestionEvent]
    refine ⟨?_, ?_, ?_, ?_⟩
    · cases first with
      | @first a none_yet named kind cls =>
        have hnone : firstAsked evs = none :=
          firstAsked_none evs
            (by have h0v : query.questions.val = 0 := (by simp [none_yet]); omega)
        show (some a).map askedFields = _
        rw [firstAsked_append, hnone]
        simp [firstAsked, askedFields, named, kind, cls]
      | kept later =>
        have hpos : 0 < evs.countP isQuestionEvent := by
          have : query.questions.val ≠ 0 := fun h => later (UScalar.eq_of_val_eq (by simp [h]))
          omega
        have hsome := firstAsked_some evs hpos
        show query.first.map askedFields = _
        rw [firstAsked_append, hf]
        cases h : firstAsked evs with
        | none => rw [h] at hsome; cases hsome
        | some a => rfl
    · show n.val = _
      rw [hqc', count, hqc]
    · show query.opt.map optFields = _
      rw [hop']; exact hop
    · show query.opts.val = _
      rw [hoc']; exact hoc
  | @opt record n o kind count first =>
    have hfa' : firstAsked (evs ++ [fictionet_proto_dns.dns_message.Event.Record .Additional record]) = firstAsked evs := by
      rw [firstAsked_append]; simp [firstAsked]
    have hqc' : (evs ++ [fictionet_proto_dns.dns_message.Event.Record .Additional record]).countP isQuestionEvent = evs.countP isQuestionEvent := by
      rw [List.countP_append]; simp [isQuestionEvent]
    have hoc' : (evs ++ [fictionet_proto_dns.dns_message.Event.Record .Additional record]).countP isOptEvent =
        evs.countP isOptEvent + 1 := by
      rw [List.countP_append]; simp [isOptEvent, kind]
    refine ⟨?_, ?_, ?_, ?_⟩
    · show query.first.map askedFields = _
      rw [hfa']; exact hf
    · show query.questions.val = _
      rw [hqc']; exact hqc
    · cases first with
      | @first o' none_yet payload ttl =>
        have hnone : firstOpt evs = none :=
          firstOpt_none evs
            (by have h0v : query.opts.val = 0 := (by simp [none_yet]); omega)
        show (some o').map optFields = _
        rw [firstOpt_append, hnone]
        simp [firstOpt, optFields, kind, payload, ttl]
      | kept later =>
        have hpos : 0 < evs.countP isOptEvent := by
          have : query.opts.val ≠ 0 := fun h => later (UScalar.eq_of_val_eq (by simp [h]))
          omega
        have hsome := firstOpt_some evs hpos
        show query.opt.map optFields = _
        rw [firstOpt_append, hop]
        cases h : firstOpt evs with
        | none => rw [h] at hsome; cases hsome
        | some a => rfl
    · show n.val = _
      rw [hoc', count, hoc]
  | @other sec record notOpt =>
    have hno : firstOpt [fictionet_proto_dns.dns_message.Event.Record sec record] = none ∧
        isOptEvent (fictionet_proto_dns.dns_message.Event.Record sec record) = false := by
      rcases notOpt with h | h
      · cases sec <;> simp_all [firstOpt, isOptEvent]
      · cases sec <;> simp [firstOpt, isOptEvent, h]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [firstAsked_append, ← hf]; simp [firstAsked]
    · rw [List.countP_append, hqc]; simp [isQuestionEvent]
    · rw [firstOpt_append, ← hop, hno.1]; simp
    · rw [List.countP_append, hoc]; simp [hno.2]

/-- Events none of which is an OPT record of the additional section hold no
first OPT. -/
theorem firstOpt_pre (pre : List fictionet_proto_dns.dns_message.Event)
    (h : ∀ e ∈ pre, DnsMessage.NotAdditionalOpt e) : firstOpt pre = none := by
  induction pre with
  | nil => rfl
  | cons e es ih =>
    have hih := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have he := h e List.mem_cons_self
    cases e with
    | Header _ => simpa [firstOpt, List.findSome?_cons] using hih
    | Question _ => simpa [firstOpt, List.findSome?_cons] using hih
    | Record sec r =>
      cases sec with
      | Answer => simpa [firstOpt, List.findSome?_cons] using hih
      | Authority => simpa [firstOpt, List.findSome?_cons] using hih
      | Additional =>
        simp only [DnsMessage.NotAdditionalOpt] at he
        simpa [firstOpt, List.findSome?_cons, he] using hih

/-- The facts of `Kept query evs`, by name. -/
@[mk_iff keptFields_iff]
structure KeptFields (query : responder.read.Query) (evs : List fictionet_proto_dns.dns_message.Event) :
    Prop where
  first : query.first.map askedFields = firstAsked evs
  questions : query.questions.val = evs.countP isQuestionEvent
  opt : query.opt.map optFields = firstOpt evs
  opts : query.opts.val = evs.countP isOptEvent

theorem kept_iff {query : responder.read.Query} {evs : List fictionet_proto_dns.dns_message.Event} :
    Kept query evs ↔ KeptFields query evs :=
  (keptFields_iff query evs).symm

end DnsResponderRead
