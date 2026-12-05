import FictionetEngineDns
import Dns.Facts.ProtoSpec
import DnsMessage
import DnsFraming
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Responder.Names.Octet
import DnsEngine.Effect.Responder.Read.Be16
import DnsEngine.Effect.Responder.Read.Start
import DnsEngine.Effect.Responder.Read.Take
import DnsEngine.Effect.Responder.Read.Read

/-! # How the responder reads a query

`responder::read::read` runs the codec's reader the way
`DnsMessage.read_message_rfc` states it: `run` over what is left, `next`, and
`end` when `next` has nothing, for at most two turns more than the query has
octets.

* `read_rfc`: on any query of at least a header's 12 octets, `read` returns;
  its ID, flag word and QDCOUNT are the header's (RFC 1035 4.1.1); it saw OPT
  exactly when the spec's `optScan` finds one; and it read the query whole
  exactly when the query decodes (`Dns.decodeLenient`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResponderRead

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- Translated octets as the spec's octets. -/
local macro "wire(" l:term ")" : term =>
  `(List.map (fun b : U8 => UInt8.ofBitVec b.bv) $l)

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem bind_eq_ok {α : Type u} {β : Type v} {m : Result α} {f : α → Result β} {y : β}
    (h : Aeneas.Std.bind m f = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases hm : m with
  | ret x => rw [hm, bind_ok] at h; exact ⟨x, rfl, h⟩
  | vis e k =>
    rw [hm, bind_vis] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1
  | div =>
    rw [hm, bind_div] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1

private theorem usize_succ (a : Std.Usize) (h : a.val + 1 ≤ Usize.max) :
    ∃ z : Std.Usize, a + 1#usize = ok z ∧ z.val = a.val + 1 := by
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := 1#usize) (by scalar_tac))
  exact ⟨z, hz, by simpa using hzv⟩

/-! ## The header fields -/

theorem octet_spec (x : Slice U8) (at_ : Std.Usize) (h : at_.val < x.val.length) :
    responder.names.octet x at_ = ok (x.val[at_.val]!) := by
  rw [DnsEffect.Responder.Names.octet_of_lt h, getElem!_pos x.val at_.val h]

theorem be16_spec (x : Slice U8) (at_ : Std.Usize) (h : at_.val + 2 ≤ x.val.length) :
    ∃ v, responder.read.be16 x at_ = ok v ∧ v.val = Dns.be16 wire(x.val) at_.val := by
  have h0 : at_.val < x.val.length := by omega
  obtain ⟨at1, hat1, hat1v⟩ := usize_succ at_ (by have := x.property; scalar_tac)
  have h1 : at1.val < x.val.length := by omega
  have hb0 : (x.val[at_.val]!).val < 256 := by scalar_tac
  have hb1 : (x.val[at1.val]!).val < 256 := by scalar_tac
  have hc0 : (UScalar.cast .U16 (x.val[at_.val]!)).val = (x.val[at_.val]!).val := by scalar_tac
  have hc1 : (UScalar.cast .U16 (x.val[at1.val]!)).val = (x.val[at1.val]!).val := by scalar_tac
  obtain ⟨hi, -, hhiv0, -⟩ := ok_of_spec (UScalar.ShiftLeft_IScalar_spec
    (x := UScalar.cast .U16 (x.val[at_.val]!)) (y := 8#i32) (size := UScalar.size .U16)
    (by decide) (by decide) rfl)
  have hhiv : hi.val = (x.val[at_.val]!).val * 256 := by
    rw [hc0, Nat.shiftLeft_eq] at hhiv0
    have hsize : UScalar.size .U16 = 65536 := by rw [UScalar.size_def]; decide
    rw [hsize, show (8#i32).toNat = 8 by decide] at hhiv0
    rw [hhiv0, show (2 : Nat) ^ 8 = 256 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨hi ||| UScalar.cast .U16 (x.val[at1.val]!), (DnsEffect.Responder.Read.be16_effect _ _ _).mpr
    (.read (octet_spec x at_ h0) hat1v (octet_spec x at1 h1) ?_), ?_⟩
  · rw [UScalar.val_or, hhiv, hc1]
    have hshift : (x.val[at_.val]!).val * 256 = (x.val[at_.val]!).val <<< 8 := by
      rw [Nat.shiftLeft_eq]
    rw [hshift, ← Nat.shiftLeft_add_eq_or_of_lt hb1]
  · rw [UScalar.val_or, hhiv, hc1, DnsFraming.be16_at x.val at_.val h]
    have hat : at1.val = at_.val + 1 := hat1v
    rw [hat]
    have hshift : (x.val[at_.val]!).val * 256 = (x.val[at_.val]!).val <<< 8 := by
      rw [Nat.shiftLeft_eq]
    rw [hat] at hb1
    rw [hshift, ← Nat.shiftLeft_add_eq_or_of_lt hb1, Nat.shiftLeft_eq]

structure StartSpec (q : Slice U8) (Q : responder.read.Query) : Prop where
  ok_eq : responder.read.start q = ok Q
  id_val : Q.id.val = Dns.be16 wire(q.val) 0
  flags_val : Q.flags.val = Dns.be16 wire(q.val) 2
  qdcount_val : Q.qdcount.val = Dns.be16 wire(q.val) 4
  questions_zero : Q.questions.val = 0
  opts_zero : Q.opts.val = 0
  first_none : Q.first = none
  opt_none : Q.opt = none

theorem start_spec (q : Slice U8) (h12 : 12 ≤ q.val.length) :
    ∃ Q, StartSpec q Q := by
  obtain ⟨i, hi, hiv⟩ := be16_spec q 0#usize (by simp; omega)
  obtain ⟨f, hf, hfv⟩ := be16_spec q 2#usize (by simp; omega)
  obtain ⟨c, hc, hcv⟩ := be16_spec q 4#usize (by simp; omega)
  obtain ⟨Q, hQ⟩ := DnsEffect.Responder.Read.start_answers q hi hf hc
  cases (DnsEffect.Responder.Read.start_effect q Q).mp hQ with
  | read id flags qdcount started =>
    have hi' := DnsEffect.Lib.ok_inj (hi.symm.trans id)
    have hf' := DnsEffect.Lib.ok_inj (hf.symm.trans flags)
    have hc' := DnsEffect.Lib.ok_inj (hc.symm.trans qdcount)
    exact ⟨Q, {
      ok_eq := hQ,
      id_val := by rw [started.id, ← hi']; exact hiv,
      flags_val := by rw [started.flags, ← hf']; exact hfv,
      qdcount_val := by rw [started.qdcount, ← hc']; exact hcv,
      questions_zero := by rw [started.questions]; rfl,
      opts_zero := by rw [started.opts]; rfl,
      first_none := started.first, opt_none := started.opt }⟩

/-! ## What the reader keeps of the events -/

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
      simp [firstAsked, List.findSome?_cons] at ih ⊢
      exact ih (by simpa using h)
    | Record _ _ =>
      simp only [List.countP_cons, isQuestionEvent] at h
      simp [firstAsked, List.findSome?_cons] at ih ⊢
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
        · simp [List.countP_cons, isOptEvent, hk] at h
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

/-! ## One event -/

structure TakeSpec (query : responder.read.Query) (ev : fictionet_proto_dns.dns_message.Event)
    (query' : responder.read.Query) : Prop where
  ok_eq : responder.read.take query ev = ok query'
  id_eq : query'.id = query.id
  flags_eq : query'.flags = query.flags
  qdcount_eq : query'.qdcount = query.qdcount
  questions_le : query'.questions.val ≤ query.questions.val + 1
  opts_le : query'.opts.val ≤ query.opts.val + 1

theorem take_spec (query : responder.read.Query) (ev : fictionet_proto_dns.dns_message.Event)
    (hq : query.questions.val + 1 ≤ Usize.max) (ho : query.opts.val + 1 ≤ Usize.max) :
    ∃ query', TakeSpec query ev query' := by
  obtain ⟨query', ht⟩ := DnsEffect.Responder.Read.take_total query ev hq ho
  have w := (DnsEffect.Responder.Read.take_effect query ev query').mp ht
  refine ⟨query', {
    ok_eq := ht
    id_eq := ?_
    flags_eq := ?_
    qdcount_eq := ?_
    questions_le := ?_
    opts_le := ?_ }⟩
  all_goals cases w
  all_goals first | rfl | omega | (dsimp only; omega)

/-! ## The reader's turns, as `DnsMessage.read_message_rfc` states them -/

/-- The state of `DnsMessage.read_message_rfc`'s fold (`DnsMessage.parseStep`):
position, reader, events, error, and whether the reader is done. -/
abbrev St := Usize × fictionet_proto_dns.dns_message.ReadMessage ×
  List fictionet_proto_dns.dns_message.Event × Option fictionet_proto_dns.dns_message.Error × Bool

@[simp] abbrev stPos : St → Usize | (p, _, _, _, _) => p
@[simp] abbrev stReader : St → fictionet_proto_dns.dns_message.ReadMessage | (_, r, _, _, _) => r
@[simp] abbrev stEvents : St → List fictionet_proto_dns.dns_message.Event | (_, _, evs, _, _) => evs
@[simp] abbrev stErr : St → Option fictionet_proto_dns.dns_message.Error | (_, _, _, err, _) => err
@[simp] abbrev stDone : St → Bool | (_, _, _, _, d) => d

/-- The loop's turn against the fold's state: more to read, the last event, or a failure. -/
inductive TurnAt (ended : responder.read.Turn) (st : St) : Prop
  | more : ended = .More → stDone st = false → stErr st = none → TurnAt ended st
  | last : ended = .Last → stDone st = true → stErr st = none → TurnAt ended st
  | failed : ended = .Failed → stDone st = true → (stErr st).isSome = true → TurnAt ended st

/-- The fold's state `st` stands for the loop's: the same position, reader
and event count, and the turn as `TurnAt` says. -/
structure Rel (reader : fictionet_proto_dns.dns_message.ReadMessage) (pos events : Std.Usize)
    (ended : responder.read.Turn) (st : St) : Prop where
  pos : stPos st = pos
  reader : stReader st = reader
  events : events.val = (stEvents st).length
  turn : TurnAt ended st

/-- One turn: when the reader is not done, the responder's loop takes a turn
(`DnsEffect.Responder.Read.Step`) that lands where the fold's step does. -/
structure LoopStepAt (q : Slice U8) (st0 : DnsEffect.Responder.Read.ReadState)
    (evs : List fictionet_proto_dns.dns_message.Event) (s1 : St)
    (st1 : DnsEffect.Responder.Read.ReadState) : Prop where
  one : DnsEffect.Responder.Read.Step q st0 st1
  rel : Rel st1.reader st1.pos st1.events st1.ended s1
  id_eq : st1.query.id = st0.query.id
  flags_eq : st1.query.flags = st0.query.flags
  qdcount_eq : st1.query.qdcount = st0.query.qdcount
  questions_le : st1.query.questions.val ≤ st1.events.val
  opts_le : st1.query.opts.val ≤ st1.events.val
  events_le : st1.events.val ≤ st0.events.val + 1
  kept : Kept st0.query evs → Kept st1.query (stEvents s1)

theorem loop_step (q : Slice U8) (turns turn : Std.Usize) (st0 : DnsEffect.Responder.Read.ReadState)
    (evs : List fictionet_proto_dns.dns_message.Event) (s1 : St) (x : Nat)
    (hlt : turn.val < turns.val) (hturns : turns.val ≤ Usize.max)
    (hev : st0.events.val = evs.length)
    (hstep : DnsMessage.parseStep q (st0.pos, st0.reader, evs, none, false) x = ok s1)
    (hqe : st0.query.questions.val ≤ st0.events.val) (hoe : st0.query.opts.val ≤ st0.events.val)
    (het : st0.events.val ≤ turn.val) :
    ∃ st1, LoopStepAt q st0 evs s1 st1 := by
  simp only [DnsMessage.parseStep, Bool.false_eq_true, ↓reduceIte] at hstep
  obtain ⟨⟨n, r1⟩, hrun, hstep⟩ := bind_eq_ok hstep
  try simp only at hstep
  obtain ⟨⟨o, r2⟩, hnext, hstep⟩ := bind_eq_ok hstep
  try simp only at hstep
  have fed : DnsEffect.Responder.Read.Fed q st0 r2 (core.num.Usize.saturating_add st0.pos n) o :=
    .run hrun hnext
  have hev1 : st0.events.val + 1 ≤ Usize.max := by omega
  obtain ⟨events2, -, hev2v⟩ := usize_succ st0.events hev1
  have hq1 : st0.query.questions.val + 1 ≤ Usize.max := by omega
  have ho1 : st0.query.opts.val + 1 ≤ Usize.max := by omega
  cases o with
  | none =>
    try simp only at hstep
    obtain ⟨⟨e, r3⟩, hendr, hstep⟩ := bind_eq_ok hstep
    try simp only at hstep
    cases e with
    | Ok u =>
      have h2 := Result.ok.injEq.mp hstep
      subst h2
      exact ⟨_, {
        one := .ended fed hendr
        rel := { pos := rfl, reader := rfl, events := hev, turn := .last rfl rfl rfl }
        id_eq := rfl, flags_eq := rfl, qdcount_eq := rfl
        questions_le := hqe, opts_le := hoe, events_le := by dsimp only; omega, kept := id }⟩
    | Err err =>
      have h2 := Result.ok.injEq.mp hstep
      subst h2
      exact ⟨_, {
        one := .ended fed hendr
        rel := { pos := rfl, reader := rfl, events := hev, turn := .failed rfl rfl rfl }
        id_eq := rfl, flags_eq := rfl, qdcount_eq := rfl
        questions_le := hqe, opts_le := hoe, events_le := by dsimp only; omega, kept := id }⟩
  | some res =>
    cases res with
    | Err err =>
      have h2 := Result.ok.injEq.mp hstep
      subst h2
      exact ⟨_, {
        one := .failed fed
        rel := { pos := rfl, reader := rfl, events := hev, turn := .failed rfl rfl rfl }
        id_eq := rfl, flags_eq := rfl, qdcount_eq := rfl
        questions_le := hqe, opts_le := hoe, events_le := by dsimp only; omega, kept := id }⟩
    | Ok f =>
      cases f with
      | More ev =>
        have h2 := Result.ok.injEq.mp hstep
        subst h2
        obtain ⟨query', ht⟩ := take_spec st0.query ev hq1 ho1
        exact ⟨_, {
          one := .event fed ht.ok_eq hev2v
          rel := { pos := rfl, reader := rfl, events := (by simp [hev2v, hev]), turn := .more rfl rfl rfl }
          id_eq := ht.id_eq, flags_eq := ht.flags_eq, qdcount_eq := ht.qdcount_eq
          questions_le := by dsimp only; have := ht.questions_le; omega
          opts_le := by dsimp only; have := ht.opts_le; omega
          events_le := by dsimp only; omega
          kept := fun hk => take_kept st0.query query' evs ev hk ht.ok_eq }⟩
      | Last ev =>
        have h2 := Result.ok.injEq.mp hstep
        subst h2
        obtain ⟨query', ht⟩ := take_spec st0.query ev hq1 ho1
        exact ⟨_, {
          one := .event fed ht.ok_eq hev2v
          rel := { pos := rfl, reader := rfl, events := (by simp [hev2v, hev]), turn := .last rfl rfl rfl }
          id_eq := ht.id_eq, flags_eq := ht.flags_eq, qdcount_eq := ht.qdcount_eq
          questions_le := by dsimp only; have := ht.questions_le; omega
          opts_le := by dsimp only; have := ht.opts_le; omega
          events_le := by dsimp only; omega
          kept := fun hk => take_kept st0.query query' evs ev hk ht.ok_eq }⟩

theorem fold_nil (q : Slice U8) (st sF : St)
    (h : List.foldlM (DnsMessage.parseStep q) st [] = ok sF) : sF = st := by
  have : (List.foldlM (DnsMessage.parseStep q) st [] : Result St) = ok st := rfl
  rw [this, ok.injEq] at h
  exact h.symm

/-- The whole loop follows the fold to its end: the walk of
`DnsEffect.Responder.Read.Reads` from `st0` ends at `fin`, which stands to the
fold's last state as `Rel` says. -/
structure LoopSpecAt (q : Slice U8) (turns : Std.Usize) (sF : St)
    (st0 : DnsEffect.Responder.Read.ReadState) (turn : Std.Usize)
    (fin : DnsEffect.Responder.Read.ReadState) : Prop where
  walk : DnsEffect.Responder.Read.Reads q turns st0 turn fin
  rel : Rel fin.reader fin.pos fin.events fin.ended sF
  id_eq : fin.query.id = st0.query.id
  flags_eq : fin.query.flags = st0.query.flags
  qdcount_eq : fin.query.qdcount = st0.query.qdcount
  kept : Kept fin.query (stEvents sF)

theorem loop_spec (q : Slice U8) (turns : Std.Usize) (hturns : turns.val ≤ Usize.max) :
    ∀ (l : List Nat) (st sF : St) (st0 : DnsEffect.Responder.Read.ReadState) (turn : Std.Usize),
      List.foldlM (DnsMessage.parseStep q) st l = ok sF →
      turn.val + l.length = turns.val →
      Rel st0.reader st0.pos st0.events st0.ended st →
      st0.query.questions.val ≤ st0.events.val → st0.query.opts.val ≤ st0.events.val →
      st0.events.val ≤ turn.val →
      Kept st0.query (stEvents st) →
      ∃ fin, LoopSpecAt q turns sF st0 turn fin := by
  intro l
  induction l with
  | nil =>
    intro st sF st0 turn hfold hlen hrel _ _ _ hkept
    have hsF := fold_nil q st sF hfold
    subst hsF
    exact ⟨st0, {
      walk := .stop (Or.inl (by simp at hlen; omega)), rel := hrel,
      id_eq := rfl, flags_eq := rfl, qdcount_eq := rfl, kept := hkept }⟩
  | cons x l ih =>
    intro st sF st0 turn hfold hlen hrel hqe hoe het hkept
    have hlt : turn.val < turns.val := by simp at hlen; omega
    have hpos := hrel.pos; have hreader := hrel.reader; have hev := hrel.events
    cases hrel.turn with
    | more hmore hdone herr =>
      change Aeneas.Std.bind (DnsMessage.parseStep q st x)
        (fun s => List.foldlM (DnsMessage.parseStep q) s l) = ok sF at hfold
      obtain ⟨s1, hs1, hfold'⟩ := bind_eq_ok hfold
      have hst : st = (st0.pos, st0.reader, stEvents st, none, false) := by
        exact Prod.ext hpos (Prod.ext hreader (Prod.ext rfl (Prod.ext herr hdone)))
      rw [hst] at hs1
      obtain ⟨st1, ls⟩ := loop_step q turns turn st0 (stEvents st) s1 x hlt hturns hev hs1 hqe hoe het
      obtain ⟨turn1, -, hturn1v⟩ := usize_succ turn (by omega)
      have he1 := ls.events_le
      obtain ⟨fin, hl⟩ := ih s1 sF st1 turn1 hfold' (by simp at hlen; omega) ls.rel
        ls.questions_le ls.opts_le (by omega) (ls.kept hkept)
      exact ⟨fin, {
        walk := .step hlt hmore ls.one hturn1v hl.walk, rel := hl.rel,
        id_eq := by rw [hl.id_eq, ls.id_eq], flags_eq := by rw [hl.flags_eq, ls.flags_eq],
        qdcount_eq := by rw [hl.qdcount_eq, ls.qdcount_eq], kept := hl.kept }⟩
    | last hlast hdone herr =>
      rw [DnsMessage.fold_stopped q (x :: l) st hdone, ok.injEq] at hfold
      subst hfold
      exact ⟨st0, {
        walk := .stop (Or.inr (by rw [hlast]; intro h; cases h))
        rel := { pos := hpos, reader := hreader, events := hev, turn := .last hlast hdone herr }
        id_eq := rfl, flags_eq := rfl, qdcount_eq := rfl, kept := hkept }⟩
    | failed hfail hdone herr =>
      rw [DnsMessage.fold_stopped q (x :: l) st hdone, ok.injEq] at hfold
      subst hfold
      exact ⟨st0, {
        walk := .stop (Or.inr (by rw [hfail]; intro h; cases h))
        rel := { pos := hpos, reader := hreader, events := hev, turn := .failed hfail hdone herr }
        id_eq := rfl, flags_eq := rfl, qdcount_eq := rfl, kept := hkept }⟩

/-! ## The whole read -/

/-- RFC 1035 4.1.1, RFC 6891 6.1.1, the reader's events: what `read_rfc` states,
and what the query keeps of the reader's events (`Kept`): for a query that
decodes, the events of its questions and records; for a question section
that decodes, its question events; the OPT record recovered. -/
structure ReadEventsAt (q : Slice U8) (Q : responder.read.Query)
    (evs : List fictionet_proto_dns.dns_message.Event) : Prop where
  ok_eq : responder.read.read q = ok Q
  id_val : Q.id.val = Dns.be16 wire(q.val) 0
  flags_val : Q.flags.val = Dns.be16 wire(q.val) 2
  qdcount_val : Q.qdcount.val = Dns.be16 wire(q.val) 4
  opt_present : Q.opt_present = decide ((Dns.optScan true wire(q.val)).count > 0)
  whole_iff : Q.whole = true ↔ ∃ m, Dns.decodeLenient wire(q.val) = .ok m
  kept : Kept Q evs
  decoded_events : match Dns.decodeLenient wire(q.val) with
    | .ok m =>
      ∃ h evsQ evsAn evsNs evsAr,
        evs = .Header h :: (evsQ ++ evsAn ++ evsNs ++ evsAr) ∧
        DnsMessage.QuestionsMatch q evsQ m.question ∧
        (∀ qev rest, evsQ = .Question qev :: rest → qev.name.wire.start.val = 12) ∧
        DnsMessage.RecordsMatch q .Answer evsAn (m.answer.map .rr) ∧
        DnsMessage.RecordsMatch q .Authority evsNs (m.authority.map .rr) ∧
        DnsMessage.RecordsMatch q .Additional evsAr m.additional
    | .error _ => True
  received_questions : match Dns.receivedQuestions wire(q.val) with
    | some qs =>
      ∃ h evsQ rest, evs = .Header h :: (evsQ ++ rest) ∧
        DnsMessage.QuestionsMatch q evsQ qs ∧
        (∀ qev rest', evsQ = .Question qev :: rest' → qev.name.wire.start.val = 12) ∧
        (∀ e ∈ rest, match e with | .Record _ _ => True | _ => False)
    | none => (∀ e ∈ evs, match e with | .Record _ _ => False | _ => True) ∧
        evs.countP isQuestionEvent < Dns.be16 wire(q.val) 4
  recovered_opt : ∀ o, Dns.recoveredOpt true wire(q.val) = some o → DnsMessage.FirstOptRec q evs o

theorem read_events (q : Slice U8) (hmax : q.val.length + 65600 ≤ Usize.max)
    (h12 : 12 ≤ q.val.length) :
    ∃ Q evs, ReadEventsAt q Q evs := by
  obtain ⟨p0, posF, pF, _hr13⟩ := DnsMessage.parse_message_full q hmax
  obtain ⟨evs, errOpt, hp0, _hr14⟩ := _hr13; obtain ⟨hfold, hopt, hdec, _hr15⟩ := _hr14
  obtain ⟨hqsm, hrec⟩ := _hr15
  obtain ⟨Q0, _hs⟩ := start_spec q h12
  have hstart := _hs.ok_eq; have hid := _hs.id_val; have hfl := _hs.flags_val; have hqd := _hs.qdcount_val
  have hqs := _hs.questions_zero; have hos := _hs.opts_zero; have hfirst0 := _hs.first_none; have hopt0 := _hs.opt_none
  obtain ⟨turns, -, hturnsv⟩ := ok_of_spec (UScalar.add_spec (x := Slice.len q) (y := 2#usize)
    (by scalar_tac))
  have hturnsv' : turns.val = q.val.length + 2 := by simpa using hturnsv
  obtain ⟨fin, hl⟩ :=
    loop_spec q turns (by omega) (List.range (q.val.length + 2)) _ _
      (DnsEffect.Responder.Read.begin p0 Q0) 0#usize hfold (by simp [hturnsv'])
      { pos := rfl, reader := rfl, events := rfl, turn := .more rfl rfl rfl }
      (show Q0.questions.val ≤ (0#usize).val by simp [hqs])
      (show Q0.opts.val ≤ (0#usize).val by simp [hos])
      (show (0#usize).val ≤ (0#usize).val from le_refl _)
      (show Kept Q0 [] from ⟨by rw [hfirst0]; rfl, by rw [hqs]; rfl, by rw [hopt0]; rfl, by rw [hos]; rfl⟩)
  have hposF := hl.rel.pos; have hreadF := hl.rel.reader; have hev := hl.rel.events
  have hposF' : posF = fin.pos := hposF
  have hreadF' : pF = fin.reader := hreadF
  have hlast : DnsEffect.Responder.Read.lastTurn fin.ended = true ↔ errOpt = none := by
    cases hl.rel.turn with
    | more _ h _ => cases h
    | last h1 _ h2 => rw [h1]; exact ⟨fun _ => h2, fun _ => rfl⟩
    | failed h1 _ h2 =>
      rw [h1]
      constructor
      · intro h; cases h
      · intro h; cases errOpt <;> simp_all
  refine ⟨{ fin.query with
      whole := DnsEffect.Responder.Read.lastTurn fin.ended && decide (fin.pos = Slice.len q) &&
        decide (fin.events > 0#usize),
      opt_present := decide ((Dns.optScan true wire(q.val)).count > 0) }, evs, {
    ok_eq := ?_, id_val := ?_, flags_val := ?_, qdcount_val := ?_,
    opt_present := rfl, whole_iff := ?_, kept := hl.kept,
    decoded_events := ?_, received_questions := ?_,
    recovered_opt := fun o ho => (hrec o ho).2 }⟩
  · exact (DnsEffect.Responder.Read.read_effect q _).mpr
      (.run hp0 hstart hturnsv' hl.walk (by rw [← hreadF']; exact hopt) rfl)
  · show fin.query.id.val = _; rw [hl.id_eq]; exact hid
  · show fin.query.flags.val = _; rw [hl.flags_eq]; exact hfl
  · show fin.query.qdcount.val = _; rw [hl.qdcount_eq]; exact hqd
  · show (DnsEffect.Responder.Read.lastTurn fin.ended && decide (fin.pos = Slice.len q) &&
        decide (fin.events > 0#usize)) = true ↔ _
    simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt]
    rw [hlast, ← hposF']
    have hpos : posF = Slice.len q ↔ posF.val = q.val.length := by
      constructor
      · intro h; rw [h]; simp
      · intro h; scalar_tac
    have hevp : 0#usize < fin.events ↔ evs ≠ [] := by
      rw [ne_eq, ← List.length_eq_zero_iff]
      have hev' : fin.events.val = evs.length := hev
      constructor
      · intro h; scalar_tac
      · intro h; scalar_tac
    rw [hpos, hevp]
    cases hd : Dns.decodeLenient wire(q.val) with
    | ok m =>
      rw [hd] at hdec
      obtain ⟨he, hp, h, _hr11⟩ := hdec; obtain ⟨evsQ, evsAn, evsNs, _hr12⟩ := _hr11
      obtain ⟨evsAr, hevs, -⟩ := _hr12
      exact ⟨fun _ => ⟨m, rfl⟩, fun _ => ⟨⟨he, hp⟩, by rw [hevs]; simp⟩⟩
    | error e =>
      rw [hd] at hdec
      constructor
      · rintro ⟨⟨he, hp⟩, hne⟩
        rcases hdec with h | h | h
        · rw [he] at h; cases h
        · exact absurd hp h
        · exact absurd h hne
      · rintro ⟨m, hm⟩; cases hm
  · cases hd : Dns.decodeLenient wire(q.val) with
    | ok m =>
      rw [hd] at hdec
      obtain ⟨_, _, h, _hr7⟩ := hdec; obtain ⟨evsQ, evsAn, evsNs, _hr8⟩ := _hr7
      obtain ⟨evsAr, hevs, _, _hr9⟩ := _hr8; obtain ⟨hqm, hhd, han, _hr10⟩ := _hr9
      obtain ⟨hns, har, -⟩ := _hr10
      refine ⟨h, evsQ, evsAn, ?_⟩
      refine ⟨evsNs, evsAr, hevs, ?_⟩
      refine ⟨hqm, hhd, ?_⟩
      exact ⟨han, hns, har⟩
    | error e => trivial
  · have hq := hqsm h12
    cases hr : Dns.receivedQuestions wire(q.val) with
    | none =>
      rw [hr] at hq
      obtain ⟨_, hnr, h, _hr6⟩ := hq; obtain ⟨evsQ, hevs, hlen⟩ := _hr6
      refine ⟨hnr, ?_⟩
      rw [hevs]
      simp only [List.countP_cons, isQuestionEvent, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact lt_of_le_of_lt (List.countP_le_length) hlen
    | some qs =>
      rw [hr] at hq
      obtain ⟨h, evsQ, rest, _hr4⟩ := hq; obtain ⟨hevs, _, hqm, _hr5⟩ := _hr4
      obtain ⟨hhd, hrest⟩ := _hr5
      refine ⟨h, evsQ, rest, ?_⟩
      exact ⟨hevs, hqm, hhd, hrest⟩

/-- RFC 1035 4.1.1: `read` returns on every query of at least a header; the
query's ID, flag word and QDCOUNT are the header's; it saw OPT exactly when
`Dns.optScan` finds one (RFC 6891 6.1.1); it took the query whole exactly when
the query decodes. -/
structure ReadRfcAt (q : Slice U8) (Q : responder.read.Query) : Prop where
  ok_eq : responder.read.read q = ok Q
  id_val : Q.id.val = Dns.be16 wire(q.val) 0
  flags_val : Q.flags.val = Dns.be16 wire(q.val) 2
  qdcount_val : Q.qdcount.val = Dns.be16 wire(q.val) 4
  opt_present : Q.opt_present = decide ((Dns.optScan true wire(q.val)).count > 0)
  whole_iff : Q.whole = true ↔ ∃ m, Dns.decodeLenient wire(q.val) = .ok m

theorem read_rfc (q : Slice U8) (hmax : q.val.length + 65600 ≤ Usize.max)
    (h12 : 12 ≤ q.val.length) :
    ∃ Q, ReadRfcAt q Q := by
  obtain ⟨Q, _, hre⟩ := read_events q hmax h12
  exact ⟨Q, {
    ok_eq := hre.ok_eq, id_val := hre.id_val, flags_val := hre.flags_val,
    qdcount_val := hre.qdcount_val, opt_present := hre.opt_present, whole_iff := hre.whole_iff }⟩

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

/-- The facts of `DnsMessage.OptRecMatches msg rec o`, by name. -/
@[mk_iff optRecFields_iff]
structure OptRecFields (msg : Slice U8) (rec : fictionet_proto_dns.dns_message.Record) (o : Dns.Opt) :
    Prop where
  kind : rec.kind = 41#u16
  payload : rec.class.val = o.udpPayloadSize.val
  rcode : rec.ttl.val / 2 ^ 24 % 256 = o.extendedRcode.val
  version : rec.ttl.val / 2 ^ 16 % 256 = o.version.val
  dnssec_ok : (rec.ttl.val / 2 ^ 15 % 2 == 1) = o.dnssecOk
  z : rec.ttl.val % 2 ^ 15 = o.z.val
  options : Dns.decodeOptions wire(msg.val) rec.data.end.val rec.data.start.val = .ok o.options

/-- `DnsMessage.FirstOptRec msg evs o`, its parts named: the events before the
first OPT record of the additional section, that record, and the rest. -/
@[mk_iff firstOptAt_iff]
inductive FirstOptAt (msg : Slice U8) (evs : List fictionet_proto_dns.dns_message.Event) (o : Dns.Opt) :
    Prop
  | intro (pre : List fictionet_proto_dns.dns_message.Event) (rec : fictionet_proto_dns.dns_message.Record)
      (post : List fictionet_proto_dns.dns_message.Event)
      (split : evs = pre ++ .Record .Additional rec :: post)
      (before : ∀ e ∈ pre, DnsMessage.NotAdditionalOpt e)
      (rec_ok : DnsMessage.OptRecMatches msg rec o)

/-- What `kept_recovered` states of the kept OPT `op`, by name. -/
@[mk_iff keptOpt_iff]
structure KeptOpt (Q : responder.read.Query) (o : Dns.Opt) (op : responder.read.Opt) : Prop where
  some_eq : Q.opt = some op
  payload : op.payload.val = o.udpPayloadSize.val
  version : op.ttl.val / 2 ^ 16 % 256 = o.version.val
  dnssec_ok : (op.ttl.val / 2 ^ 15 % 2 == 1) = o.dnssecOk

/-- RFC 6891 6.1.1, RFC 3225 3: the OPT the query keeps (`Query::opt`, the
first OPT event of the additional section) is the OPT `Dns.recoveredOpt`
recovers from octets that do not decode: its payload size, VERSION and DO
bit. -/
theorem kept_recovered (q : Slice U8) (Q : responder.read.Query)
    (evs : List fictionet_proto_dns.dns_message.Event) (o : Dns.Opt) (hk : Kept Q evs)
    (h : DnsMessage.FirstOptRec q evs o) :
    ∃ op, Q.opt = some op ∧ op.payload.val = o.udpPayloadSize.val ∧
      op.ttl.val / 2 ^ 16 % 256 = o.version.val ∧ (op.ttl.val / 2 ^ 15 % 2 == 1) = o.dnssecOk := by
  match (firstOptAt_iff q evs o).mpr h with
  | .intro (pre := pre) (rec := rec) (post := post) (split := hsplit) (before := hpre)
      (rec_ok := hmatch) =>
  subst hsplit
  have hm := (optRecFields_iff q rec o).mpr hmatch
  have hk41 := hm.kind
  have hcls := hm.payload
  have hver := hm.version
  have hdo := hm.dnssec_ok
  have hf : firstOpt (pre ++ .Record .Additional rec :: post) = some (rec.class, rec.ttl) := by
    unfold firstOpt
    rw [List.findSome?_append]
    have h0 := firstOpt_pre pre hpre
    unfold firstOpt at h0
    rw [h0]
    simp [List.findSome?_cons, hk41]
  rw [← (kept_iff.mp hk).opt] at hf
  obtain ⟨op, hop, hfo⟩ := Option.map_eq_some_iff.mp hf
  simp only [optFields, Prod.mk.injEq] at hfo
  obtain ⟨hpay, httl⟩ := hfo
  exact ⟨op, (keptOpt_iff Q o op).mp
    { some_eq := hop
      payload := by rw [hpay]; exact hcls
      version := by rw [httl]; exact hver
      dnssec_ok := by rw [httl]; exact hdo }⟩

end DnsResponderRead
