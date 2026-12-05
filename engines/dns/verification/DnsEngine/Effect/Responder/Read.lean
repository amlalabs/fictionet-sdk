import FictionetEngineDns
import Dns.Facts.ProtoSpec
import DnsMessage
import DnsFraming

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
  unfold responder.names.octet
  have hlt : at_ < Slice.len x := by scalar_tac
  rw [getElem!_pos x.val at_.val h]
  simp [hlt, Slice.index_usize, List.getElem?_eq_getElem h]

theorem be16_spec (x : Slice U8) (at_ : Std.Usize) (h : at_.val + 2 ≤ x.val.length) :
    ∃ v, responder.read.be16 x at_ = ok v ∧ v.val = Dns.be16 wire(x.val) at_.val := by
  have h0 : at_.val < x.val.length := by omega
  obtain ⟨at1, hat1, hat1v⟩ := usize_succ at_ (by have := x.property; scalar_tac)
  have h1 : at1.val < x.val.length := by omega
  have hb0 : (x.val[at_.val]!).val < 256 := by scalar_tac
  have hb1 : (x.val[at1.val]!).val < 256 := by scalar_tac
  have hc0 : (UScalar.cast .U16 (x.val[at_.val]!)).val = (x.val[at_.val]!).val := by scalar_tac
  have hc1 : (UScalar.cast .U16 (x.val[at1.val]!)).val = (x.val[at1.val]!).val := by scalar_tac
  obtain ⟨hi, hshl, hhiv0, -⟩ := ok_of_spec (UScalar.ShiftLeft_IScalar_spec
    (x := UScalar.cast .U16 (x.val[at_.val]!)) (y := 8#i32) (size := UScalar.size .U16)
    (by decide) (by decide) rfl)
  have hhiv : hi.val = (x.val[at_.val]!).val * 256 := by
    rw [hc0, Nat.shiftLeft_eq] at hhiv0
    have hsize : UScalar.size .U16 = 65536 := by rw [UScalar.size_def]; decide
    rw [hsize, show (8#i32).toNat = 8 by decide] at hhiv0
    rw [hhiv0, show (2 : Nat) ^ 8 = 256 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨hi ||| UScalar.cast .U16 (x.val[at1.val]!), ?_, ?_⟩
  · unfold responder.read.be16
    rw [octet_spec x at_ h0, bind_ok]
    simp only [lift, bind_ok]
    rw [hshl, bind_ok, hat1, bind_ok, octet_spec x at1 h1, bind_ok]
    try simp only [lift, bind_ok]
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
  refine ⟨_, {
    ok_eq := by unfold responder.read.start; simp [hi, hf, hc]; rfl,
    id_val := hiv, flags_val := hfv, qdcount_val := hcv,
    questions_zero := rfl, opts_zero := rfl, first_none := rfl, opt_none := rfl }⟩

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
    (hq : query.questions.val + 1 ≤ Usize.max) (ho : query.opts.val + 1 ≤ Usize.max)
    (ht : responder.read.take query ev = ok query') : Kept query' (evs ++ [ev]) := by
  obtain ⟨hf, hqc, hop, hoc⟩ := hk
  unfold responder.read.take at ht
  cases ev with
  | Header _ =>
    rw [ok.injEq] at ht; subst ht
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [firstAsked_append, ← hf]; simp [firstAsked]
    · rw [List.countP_append, hqc]; simp [isQuestionEvent]
    · rw [firstOpt_append, ← hop]; simp [firstOpt]
    · rw [List.countP_append, hoc]; simp [isOptEvent]
  | Question asked =>
    obtain ⟨n, hn, hnv⟩ := usize_succ query.questions hq
    have hop' : firstOpt (evs ++ [fictionet_proto_dns.dns_message.Event.Question asked]) = firstOpt evs := by
      rw [firstOpt_append]; simp [firstOpt]
    have hoc' : (evs ++ [fictionet_proto_dns.dns_message.Event.Question asked]).countP isOptEvent = evs.countP isOptEvent := by
      rw [List.countP_append]; simp [isOptEvent]
    have hqc' : (evs ++ [fictionet_proto_dns.dns_message.Event.Question asked]).countP isQuestionEvent = evs.countP isQuestionEvent + 1 := by
      rw [List.countP_append]; simp [isQuestionEvent]
    by_cases h0 : query.questions = 0#usize
    · have h0v : query.questions.val = 0 := by simp [h0]
      have hn' := hn
      rw [h0] at hn'
      simp only [h0, ↓reduceIte, bind_ok, hn', ok.injEq] at ht
      subst ht
      have hnone : firstAsked evs = none := firstAsked_none evs (by omega)
      refine ⟨?_, ?_, ?_, ?_⟩
      · show _ = _
        rw [firstAsked_append, hnone]; simp [firstAsked, askedFields]
      · show _ = _
        rw [hqc']; simp only at hnv ⊢; omega
      · show _ = _
        rw [hop', hop]
      · show _ = _
        rw [hoc', hoc]
    · simp only [h0, ↓reduceIte, bind_ok, hn, ok.injEq] at ht
      subst ht
      have hpos : 0 < evs.countP isQuestionEvent := by
        have : query.questions.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by simp [h]))
        omega
      have hsome := firstAsked_some evs hpos
      refine ⟨?_, ?_, ?_, ?_⟩
      · show query.first.map askedFields = _
        rw [firstAsked_append, hf]
        cases h : firstAsked evs with
        | none => rw [h] at hsome; cases hsome
        | some a => rfl
      · show _ = _
        rw [hqc']; simp only at hnv ⊢; omega
      · show _ = _
        rw [hop', hop]
      · show _ = _
        rw [hoc', hoc]
  | Record sec record =>
    obtain ⟨n, hn, hnv⟩ := usize_succ query.opts ho
    have hfa' : firstAsked (evs ++ [fictionet_proto_dns.dns_message.Event.Record sec record]) = firstAsked evs := by
      rw [firstAsked_append]; simp [firstAsked]
    have hqc' : (evs ++ [fictionet_proto_dns.dns_message.Event.Record sec record]).countP isQuestionEvent = evs.countP isQuestionEvent := by
      rw [List.countP_append]; simp [isQuestionEvent]
    have hplain : firstOpt [fictionet_proto_dns.dns_message.Event.Record sec record] = none → isOptEvent (fictionet_proto_dns.dns_message.Event.Record sec record) = false →
        query' = query → Kept query' (evs ++ [fictionet_proto_dns.dns_message.Event.Record sec record]) := by
      intro h1 h2 h3
      subst h3
      refine ⟨by rw [hfa', hf], by rw [hqc', hqc], ?_, ?_⟩
      · rw [firstOpt_append, ← hop, h1]; simp
      · rw [List.countP_append, hoc]; simp [h2]
    cases sec with
    | Answer =>
      simp only [bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ok.injEq] at ht
      exact hplain (by simp [firstOpt]) (by simp [isOptEvent]) ht.symm
    | Authority =>
      simp only [bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ok.injEq] at ht
      exact hplain (by simp [firstOpt]) (by simp [isOptEvent]) ht.symm
    | Additional =>
      by_cases hk : record.kind = 41#u16
      · have hoc' : (evs ++ [fictionet_proto_dns.dns_message.Event.Record .Additional record]).countP isOptEvent =
            evs.countP isOptEvent + 1 := by
          rw [List.countP_append]; simp [isOptEvent, hk]
        by_cases h0 : query.opts = 0#usize
        · have h0v : query.opts.val = 0 := by simp [h0]
          have hn' := hn
          rw [h0] at hn'
          simp only [bind_ok, hk, h0, decide_true, Bool.and_self, Bool.and_true, ↓reduceIte, hn',
            ok.injEq] at ht
          subst ht
          have hnone : firstOpt evs = none := firstOpt_none evs (by omega)
          refine ⟨?_, ?_, ?_, ?_⟩
          · show _ = _
            rw [hfa', hf]
          · show _ = _
            rw [hqc', hqc]
          · show _ = _
            rw [firstOpt_append, hnone]; simp [firstOpt, optFields, hk]
          · show _ = _
            rw [hoc']; simp only at hnv ⊢; omega
        · simp only [bind_ok, hk, h0, decide_true, Bool.and_self, Bool.and_true, ↓reduceIte, hn,
            ok.injEq] at ht
          subst ht
          have hpos : 0 < evs.countP isOptEvent := by
            have : query.opts.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by simp [h]))
            omega
          have hsome := firstOpt_some evs hpos
          refine ⟨?_, ?_, ?_, ?_⟩
          · show _ = _
            rw [hfa', hf]
          · show _ = _
            rw [hqc', hqc]
          · show query.opt.map optFields = _
            rw [firstOpt_append, hop]
            cases h : firstOpt evs with
            | none => rw [h] at hsome; cases hsome
            | some a => rfl
          · show _ = _
            rw [hoc']; simp only at hnv ⊢; omega
      · simp only [bind_ok, hk, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          ok.injEq] at ht
        exact hplain (by simp [firstOpt, hk]) (by simp [isOptEvent, hk]) ht.symm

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
  cases ev with
  | Header _ =>
    exact ⟨query, {
      ok_eq := by unfold responder.read.take; rfl, id_eq := rfl, flags_eq := rfl, qdcount_eq := rfl,
      questions_le := by omega, opts_le := by omega }⟩
  | Question asked =>
    obtain ⟨n, hn, hnv⟩ := usize_succ query.questions hq
    by_cases h0 : query.questions = 0#usize
    · have hn' := hn
      rw [h0] at hn'
      have h0v : query.questions.val = 0 := by simp [h0]
      -- the query `take` makes
      obtain ⟨query', ht⟩ : ∃ query', responder.read.take query (.Question asked) = ok query' := by
        unfold responder.read.take; simp only [h0, ↓reduceIte, bind_ok, hn']; exact ⟨_, rfl⟩
      have ht' := ht
      unfold responder.read.take at ht'
      simp only [h0, ↓reduceIte, bind_ok, hn', ok.injEq] at ht'
      subst ht'
      exact ⟨_, {
        ok_eq := ht, id_eq := rfl, flags_eq := rfl, qdcount_eq := rfl,
        questions_le := by simp; omega, opts_le := by simp }⟩
    · exact ⟨{ query with questions := n }, {
        ok_eq := by unfold responder.read.take; simp only [h0, ↓reduceIte, bind_ok, hn],
        id_eq := rfl, flags_eq := rfl, qdcount_eq := rfl,
        questions_le := by simp; omega, opts_le := by simp }⟩
  | Record sec record =>
    obtain ⟨n, hn, hnv⟩ := usize_succ query.opts ho
    cases sec
    · exact ⟨query, {
        ok_eq := by unfold responder.read.take; simp, id_eq := rfl, flags_eq := rfl, qdcount_eq := rfl,
        questions_le := by omega, opts_le := by omega }⟩
    · exact ⟨query, {
        ok_eq := by unfold responder.read.take; simp, id_eq := rfl, flags_eq := rfl, qdcount_eq := rfl,
        questions_le := by omega, opts_le := by omega }⟩
    · by_cases hk : record.kind = 41#u16
      · by_cases h0 : query.opts = 0#usize
        · have hn' := hn
          rw [h0] at hn'
          have h0v : query.opts.val = 0 := by simp [h0]
          -- the query `take` makes
          obtain ⟨query', ht⟩ : ∃ query',
              responder.read.take query (.Record .Additional record) = ok query' := by
            unfold responder.read.take
            simp only [bind_ok, hk, h0, decide_true, Bool.and_self, Bool.and_true, ↓reduceIte, hn']
            exact ⟨_, rfl⟩
          have ht' := ht
          unfold responder.read.take at ht'
          simp only [bind_ok, hk, h0, decide_true, Bool.and_self, Bool.and_true, ↓reduceIte, hn',
            ok.injEq] at ht'
          subst ht'
          exact ⟨_, {
            ok_eq := ht, id_eq := rfl, flags_eq := rfl, qdcount_eq := rfl,
            questions_le := by simp, opts_le := by simp; omega }⟩
        · exact ⟨{ query with opts := n }, {
            ok_eq := by unfold responder.read.take; simp only [bind_ok, hk, h0, decide_true, Bool.and_self, Bool.and_true, ↓reduceIte, hn],
            id_eq := rfl, flags_eq := rfl, qdcount_eq := rfl,
            questions_le := by simp, opts_le := by simp; omega }⟩
      · exact ⟨query, {
          ok_eq := by unfold responder.read.take; simp [hk], id_eq := rfl, flags_eq := rfl, qdcount_eq := rfl,
          questions_le := by omega, opts_le := by omega }⟩

/-! ## The reader's turns, as `DnsMessage.read_message_rfc` states them -/

/-- The state of `DnsMessage.read_message_rfc`'s fold: position, reader,
events, error, and whether the reader is done. -/
abbrev St := Usize × fictionet_proto_dns.dns_message.ReadMessage ×
  List fictionet_proto_dns.dns_message.Event × Option fictionet_proto_dns.dns_message.Error × Bool

@[simp] abbrev stPos : St → Usize | (p, _, _, _, _) => p
@[simp] abbrev stReader : St → fictionet_proto_dns.dns_message.ReadMessage | (_, r, _, _, _) => r
@[simp] abbrev stEvents : St → List fictionet_proto_dns.dns_message.Event | (_, _, evs, _, _) => evs
@[simp] abbrev stErr : St → Option fictionet_proto_dns.dns_message.Error | (_, _, _, err, _) => err
@[simp] abbrev stDone : St → Bool | (_, _, _, _, d) => d

/-- One turn of the fold in `DnsMessage.read_message_rfc`. -/
def step (msg : Slice U8) (st : St) (_ : Nat) : Result St :=
  let (pos, reader, evs, _, done) := st
  if done then ok st
  else do
    let (n, p1) ← fictionet_proto_dns.dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run
      reader (Slice.drop msg pos)
    let pos1 := core.num.Usize.saturating_add pos n
    let (out, p2) ←
      fictionet_proto_dns.dns_message.ReadMessage.Insts.Fictionet_codecMachineSourceResultFedEventError.next p1
    match out with
    | some (.Ok (.More ev)) =>
      ok (pos1, p2, evs ++ [ev], none, false)
    | some (.Ok (.Last ev)) =>
      ok (pos1, p2, evs ++ [ev], none, true)
    | some (.Err e) =>
      ok (pos1, p2, evs, some e, true)
    | none =>
      let (e, p3) ←
        fictionet_proto_dns.dns_message.ReadMessage.Insts.Fictionet_codecParseParseEventError.end p2
      match e with
      | .Ok () => ok (pos1, p3, evs, none, true)
      | .Err err => ok (pos1, p3, evs, some err, true)

theorem fold_done (msg : Slice U8) :
    ∀ (l : List Nat) (st : St), stDone st = true → List.foldlM (step msg) st l = ok st := by
  intro l
  induction l with
  | nil => intro st _; rfl
  | cons x l ih =>
    intro st h
    have hs : step msg st x = ok st := by
      rcases st with ⟨p, r, evs, ⟨err, done⟩⟩
      simp only [stDone] at h
      simp [step, h]
    simp only [List.foldlM_cons, hs]
    change Aeneas.Std.bind (ok st) (fun init => List.foldlM (step msg) init l) = ok st
    rw [bind_ok]
    exact ih st h

/-- How the responder's loop state stands to the fold's. -/
def Rel (reader : fictionet_proto_dns.dns_message.ReadMessage) (pos events : Std.Usize)
    (ended : responder.read.Turn) (st : St) : Prop :=
  stPos st = pos ∧ stReader st = reader ∧ events.val = (stEvents st).length ∧
  ((ended = .More ∧ stDone st = false ∧ stErr st = none) ∨
   (ended = .Last ∧ stDone st = true ∧ stErr st = none) ∨
   (ended = .Failed ∧ stDone st = true ∧ (stErr st).isSome = true))

/-- The rest of the query from `pos`, as the responder takes it. -/
theorem rest_eq (q : Slice U8) (pos : Std.Usize) :
    (if pos ≤ Slice.len q then
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) q
          { start := pos }
      else
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) q
          { start := Slice.len q }) = ok (Slice.drop q pos) := by
  by_cases h : pos ≤ Slice.len q
  · have hv : pos.val ≤ q.length := by scalar_tac
    simp [h, core.slice.index.SliceIndexRangeFromUsizeSlice.index, hv]
  · have hv : ¬ pos.val ≤ q.length := by scalar_tac
    simp only [h, ↓reduceIte, Slice.index_SliceIndexRangeFromUsizeSliceInst,
      core.slice.index.SliceIndexRangeFromUsizeSlice.index]
    have hl : (Slice.len q).val ≤ q.length := by simp
    simp only [hl, ↓reduceIte]
    congr 1
    apply Slice.ext
    simp only [Slice.getElem!_val_drop]
    have hlen : q.val.length < pos.val := by simp [Slice.length] at hv; omega
    have hl2 : q.val.length ≤ (Slice.len q).val := by simp
    rw [List.drop_eq_nil_of_le hl2, List.drop_eq_nil_of_le (Nat.le_of_lt hlen)]

/-- One turn: when the reader is not done, the responder's loop takes the
same step as the fold. -/
structure LoopStepOut (q : Slice U8) (turns turn : Std.Usize)
    (reader : fictionet_proto_dns.dns_message.ReadMessage) (query : responder.read.Query)
    (pos events : Std.Usize) (evs : List fictionet_proto_dns.dns_message.Event) (s1 : St) : Type where
  query1 : responder.read.Query
  events1 : Std.Usize
  ended1 : responder.read.Turn
  turn1 : Std.Usize
  loop_eq : responder.read.read_loop q reader query pos events .More turns turn =
    responder.read.read_loop q s1.2.1 query1 s1.1 events1 ended1 turns turn1
  turn_succ : turn1.val = turn.val + 1
  rel : Rel s1.2.1 s1.1 events1 ended1 s1
  id_eq : query1.id = query.id
  flags_eq : query1.flags = query.flags
  qdcount_eq : query1.qdcount = query.qdcount
  questions_le : query1.questions.val ≤ events1.val
  opts_le : query1.opts.val ≤ events1.val
  events_le : events1.val ≤ events.val + 1
  kept : Kept query evs → Kept query1 s1.2.2.1

theorem loop_step (q : Slice U8) (turns turn : Std.Usize)
    (reader : fictionet_proto_dns.dns_message.ReadMessage) (query : responder.read.Query)
    (pos events : Std.Usize) (evs : List fictionet_proto_dns.dns_message.Event) (s1 : St) (x : Nat)
    (hlt : turn.val < turns.val) (hturns : turns.val ≤ Usize.max)
    (hev : events.val = evs.length) (hstep : step q (pos, reader, evs, none, false) x = ok s1)
    (hqe : query.questions.val ≤ events.val) (hoe : query.opts.val ≤ events.val)
    (het : events.val ≤ turn.val) :
    Nonempty (LoopStepOut q turns turn reader query pos events evs s1) := by
  have hltu : turn < turns := by scalar_tac
  obtain ⟨turn1, hturn1, hturn1v⟩ := usize_succ turn (by omega)
  simp only [step, Bool.false_eq_true, ↓reduceIte] at hstep
  obtain ⟨⟨n, r1⟩, hrun, hstep⟩ := bind_eq_ok hstep
  try simp only at hstep
  obtain ⟨⟨o, r2⟩, hnext, hstep⟩ := bind_eq_ok hstep
  try simp only at hstep
  have hev1 : events.val + 1 ≤ Usize.max := by omega
  obtain ⟨events2, hev2, hev2v⟩ := usize_succ events hev1
  have hq1 : query.questions.val + 1 ≤ Usize.max := by omega
  have ho1 : query.opts.val + 1 ≤ Usize.max := by omega
  cases o with
  | none =>
    try simp only at hstep
    obtain ⟨⟨e, r3⟩, hendr, hstep⟩ := bind_eq_ok hstep
    try simp only at hstep
    cases e with
    | Ok u =>
      have h2 := Result.ok.injEq.mp hstep
      subst h2
      exact ⟨{
        query1 := query, events1 := events, ended1 := .Last, turn1 := turn1,
        loop_eq := (by rw [responder.read.read_loop.eq_1]; simp only [hltu, ↓reduceIte, bind_ok]; rw [rest_eq q pos, bind_ok, hrun, bind_ok]; simp only [lift, bind_ok]; simp [hnext, hendr, hturn1]), turn_succ := hturn1v,
        rel := ⟨rfl, rfl, hev, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩,
        id_eq := rfl, flags_eq := rfl, qdcount_eq := rfl,
        questions_le := hqe, opts_le := hoe, events_le := by omega, kept := id }⟩
    | Err err =>
      have h2 := Result.ok.injEq.mp hstep
      subst h2
      exact ⟨{
        query1 := query, events1 := events, ended1 := .Failed, turn1 := turn1,
        loop_eq := (by rw [responder.read.read_loop.eq_1]; simp only [hltu, ↓reduceIte, bind_ok]; rw [rest_eq q pos, bind_ok, hrun, bind_ok]; simp only [lift, bind_ok]; simp [hnext, hendr, hturn1]), turn_succ := hturn1v,
        rel := ⟨rfl, rfl, hev, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩,
        id_eq := rfl, flags_eq := rfl, qdcount_eq := rfl,
        questions_le := hqe, opts_le := hoe, events_le := by omega, kept := id }⟩
  | some res =>
    cases res with
    | Err err =>
      have h2 := Result.ok.injEq.mp hstep
      subst h2
      exact ⟨{
        query1 := query, events1 := events, ended1 := .Failed, turn1 := turn1,
        loop_eq := (by rw [responder.read.read_loop.eq_1]; simp only [hltu, ↓reduceIte, bind_ok]; rw [rest_eq q pos, bind_ok, hrun, bind_ok]; simp only [lift, bind_ok]; simp [hnext, hturn1]), turn_succ := hturn1v,
        rel := ⟨rfl, rfl, hev, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩,
        id_eq := rfl, flags_eq := rfl, qdcount_eq := rfl,
        questions_le := hqe, opts_le := hoe, events_le := by omega, kept := id }⟩
    | Ok f =>
      cases f with
      | More ev =>
        have h2 := Result.ok.injEq.mp hstep
        subst h2
        obtain ⟨query', _ht⟩ := take_spec query ev hq1 ho1
        have htake := _ht.ok_eq; have hid := _ht.id_eq; have hfl := _ht.flags_eq; have hqd := _ht.qdcount_eq
        have hqs := _ht.questions_le; have hos := _ht.opts_le
        exact ⟨{
          query1 := query', events1 := events2, ended1 := .More, turn1 := turn1,
          loop_eq := (by rw [responder.read.read_loop.eq_1]; simp only [hltu, ↓reduceIte, bind_ok]; rw [rest_eq q pos, bind_ok, hrun, bind_ok]; simp only [lift, bind_ok]; simp [hnext, htake, hev2, hturn1]), turn_succ := hturn1v,
          rel := ⟨rfl, rfl, by simp [hev2v, hev], Or.inl ⟨rfl, rfl, rfl⟩⟩,
          id_eq := hid, flags_eq := hfl, qdcount_eq := hqd,
          questions_le := by omega, opts_le := by omega, events_le := by omega,
          kept := fun hk => take_kept query query' evs ev hk hq1 ho1 htake }⟩
      | Last ev =>
        have h2 := Result.ok.injEq.mp hstep
        subst h2
        obtain ⟨query', _ht⟩ := take_spec query ev hq1 ho1
        have htake := _ht.ok_eq; have hid := _ht.id_eq; have hfl := _ht.flags_eq; have hqd := _ht.qdcount_eq
        have hqs := _ht.questions_le; have hos := _ht.opts_le
        exact ⟨{
          query1 := query', events1 := events2, ended1 := .Last, turn1 := turn1,
          loop_eq := (by rw [responder.read.read_loop.eq_1]; simp only [hltu, ↓reduceIte, bind_ok]; rw [rest_eq q pos, bind_ok, hrun, bind_ok]; simp only [lift, bind_ok]; simp [hnext, htake, hev2, hturn1]), turn_succ := hturn1v,
          rel := ⟨rfl, rfl, by simp [hev2v, hev], Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩,
          id_eq := hid, flags_eq := hfl, qdcount_eq := hqd,
          questions_le := by omega, opts_le := by omega, events_le := by omega,
          kept := fun hk => take_kept query query' evs ev hk hq1 ho1 htake }⟩

theorem fold_nil (q : Slice U8) (st sF : St) (h : List.foldlM (step q) st [] = ok sF) : sF = st := by
  have : (List.foldlM (step q) st [] : Result St) = ok st := rfl
  rw [this, ok.injEq] at h
  exact h.symm

/-- A reader that is done stays where it is. -/
theorem loop_done (q : Slice U8) (turns turn : Std.Usize)
    (reader : fictionet_proto_dns.dns_message.ReadMessage) (query : responder.read.Query)
    (pos events : Std.Usize) (ended : responder.read.Turn) (hne : ended ≠ .More) :
    responder.read.read_loop q reader query pos events ended turns turn =
      ok (reader, query, pos, events, ended) := by
  unfold responder.read.read_loop
  cases ended with
  | More => exact absurd rfl hne
  | Last => simp
  | Failed => simp

/-- The whole loop follows the fold to its end. -/
structure LoopSpecAt (q : Slice U8) (turns : Std.Usize) (sF : St)
    (reader : fictionet_proto_dns.dns_message.ReadMessage) (query : responder.read.Query)
    (pos events : Std.Usize) (ended : responder.read.Turn) (turn : Std.Usize)
    (query' : responder.read.Query) (events' : Std.Usize) (ended' : responder.read.Turn) : Prop where
  ok_eq : responder.read.read_loop q reader query pos events ended turns turn =
    ok (sF.2.1, query', sF.1, events', ended')
  rel : Rel sF.2.1 sF.1 events' ended' sF
  id_eq : query'.id = query.id
  flags_eq : query'.flags = query.flags
  qdcount_eq : query'.qdcount = query.qdcount
  kept : Kept query' sF.2.2.1

theorem loop_spec (q : Slice U8) (turns : Std.Usize) (hturns : turns.val ≤ Usize.max) :
    ∀ (l : List Nat) (st sF : St) (reader : fictionet_proto_dns.dns_message.ReadMessage)
      (query : responder.read.Query) (pos events : Std.Usize) (ended : responder.read.Turn)
      (turn : Std.Usize),
      List.foldlM (step q) st l = ok sF →
      turn.val + l.length = turns.val →
      Rel reader pos events ended st →
      query.questions.val ≤ events.val → query.opts.val ≤ events.val → events.val ≤ turn.val →
      Kept query st.2.2.1 →
      ∃ query' events' ended', LoopSpecAt q turns sF reader query pos events ended turn query' events' ended' := by
  intro l
  induction l with
  | nil =>
    intro st sF reader query pos events ended turn hfold hlen hrel _ _ _ hkept
    have hsF := fold_nil q st sF hfold
    subst hsF
    have hge : ¬ (turn < turns) := by simp at hlen; scalar_tac
    obtain ⟨p, r, evs, _hr17⟩ := sF; obtain ⟨err, dn⟩ := _hr17
    obtain ⟨rfl, rfl, hev, hend⟩ := hrel
    refine ⟨query, events, ended, {
      ok_eq := ?_, rel := ⟨rfl, rfl, hev, hend⟩, id_eq := rfl, flags_eq := rfl, qdcount_eq := rfl, kept := hkept }⟩
    unfold responder.read.read_loop
    simp [hge]
  | cons x l ih =>
    intro st sF reader query pos events ended turn hfold hlen hrel hqe hoe het hkept
    have hlt : turn.val < turns.val := by simp at hlen; omega
    change Aeneas.Std.bind (step q st x) (fun s => List.foldlM (step q) s l) = ok sF at hfold
    obtain ⟨s1, hs1, hfold'⟩ := bind_eq_ok hfold
    obtain ⟨p, r, evs, _hr16⟩ := st; obtain ⟨err, dn⟩ := _hr16
    obtain ⟨rfl, rfl, hev, hend⟩ := hrel
    rcases hend with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, herr⟩ | ⟨rfl, rfl, herr⟩
    · obtain ⟨ls⟩ :=
        loop_step q turns turn r query p events evs s1 x hlt hturns hev hs1 hqe hoe het
      have hturn1 := ls.turn_succ; have he1 := ls.events_le
      obtain ⟨query', events', ended', hl⟩ :=
        ih s1 sF s1.2.1 ls.query1 s1.1 ls.events1 ls.ended1 ls.turn1 hfold' (by simp at hlen; omega) ls.rel
          ls.questions_le ls.opts_le (by omega) (ls.kept hkept)
      exact ⟨query', events', ended', {
        ok_eq := by rw [ls.loop_eq, hl.ok_eq], rel := hl.rel,
        id_eq := by rw [hl.id_eq, ls.id_eq], flags_eq := by rw [hl.flags_eq, ls.flags_eq],
        qdcount_eq := by rw [hl.qdcount_eq, ls.qdcount_eq], kept := hl.kept }⟩
    all_goals
      have hs : step q (p, r, evs, err, true) x = ok (p, r, evs, err, true) := by simp [step]
      rw [hs, ok.injEq] at hs1
      subst hs1
      rw [fold_done q l _ rfl, ok.injEq] at hfold'
      subst hfold'
      refine ⟨query, events, _, {
        ok_eq := loop_done q turns turn _ query _ events _ (by simp),
        rel := ⟨rfl, rfl, hev, ?_⟩, id_eq := rfl, flags_eq := rfl, qdcount_eq := rfl, kept := hkept }⟩
      first
        | exact Or.inr (Or.inl ⟨rfl, rfl, herr⟩)
        | exact Or.inr (Or.inr ⟨rfl, rfl, herr⟩)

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
  have hfold' : List.foldlM (step q) (0#usize, p0, [], none, false)
      (List.range (q.val.length + 2)) = ok (posF, pF, evs, errOpt, true) := hfold
  obtain ⟨Q0, _hs⟩ := start_spec q h12
  have hstart := _hs.ok_eq; have hid := _hs.id_val; have hfl := _hs.flags_val; have hqd := _hs.qdcount_val
  have hqs := _hs.questions_zero; have hos := _hs.opts_zero; have hfirst0 := _hs.first_none; have hopt0 := _hs.opt_none
  obtain ⟨turns, hturns, hturnsv⟩ := ok_of_spec (UScalar.add_spec (x := Slice.len q) (y := 2#usize)
    (by scalar_tac))
  have hturnsv' : turns.val = q.val.length + 2 := by simpa using hturnsv
  obtain ⟨query', events', ended', _hl⟩ :=
    loop_spec q turns (by omega) (List.range (q.val.length + 2)) _ _ p0 Q0 0#usize 0#usize
      .More 0#usize hfold' (by simp [hturnsv']) ⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
      (by simp [hqs]) (by simp [hos]) (by simp)
      ⟨by rw [hfirst0]; rfl, by rw [hqs]; rfl, by rw [hopt0]; rfl, by rw [hos]; rfl⟩
  have hloop := _hl.ok_eq; have hrelF := _hl.rel; have hid' := _hl.id_eq; have hfl' := _hl.flags_eq
  have hqd' := _hl.qdcount_eq; have hkept := _hl.kept
  obtain ⟨-, -, hev, hend⟩ := hrelF
  have hend' : (ended' = .Last ∧ errOpt = none) ∨ (ended' = .Failed ∧ errOpt.isSome = true) := by
    rcases hend with ⟨-, h, -⟩ | ⟨h1, -, h2⟩ | ⟨h1, -, h2⟩
    · cases h
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  have hb : ∃ b, (match ended' with
      | responder.read.Turn.More => ok false
      | responder.read.Turn.Last => ok true
      | responder.read.Turn.Failed => ok false : Result Bool) = ok b ∧
      (b = true ↔ errOpt = none) := by
    rcases hend' with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact ⟨true, rfl, by simp [h]⟩
    · refine ⟨false, rfl, ?_⟩
      cases errOpt <;> simp_all
  obtain ⟨b, hbm, hbiff⟩ := hb
  refine ⟨{ query' with
      whole := ((b && decide (posF = Slice.len q)) && decide (events' > 0#usize)),
      opt_present := decide ((Dns.optScan true wire(q.val)).count > 0) }, evs, {
    ok_eq := ?_, id_val := ?_, flags_val := ?_, qdcount_val := ?_,
    opt_present := rfl, whole_iff := ?_, kept := hkept,
    decoded_events := ?_, received_questions := ?_,
    recovered_opt := fun o ho => (hrec o ho).2 }⟩
  · unfold responder.read.read
    rcases hend' with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp only [ok.injEq] at hbm <;> subst hbm <;>
      simp [hp0, hstart, hturns, hloop, hopt]
  · simp [hid', hid]
  · simp [hfl', hfl]
  · simp [hqd', hqd]
  · simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt]
    rw [hbiff]
    have hpos : posF = Slice.len q ↔ posF.val = q.val.length := by
      constructor
      · intro h; rw [h]; simp
      · intro h; scalar_tac
    have hevp : 0#usize < events' ↔ evs ≠ [] := by
      rw [ne_eq, ← List.length_eq_zero_iff]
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
      exact ⟨h, evsQ, evsAn, ⟨evsNs, evsAr, hevs, ⟨hqm, hhd, han, ⟨hns, har⟩⟩⟩⟩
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
      exact ⟨h, evsQ, rest, ⟨hevs, hqm, hhd, hrest⟩⟩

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

/-- RFC 6891 6.1.1, RFC 3225 3: the OPT the query keeps (`Query::opt`, the
first OPT event of the additional section) is the OPT `Dns.recoveredOpt`
recovers from octets that do not decode: its payload size, VERSION and DO
bit. -/
theorem kept_recovered (q : Slice U8) (Q : responder.read.Query)
    (evs : List fictionet_proto_dns.dns_message.Event) (o : Dns.Opt) (hk : Kept Q evs)
    (h : DnsMessage.FirstOptRec q evs o) :
    ∃ op, Q.opt = some op ∧ op.payload.val = o.udpPayloadSize.val ∧
      op.ttl.val / 2 ^ 16 % 256 = o.version.val ∧ (op.ttl.val / 2 ^ 15 % 2 == 1) = o.dnssecOk := by
  obtain ⟨pre, rec, post, _hr1⟩ := h; obtain ⟨rfl, hpre, hk41, _hr2⟩ := _hr1
  obtain ⟨hcls, _, hver, _hr3⟩ := _hr2; obtain ⟨hdo, -⟩ := _hr3
  have hf : firstOpt (pre ++ .Record .Additional rec :: post) = some (rec.class, rec.ttl) := by
    unfold firstOpt
    rw [List.findSome?_append]
    have h0 := firstOpt_pre pre hpre
    unfold firstOpt at h0
    rw [h0]
    simp [List.findSome?_cons, hk41]
  rw [← hk.2.2.1] at hf
  obtain ⟨op, hop, hfo⟩ := Option.map_eq_some_iff.mp hf
  simp only [optFields, Prod.mk.injEq] at hfo
  obtain ⟨hpay, httl⟩ := hfo
  exact ⟨op, hop, by rw [hpay]; exact hcls, by rw [httl]; exact hver, by rw [httl]; exact hdo⟩

end DnsResponderRead
