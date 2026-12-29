import FictionetEngineDns
import Dns.Facts.ProtoSpec
import DnsEngine.Record.Notation

/-! # What the `reply_lookup` theorems state, by name

`DnsEngineReplyLookup.reply_lookup_rfc` and `reply_lookup_udp_rfc` state
what a matched reply shows as nested conjunctions (their statements are
pinned as written). Each part has a structure here with one named field per
fact and an `_iff` that says it is the statement's conjunction:
`LookupMatched` (QR, OPCODE and the row), `RowAnswered` (the row in its
slot), `AttemptAnswered` (the transmission answered), and over UDP
`UdpRowMatched` and `UdpSentMatched`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open fictionet_core.addresses
open DnsEngineNotation

namespace DnsEngineReplyLookup

variable {B : Type} {L S A C Q P X R : Std.Usize}

/-- A transmission `a` at position `i` of the row `p` that the reply `r`
answers: in flight, with the reply's ID, and taken by the test `t`. -/
structure AttemptAnswered (p : Pending S A) (r : Dns.Message) (t : reply.Answers)
    (i : Nat) (a : Attempt) : Prop where
  /-- In flight. -/
  lt : i < p.attempt_count.val
  /-- At position `i`. -/
  at_i : p.attempts.val[i]? = some a
  /-- With the reply's ID. -/
  id_eq : a.id.val = r.header.id.val
  /-- Taken by the test. -/
  answers : reply.Answers.Insts.Fictionet_engine_dnsTableTestAttempt.test t a = ok true

theorem attempt_answered_iff {p : Pending S A} {r : Dns.Message} {t : reply.Answers}
    {i : Nat} {a : Attempt} :
    (i < p.attempt_count.val ∧ p.attempts.val[i]? = some a ∧ a.id.val = r.header.id.val ∧
      reply.Answers.Insts.Fictionet_engine_dnsTableTestAttempt.test t a = ok true) ↔
      AttemptAnswered p r t i a := by
  constructor
  · rintro ⟨lt, at_i, id_eq, answers⟩
    exact { lt, at_i, id_eq, answers }
  · intro h
    exact ⟨h.lt, h.at_i, h.id_eq, h.answers⟩

/-- The lookup in slot `slot`, row `p`, that `reply_lookup` matched at
position `at_`: within its deadline, the reply fits its question, and one of
its transmissions is answered (`AttemptAnswered`). -/
structure RowAnswered (octInst : message.Octets B) (s0 : Dns L S A C Q P X) (route : Route)
    (msg : message.Message B R) (r : Dns.Message) (key : Attempt → reply.Answers) (at_ slot : Std.Usize)
    (p : Pending S A) : Prop where
  /-- The slot of position `at_`. -/
  slot_eq : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) s0.lookups at_ = ok slot
  /-- The row in that slot. -/
  row : s0.lookups.rows.val[slot.val]? = some p
  /-- Within its deadline. -/
  live : s0.now.val < p.request.deadline.val
  /-- The reply asks its question. -/
  fits : reply.question_fits octInst msg route p = ok true
  /-- A transmission the reply answers. -/
  attempt : ∃ (i : Nat) (a : Attempt), i < p.attempt_count.val ∧ p.attempts.val[i]? = some a ∧
    a.id.val = r.header.id.val ∧
    reply.Answers.Insts.Fictionet_engine_dnsTableTestAttempt.test (key a) a = ok true

theorem row_answered_iff {octInst : message.Octets B} {s0 : Dns L S A C Q P X} {route : Route}
    {msg : message.Message B R} {r : Dns.Message} {key : Attempt → reply.Answers}
    {at_ slot : Std.Usize} {p : Pending S A} :
    (slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) s0.lookups at_ = ok slot ∧
      s0.lookups.rows.val[slot.val]? = some p ∧
      s0.now.val < p.request.deadline.val ∧
      reply.question_fits octInst msg route p = ok true ∧
      ∃ (i : Nat) (a : Attempt), i < p.attempt_count.val ∧ p.attempts.val[i]? = some a ∧
        a.id.val = r.header.id.val ∧
        reply.Answers.Insts.Fictionet_engine_dnsTableTestAttempt.test (key a) a = ok true) ↔
      RowAnswered octInst s0 route msg r key at_ slot p := by
  constructor
  · rintro ⟨slot_eq, row, live, fits, attempt⟩
    exact { slot_eq, row, live, fits, attempt }
  · intro h
    exact ⟨h.slot_eq, h.row, h.live, h.fits, h.attempt⟩

/-- A reply `reply_lookup` matched at position `at_`: QR set, OPCODE 0, and the
lookup there (`RowAnswered`). -/
structure LookupMatched (octInst : message.Octets B) (s0 : Dns L S A C Q P X) (route : Route)
    (msg : message.Message B R) (r : Dns.Message) (key : Attempt → reply.Answers) (at_ : Std.Usize) :
    Prop where
  /-- QR is set. -/
  qr : r.header.qr = true
  /-- OPCODE is 0. -/
  opcode : r.header.opcode.val = 0
  /-- The lookup at `at_`. -/
  row : ∃ slot p, slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) s0.lookups at_ = ok slot ∧
    s0.lookups.rows.val[slot.val]? = some p ∧
    s0.now.val < p.request.deadline.val ∧
    reply.question_fits octInst msg route p = ok true ∧
    ∃ (i : Nat) (a : Attempt), i < p.attempt_count.val ∧ p.attempts.val[i]? = some a ∧
      a.id.val = r.header.id.val ∧
      reply.Answers.Insts.Fictionet_engine_dnsTableTestAttempt.test (key a) a = ok true

theorem lookup_matched_iff {octInst : message.Octets B} {s0 : Dns L S A C Q P X} {route : Route}
    {msg : message.Message B R} {r : Dns.Message} {key : Attempt → reply.Answers}
    {at_ : Std.Usize} :
    (r.header.qr = true ∧ r.header.opcode.val = 0 ∧
      ∃ slot p, slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) s0.lookups at_ = ok slot ∧
        s0.lookups.rows.val[slot.val]? = some p ∧
        s0.now.val < p.request.deadline.val ∧
        reply.question_fits octInst msg route p = ok true ∧
        ∃ (i : Nat) (a : Attempt), i < p.attempt_count.val ∧ p.attempts.val[i]? = some a ∧
          a.id.val = r.header.id.val ∧
          reply.Answers.Insts.Fictionet_engine_dnsTableTestAttempt.test (key a) a = ok true) ↔
      LookupMatched octInst s0 route msg r key at_ := by
  constructor
  · rintro ⟨qr, opcode, row⟩
    exact { qr, opcode, row }
  · intro h
    exact ⟨h.qr, h.opcode, h.row⟩

/-- The UDP transmission a reply from `rRemote` to `rLocal` answers (the part
of `reply_lookup_udp_rfc` after the row): at position `i` of the row `p`,
sent from `qLocal` to `qRemote`, and every query it sent for the row's
question matches the reply (`Dns.ResolverResponseMatches`,
`Dns.ResponseMatches`). -/
inductive UdpSentMatched (p : Pending S A) (r : Dns.Message) (rLocal rRemote : Endpoint) : Prop
  | intro (i : Nat) (a : Attempt) (qLocal qRemote : Endpoint)
      (lt : i < p.attempt_count.val) (at_i : p.attempts.val[i]? = some a)
      (route : a.route = .Udp qLocal qRemote)
      (answers_q : ∀ (q : Dns.Message) (qq : Dns.Question),
        q.header.qr = false → q.header.id.val = a.id.val → q.question = [qq] →
        Dns.Name.Valid qq.qname → p.current.len.val ≤ 255 →
        wire(p.current.wire.val.take p.current.len.val) = Dns.Name.flat qq.qname →
        p.request.question.qtype.val = qq.qtype.val →
        p.request.question.qclass.val = qq.qclass.val →
        Dns.ResolverResponseMatches epOf(qLocal) epOf(qRemote) epOf(rRemote) epOf(rLocal) q r ∧
        Dns.ResponseMatches q r)

theorem udp_sent_matched_iff {p : Pending S A} {r : Dns.Message} {rLocal rRemote : Endpoint} :
    (∃ (i : Nat) (a : Attempt) (qLocal qRemote : Endpoint),
      i < p.attempt_count.val ∧ p.attempts.val[i]? = some a ∧
      a.route = .Udp qLocal qRemote ∧
      ∀ (q : Dns.Message) (qq : Dns.Question),
        q.header.qr = false → q.header.id.val = a.id.val → q.question = [qq] →
        Dns.Name.Valid qq.qname → p.current.len.val ≤ 255 →
        wire(p.current.wire.val.take p.current.len.val) = Dns.Name.flat qq.qname →
        p.request.question.qtype.val = qq.qtype.val →
        p.request.question.qclass.val = qq.qclass.val →
        Dns.ResolverResponseMatches epOf(qLocal) epOf(qRemote) epOf(rRemote) epOf(rLocal) q r ∧
        Dns.ResponseMatches q r) ↔ UdpSentMatched p r rLocal rRemote := by
  constructor
  · rintro ⟨i, a, qLocal, qRemote, lt, at_i, route, answers_q⟩
    exact .intro i a qLocal qRemote lt at_i route answers_q
  · rintro ⟨i, a, qLocal, qRemote, lt, at_i, route, answers_q⟩
    exact ⟨i, a, qLocal, qRemote, lt, at_i, route, answers_q⟩

/-- The lookup in slot `slot`, row `p`, a UDP reply matched at position `at_`
(`reply_lookup_udp_rfc`), with the transmission it answers. -/
structure UdpRowMatched (s0 : Dns L S A C Q P X) (r : Dns.Message) (rLocal rRemote : Endpoint)
    (at_ slot : Std.Usize) (p : Pending S A) : Prop where
  /-- The slot of position `at_`. -/
  slot_eq : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) s0.lookups at_ = ok slot
  /-- The row in that slot. -/
  row : s0.lookups.rows.val[slot.val]? = some p
  /-- The UDP transmission the reply answers. -/
  sent : ∃ (i : Nat) (a : Attempt) (qLocal qRemote : Endpoint),
    i < p.attempt_count.val ∧ p.attempts.val[i]? = some a ∧
    a.route = .Udp qLocal qRemote ∧
    ∀ (q : Dns.Message) (qq : Dns.Question),
      q.header.qr = false → q.header.id.val = a.id.val → q.question = [qq] →
      Dns.Name.Valid qq.qname → p.current.len.val ≤ 255 →
      wire(p.current.wire.val.take p.current.len.val) = Dns.Name.flat qq.qname →
      p.request.question.qtype.val = qq.qtype.val →
      p.request.question.qclass.val = qq.qclass.val →
      Dns.ResolverResponseMatches epOf(qLocal) epOf(qRemote) epOf(rRemote) epOf(rLocal) q r ∧
      Dns.ResponseMatches q r

theorem udp_row_matched_iff {s0 : Dns L S A C Q P X} {r : Dns.Message} {rLocal rRemote : Endpoint}
    {at_ slot : Std.Usize} {p : Pending S A} :
    (slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) s0.lookups at_ = ok slot ∧
      s0.lookups.rows.val[slot.val]? = some p ∧
      ∃ (i : Nat) (a : Attempt) (qLocal qRemote : Endpoint),
        i < p.attempt_count.val ∧ p.attempts.val[i]? = some a ∧
        a.route = .Udp qLocal qRemote ∧
        ∀ (q : Dns.Message) (qq : Dns.Question),
          q.header.qr = false → q.header.id.val = a.id.val → q.question = [qq] →
          Dns.Name.Valid qq.qname → p.current.len.val ≤ 255 →
          wire(p.current.wire.val.take p.current.len.val) = Dns.Name.flat qq.qname →
          p.request.question.qtype.val = qq.qtype.val →
          p.request.question.qclass.val = qq.qclass.val →
          Dns.ResolverResponseMatches epOf(qLocal) epOf(qRemote) epOf(rRemote) epOf(rLocal) q r ∧
          Dns.ResponseMatches q r) ↔
      UdpRowMatched s0 r rLocal rRemote at_ slot p := by
  constructor
  · rintro ⟨slot_eq, row, sent⟩
    exact { slot_eq, row, sent }
  · intro h
    exact ⟨h.slot_eq, h.row, h.sent⟩

end DnsEngineReplyLookup
