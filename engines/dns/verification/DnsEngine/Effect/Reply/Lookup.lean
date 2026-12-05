import FictionetEngineDns
import DnsEngine.Effect.Reply
import DnsEngine.Effect.Reply.RfcFields
import Dns.Facts.ProtoSpec
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Lib.RouteSame
import DnsEngine.Effect.Table.Any
import DnsEngine.Effect.Message.Octet
import DnsEngine.Effect.Message.Response
import DnsEngine.Effect.Message.Opcode
import DnsEngine.Effect.Message.Id
import DnsEngine.Effect.Message.Size
import DnsEngine.Effect.Reply.AnswersTest
import DnsEngine.Effect.Reply.Answered
import DnsEngine.Effect.Reply.FirstAnswered
import DnsEngine.Effect.Reply.ReplyLookup

/-! # Which lookup a reply answers: `reply::Dns::reply_lookup` against `rfc/dns`

`Dns::reply_lookup` is the first step of the client's one reply path (the
reply step `Dns::take_reply` runs only on the lookup it picks). These theorems
read its translation directly against `DnsProtoSpec`.

* `response_spec`, `opcode_spec`, `id_spec`: the header bits the engine reads
  are the ones `Dns.decodeHeader` reads (RFC 1035 4.1.1).
* `reply_lookup_rfc`: RFC 1035 7.3, "Discard datagrams which are queries when
  responses are expected": a message with QR clear answers no lookup, and
  neither does one whose OPCODE is not QUERY. A reply `reply_lookup` matches
  to a lookup has QR set, OPCODE 0, and answers one of that lookup's live
  transmissions (ID, route, size) within its deadline, with its question.
* `reply_lookup_udp_rfc`: over UDP, a matched reply meets
  `Dns.ResolverResponseMatches` (RFC 5452 9.1) and `Dns.ResponseMatches`
  (RFC 1035 4.1.1, RFC 7766 7) with the query the matched transmission sent. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEngineReplyLookup

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {B : Type} {L S A C Q P X R : Std.Usize}

local macro "epOf(" e:term ")" : term =>
  `(Dns.Endpoint.mk
    ((($e).addr.val.take (if ($e).wide then 16 else 4)).map (fun b : Std.U8 => UInt8.ofBitVec b.bv))
    (Fin.mk ($e).port.bv.toNat ($e).port.bv.isLt))

local macro "wire(" l:term ")" : term => `(List.map (fun b : Std.U8 => UInt8.ofBitVec b.bv) $l)

/-! ## The header fields (RFC 1035 4.1.1) -/

theorem octet2_spec (bytes : Slice Std.U8) (h2lt : 2 < bytes.val.length) :
    message.octet bytes 2#usize = ok (bytes.val[2]'h2lt) :=
  DnsEffect.Message.octet_of_lt (by change 2 < bytes.val.length; exact h2lt)

/-- QR, as `Dns.decodeHeader` reads it: bit 7 of octet 2. -/
theorem response_spec (octInst : message.Octets B)
    (msg : message.Message B R) (bytes : Slice Std.U8) (r : Dns.Message)
    (hoct : octInst.octets msg.octets = ok bytes) (hlen : 12 ≤ bytes.length)
    (hdec : r.header = Dns.decodeHeader (wire(bytes.val))) :
    message.Message.response octInst msg = ok r.header.qr := by
  have h2lt : 2 < bytes.val.length := by change 2 < bytes.length; omega
  rw [DnsEffect.Message.response_eq octInst msg hoct, List.getElem?_eq_getElem h2lt,
    Option.getD_some]
  set b2 := bytes.val[2]'h2lt with hb2
  have hqr : r.header.qr = ((b2.val / 128) % 2 == 1) := by
    rw [hdec]
    simp [Dns.decodeHeader, Dns.octet, List.getD,
      List.getElem?_map, List.getElem?_eq_getElem h2lt, b2]
  have hb : b2.val < 256 := by scalar_tac
  rw [hqr]
  rcases Nat.lt_or_ge b2.val 128 with h | h
  · have h1 : ¬ (128 ≤ b2.val) := by omega
    have h2 : b2.val / 128 % 2 = 0 := by omega
    simp [h1, h2]
  · have h2 : b2.val / 128 % 2 = 1 := by omega
    simp [h, h2]

/-- OPCODE, as `Dns.decodeHeader` reads it: bits 3 to 6 of octet 2. -/
theorem opcode_spec (octInst : message.Octets B)
    (msg : message.Message B R) (bytes : Slice Std.U8) (r : Dns.Message)
    (hoct : octInst.octets msg.octets = ok bytes) (hlen : 12 ≤ bytes.length)
    (hdec : r.header = Dns.decodeHeader (wire(bytes.val))) :
    ∃ o, message.Message.opcode octInst msg = ok o ∧ o.val = r.header.opcode.val := by
  have h2lt : 2 < bytes.val.length := by change 2 < bytes.length; omega
  have hop : r.header.opcode.val = (bytes.val[2]'h2lt).val / 8 % 16 := by
    rw [hdec]
    simp [Dns.decodeHeader, Dns.bits, Dns.octet, List.getD,
      List.getElem?_map, List.getElem?_eq_getElem h2lt]
  obtain ⟨o, ho, hov⟩ :=
    DnsEffect.Lib.ok_of_spec (DnsEffect.Message.opcode_spec octInst msg hoct)
  refine ⟨o, ho, ?_⟩
  rw [hov, List.getElem?_eq_getElem h2lt, Option.getD_some, hop]

/-- ID, as `Dns.decodeHeader` reads it: octets 0 and 1. -/
theorem id_spec (octInst : message.Octets B)
    (msg : message.Message B R) (bytes : Slice Std.U8) (r : Dns.Message)
    (hoct : octInst.octets msg.octets = ok bytes) (hlen : 12 ≤ bytes.length)
    (hdec : r.header = Dns.decodeHeader (wire(bytes.val))) :
    ∃ v, message.Message.id octInst msg = ok v ∧ v.val = r.header.id.val := by
  have h0lt : 0 < bytes.val.length := by change 0 < bytes.length; omega
  have h1lt : 1 < bytes.val.length := by change 1 < bytes.length; omega
  obtain ⟨v, hv, hvv⟩ := DnsEffect.Lib.ok_of_spec (DnsEffect.Message.id_spec octInst msg hoct)
  refine ⟨v, hv, ?_⟩
  have hbe := DnsEngineReply.be16_wire bytes 0 h1lt
  have hlt : v.val < 2 ^ 16 := by scalar_tac
  have hfn : DnsEngineReply.u8ToByte = (fun b : Std.U8 => UInt8.ofBitVec b.bv) := rfl
  rw [hfn] at hbe
  rw [List.getElem?_eq_getElem h0lt, List.getElem?_eq_getElem h1lt, Option.getD_some,
    Option.getD_some] at hvv
  simp only [Nat.zero_add] at hbe
  rw [hdec]
  simp only [Dns.decodeHeader, Dns.bits]
  rw [hbe, ← hvv]
  exact (Nat.mod_eq_of_lt hlt).symm

/-! ## The test of a reply against one transmission -/

/-- What `Answers`'s test answers on transmission `row`: same ID, same route,
and a size the route allows. -/
private def answersOf (t : reply.Answers) (row : Attempt) : Bool :=
  if row.id = t.id then
    DnsEffect.Lib.routeSame row.route t.route && DnsEffect.Reply.answersSizeFits t row
  else false

private theorem answers_of_eq (t : reply.Answers) (row : Attempt) :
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
private theorem answers_id {t : reply.Answers} {row : Attempt}
    (h : reply.Answers.Insts.Fictionet_engine_dnsTableTestAttempt.test t row = ok true) :
    row.id = t.id := by
  obtain ⟨b, hbt, run⟩ : ∃ b, b = true ∧ DnsEffect.Reply.AnswersTestRun t row b :=
    ⟨_, rfl, (DnsEffect.Reply.answers_test_effect t row true).mp h⟩
  cases run with
  | other_id _ => cases hbt
  | other_route _ _ => cases hbt
  | matched id _ => exact id

/-! ## Partial specs of the matching steps -/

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

/-! ## Top theorems -/

/-- A transmission `a` at position `i` of the row `p` that the reply `r`
answers: in flight, with the reply's ID, and taken by the test `t`. -/
@[mk_iff attemptAnswered_iff]
structure AttemptAnswered (p : Pending S A) (r : Dns.Message) (t : reply.Answers)
    (i : Nat) (a : Attempt) : Prop where
  lt : i < p.attempt_count.val
  at_i : p.attempts.val[i]? = some a
  id_eq : a.id.val = r.header.id.val
  answers : reply.Answers.Insts.Fictionet_engine_dnsTableTestAttempt.test t a = ok true

/-- The lookup in slot `slot`, row `p`, that `reply_lookup` matched at
position `at_`: within its deadline, the reply fits its question, and one of
its transmissions is answered (`AttemptAnswered`). -/
@[mk_iff rowAnswered_iff]
structure RowAnswered (octInst : message.Octets B) (s0 : Dns L S A C Q P X) (route : Route)
    (msg : message.Message B R) (r : Dns.Message) (key : Attempt → reply.Answers) (at_ slot : Std.Usize)
    (p : Pending S A) : Prop where
  slot_eq : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) s0.lookups at_ = ok slot
  row : s0.lookups.rows.val[slot.val]? = some p
  live : s0.now.val < p.request.deadline.val
  fits : reply.question_fits octInst msg route p = ok true
  attempt : ∃ (i : Nat) (a : Attempt), i < p.attempt_count.val ∧ p.attempts.val[i]? = some a ∧
    a.id.val = r.header.id.val ∧
    reply.Answers.Insts.Fictionet_engine_dnsTableTestAttempt.test (key a) a = ok true

/-- A reply `reply_lookup` matched at position `at_`: QR set, OPCODE 0, and the
lookup there (`RowAnswered`). -/
@[mk_iff lookupMatched_iff]
structure LookupMatched (octInst : message.Octets B) (s0 : Dns L S A C Q P X) (route : Route)
    (msg : message.Message B R) (r : Dns.Message) (key : Attempt → reply.Answers) (at_ : Std.Usize) :
    Prop where
  qr : r.header.qr = true
  opcode : r.header.opcode.val = 0
  row : ∃ slot p, slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) s0.lookups at_ = ok slot ∧
    s0.lookups.rows.val[slot.val]? = some p ∧
    s0.now.val < p.request.deadline.val ∧
    reply.question_fits octInst msg route p = ok true ∧
    ∃ (i : Nat) (a : Attempt), i < p.attempt_count.val ∧ p.attempts.val[i]? = some a ∧
      a.id.val = r.header.id.val ∧
      reply.Answers.Insts.Fictionet_engine_dnsTableTestAttempt.test (key a) a = ok true

/-- RFC 1035 7.3: "Discard datagrams which are queries when responses are
expected" (QR, RFC 1035 4.1.1: "whether this message is a query (0), or a
response (1)"). `reply::Dns::reply_lookup` takes no lookup (it returns the
lookup count) for a message whose QR is clear, nor for one whose OPCODE is not
a standard query. A reply it matches to the lookup at position `at_` has QR
set and OPCODE 0, and that lookup, in its slot, is within its deadline, has a
transmission with the reply's ID that the reply answers (`reply::Answers`:
route and size), and asks the reply's question (`reply::question_fits`). -/
theorem reply_lookup_rfc
    (octInst : message.Octets B) (self : Dns L S A C Q P X) (route : Route)
    (msg : message.Message B R) (bytes : Slice Std.U8) (r : Dns.Message)
    (hoct : octInst.octets msg.octets = ok bytes)
    (hlen : 12 ≤ bytes.length)
    (hdec : r.header = Dns.decodeHeader (wire(bytes.val))) :
    (r.header.qr = false →
      reply.Dns.reply_lookup octInst self route msg = ok self.lookups.count) ∧
    (r.header.opcode.val ≠ 0 →
      reply.Dns.reply_lookup octInst self route msg = ok self.lookups.count) ∧
    ∀ at_, reply.Dns.reply_lookup octInst self route msg = ok at_ →
      at_.val < self.lookups.count.val →
      r.header.qr = true ∧ r.header.opcode.val = 0 ∧
      ∃ slot p, slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) self.lookups at_ = ok slot ∧
        self.lookups.rows.val[slot.val]? = some p ∧
        self.now.val < p.request.deadline.val ∧
        reply.question_fits octInst msg route p = ok true ∧
        ∃ (i : Nat) (a : Attempt), i < p.attempt_count.val ∧ p.attempts.val[i]? = some a ∧
          a.id.val = r.header.id.val ∧
          reply.Answers.Insts.Fictionet_engine_dnsTableTestAttempt.test
            { route := route, id := a.id, size := Slice.len bytes } a = ok true := by
  have hresp := response_spec octInst msg bytes r hoct hlen hdec
  obtain ⟨o, hop, hov⟩ := opcode_spec octInst msg bytes r hoct hlen hdec
  obtain ⟨v, hid, hidv⟩ := id_spec octInst msg bytes r hoct hlen hdec
  have hsize := DnsEffect.Message.size_eq octInst msg hoct
  refine ⟨?_, ?_, ?_⟩
  · intro hqr
    rw [hqr] at hresp
    exact (DnsEffect.Reply.reply_lookup_effect octInst self route msg _).mpr (.query hresp)
  · intro hne
    have hone : o ≠ 0#u8 := fun h0 => hne (by rw [← hov, h0]; rfl)
    cases hq : r.header.qr with
    | false =>
      rw [hq] at hresp
      exact (DnsEffect.Reply.reply_lookup_effect octInst self route msg _).mpr (.query hresp)
    | true =>
      rw [hq] at hresp
      exact (DnsEffect.Reply.reply_lookup_effect octInst self route msg _).mpr
        (.other_opcode hresp hop hone)
  · intro at_ h hat
    match (DnsEffect.Reply.reply_lookup_effect octInst self route msg at_).mp h with
    | .query .. => omega
    | .other_opcode .. => omega
    | .closed .. => omega
    | .searched (id := id) (size := size) (test := test) (resp := resp) (opcode := opcode)
        (readId := readId) (readSize := readSize) (testRoute := testRoute) (testId := testId)
        (testSize := testSize) (first := first) .. =>
      have hqr : r.header.qr = true := DnsEffect.Lib.ok_inj (hresp.symm.trans resp)
      have ho : o = 0#u8 := DnsEffect.Lib.ok_inj (hop.symm.trans opcode)
      have hv : v = id := DnsEffect.Lib.ok_inj (hid.symm.trans readId)
      have hsz : Slice.len bytes = size := DnsEffect.Lib.ok_inj (hsize.symm.trans readSize)
      match (DnsEffect.Reply.first_answered_effect octInst self.lookups self.now route msg test
          at_).mp first with
      | .none .. => omega
      | .found (sl := sl) (p := p) (slot := slot) (read := read) (yes := yes) .. =>
        have hans := answered_true octInst p self.now route msg test yes
        obtain ⟨i, hi, hic, htest⟩ := hans.sent
        have hsl : sl.val < L.val := by scalar_tac
        have hp : p = self.lookups.rows.val[sl.val]'(by rw [self.lookups.rows.property]; exact hsl) :=
          DnsEffect.Lib.ok_inj (read.symm.trans (DnsEffect.Table.index_live self.lookups.rows sl hsl))
        set a := p.attempts.val[i]'(by rw [p.attempts.property]; exact hi) with ha
        have hidEq : a.id = test.id := answers_id htest
        refine (lookupMatched_iff octInst self route msg r _ at_).mp
          { qr := hqr, opcode := by rw [← hov, ho]; rfl
            row := ⟨sl, p, (rowAnswered_iff ..).mp
              { slot_eq := slot, row := by rw [hp]; exact List.getElem?_eq_getElem _
                live := hans.live, fits := hans.fits
                attempt := ⟨i, a, (attemptAnswered_iff ..).mp
                  { lt := hic, at_i := List.getElem?_eq_getElem _
                    id_eq := by rw [hidEq, testId, ← hv, hidv], answers := ?_ }⟩ }⟩ }
        obtain ⟨troute, tid, tsize⟩ := test
        simp only at testRoute testSize hidEq
        have e3 : tsize = Slice.len bytes := testSize.trans hsz.symm
        rw [testRoute, ← hidEq, e3] at htest
        exact htest

/-- The UDP transmission a reply from `rRemote` to `rLocal` answers (the part
of `reply_lookup_udp_rfc` after the row): at position `i` of the row `p`,
sent from `qLocal` to `qRemote`, and every query it sent for the row's
question matches the reply (`Dns.ResolverResponseMatches`,
`Dns.ResponseMatches`). -/
@[mk_iff udpSentMatched_iff]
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

/-- The lookup in slot `slot`, row `p`, a UDP reply matched at position `at_`
(`reply_lookup_udp_rfc`), with the transmission it answers. -/
@[mk_iff udpRowMatched_iff]
structure UdpRowMatched (s0 : Dns L S A C Q P X) (r : Dns.Message) (rLocal rRemote : Endpoint)
    (at_ slot : Std.Usize) (p : Pending S A) : Prop where
  slot_eq : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) s0.lookups at_ = ok slot
  row : s0.lookups.rows.val[slot.val]? = some p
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

/-- RFC 1035 7.3 and RFC 5452 9.1 over UDP. `reply::Dns::reply_lookup` takes
no lookup for a message with QR clear ("Discard datagrams which are queries
when responses are expected"). A one-question reply it matches to a lookup
answers one of that lookup's UDP transmissions, and with the query `q` that
transmission sent (QR clear, its ID, the lookup's question `qq`) it meets
`Dns.ResolverResponseMatches` (source against the query's destination,
destination against the query's source, ID, QR, question) and
`Dns.ResponseMatches`. -/
theorem reply_lookup_udp_rfc
    (octInst : message.Octets B) (self : Dns L S A C Q P X) (rLocal rRemote : Endpoint)
    (msg : message.Message B R) (bytes : Slice Std.U8) (r : Dns.Message) (rq : Dns.Question)
    (hoct : octInst.octets msg.octets = ok bytes)
    (hlen : 12 ≤ bytes.length)
    (hdec : r.header = Dns.decodeHeader (wire(bytes.val)))
    (hqd1 : Dns.be16 (wire(bytes.val)) 4 = 1)
    (hAtEnd : msg.question_at.val + (Dns.Name.flat rq.qname).length + 4 = msg.question_end.val)
    (hEndLen : msg.question_end.val ≤ bytes.length)
    (hValidR : Dns.Name.Valid rq.qname)
    (hRName : wire((bytes.val.drop msg.question_at.val).take (Dns.Name.flat rq.qname).length) =
      Dns.Name.flat rq.qname)
    (hRType : Dns.be16 (wire(bytes.val)) (msg.question_end.val - 4) = rq.qtype.val)
    (hRClass : Dns.be16 (wire(bytes.val)) (msg.question_end.val - 2) = rq.qclass.val)
    (hrQ : r.question = [rq]) :
    (r.header.qr = false →
      reply.Dns.reply_lookup octInst self (.Udp rLocal rRemote) msg = ok self.lookups.count) ∧
    ∀ at_, reply.Dns.reply_lookup octInst self (.Udp rLocal rRemote) msg = ok at_ →
      at_.val < self.lookups.count.val →
      ∃ slot p, slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) self.lookups at_ = ok slot ∧
        self.lookups.rows.val[slot.val]? = some p ∧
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
            Dns.ResponseMatches q r := by
  obtain ⟨hq0, -, hmatch⟩ := reply_lookup_rfc octInst self (.Udp rLocal rRemote) msg bytes r
    hoct hlen hdec
  refine ⟨hq0, fun at_ h hat => ?_⟩
  have hm := (lookupMatched_iff ..).mpr (hmatch at_ h hat)
  obtain ⟨slot, p, hrow0⟩ := hm.row
  have hra := (rowAnswered_iff ..).mpr hrow0
  obtain ⟨i, a, hat0⟩ := hra.attempt
  have haa := (attemptAnswered_iff ..).mpr hat0
  have hqr := hm.qr
  have hfits := hra.fits
  have hid := haa.id_eq
  have htest := haa.answers
  beta_reduce at htest
  refine ⟨slot, p, (udpRowMatched_iff ..).mp
    { slot_eq := hra.slot_eq, row := hra.row, sent := ?_ }⟩
  cases hroute : a.route with
  | Tcp key =>
    exfalso
    obtain ⟨b, hbt, run⟩ : ∃ b, b = true ∧ DnsEffect.Reply.AnswersTestRun _ _ b :=
      ⟨_, rfl, (DnsEffect.Reply.answers_test_effect _ _ true).mp htest⟩
    cases run with
    | other_id _ => cases hbt
    | other_route _ _ => cases hbt
    | matched _ same =>
      rw [DnsEffect.Lib.route_same_eq] at same
      simp [DnsEffect.Lib.routeSame, DnsEffect.Lib.routeIsTcp, hroute] at same
  | Udp qLocal qRemote =>
    have hLit : ({ a with route := .Udp qLocal qRemote } : Attempt) = a := by rw [← hroute]
    refine (udpSentMatched_iff ..).mp (.intro (i := i) (a := a) (qLocal := qLocal) (qRemote := qRemote)
      (lt := haa.lt) (at_i := haa.at_i) (route := hroute) (answers_q := ?_))
    intro q qq hqqr hqid hqQ hValidQ hNmLen hQName hQType hQClass
    obtain ⟨b1, hb1, hb1_iff⟩ := DnsEngineReply.answers_udp_rfc qLocal qRemote rLocal rRemote
      a.id a.id a.opt a.sent (Slice.len bytes)
    rw [hLit, htest, ok.injEq] at hb1
    subst hb1
    obtain ⟨-, hl, hr, -⟩ := hb1_iff.mp rfl
    obtain ⟨b2, hb2, -, hb2_pw⟩ := DnsEngineReply.question_fits_one_rfc octInst msg
      (.Udp rLocal rRemote) p bytes qq rq hoct hlen hqd1 hAtEnd hEndLen hValidQ hValidR hNmLen
      hQName hRName hRType hRClass hQType hQClass
    rw [hfits, ok.injEq] at hb2
    subst hb2
    have hpw := hb2_pw.mp rfl
    have hIdEq : r.header.id = q.header.id := Fin.ext (by
      change r.header.id.val = q.header.id.val
      rw [hqid]; exact hid.symm)
    have hrAddr : (epOf(rRemote)).addr = (epOf(qRemote)).addr := congrArg Dns.Endpoint.addr hr.symm
    have hlAddr : (epOf(rLocal)).addr = (epOf(qLocal)).addr := congrArg Dns.Endpoint.addr hl.symm
    have hlPort : (epOf(rLocal)).port = (epOf(qLocal)).port := congrArg Dns.Endpoint.port hl.symm
    have hqs : Dns.Pairwise₂ Dns.QuestionMatches q.question r.question := by
      rw [hqQ, hrQ]; exact hpw
    exact ⟨DnsReplyFields.resolverResponseMatches_iff.mpr
      { query_qr := hqqr, reply_qr := hqr, src_addr := hrAddr, dst_addr := hlAddr, dst_port := hlPort
        id_eq := hIdEq, questions := hqs },
      ⟨hqr, hIdEq, fun _ => hqs⟩⟩

end DnsEngineReplyLookup
