import DnsTrace.Relation

/-!
# Which clause a rejected DNS exchange breaks

A rejection proves the negation of a relation of `DnsTrace.Relation`. To
classify it, these functions list the clauses of the relation that fail,
each computed by deciding the spec's own proposition for that clause. They
are reports only: the verdicts are the theorems about the relations.
-/

namespace DnsTrace
open Dns

/-- The clauses of `SenderRules`, in the order the spec states them. -/
inductive SenderClause where
  /-- RFC 1035 4.1.1: Z zero. -/
  | z
  /-- RFC 1035 4.1.1, RFC 6891 9: a defined RCODE. -/
  | rcode
  /-- RFC 2181 8: TTL sign bit zero. -/
  | ttl
  /-- RFC 1035 3.2.3: no QTYPE-only TYPE in an RR. -/
  | queryOnlyType
  /-- RFC 2782: SRV has one target. -/
  | srv
  /-- RFC 1035 3.2.5, RFC 6891 6.1.1: CLASS 255 only on TSIG or SIG(0). -/
  | anyClassAdditional
  /-- RFC 1035 3.2.5: no CLASS 255 in answer or authority. -/
  | anyClassAnswer
  /-- RFC 6891 6.1.4, 9: OPT Z zero, option 65535 unused. -/
  | optZ
  /-- RFC 6891 6.1.1: TSIG or SIG(0) last. -/
  | tsigLast
  /-- RFC 9619 4: at most one question in a standard query. -/
  | oneQuestion
deriving DecidableEq, Repr

/-- Each clause of `SenderRules` with whether it holds. -/
def senderChecks (m : Message) : List (SenderClause × Bool) :=
    [(.z, decide (m.header.z.val = 0)),
     (.rcode, decide (m.rcode ≤ Rcode.baseLimit m.header.qr ∨
        (m.rcode = Rcode.badVers ∧ m.opt?.isSome))),
     (.ttl, decide (∀ r ∈ m.records, r.ttlRaw.val < 2 ^ 31)),
     (.queryOnlyType, decide (∀ r ∈ m.records, RRType.isQueryOnly r.type.val = false)),
     (.srv, decide (∀ r ∈ m.records, r.type.val = 33 → srvShape r.rdata = true)),
     (.anyClassAdditional, decide (∀ r ∈ m.additional, anyClassOk r = true)),
     (.anyClassAnswer, decide (∀ r ∈ m.answer ++ m.authority, r.rclass.val ≠ RRClass.any)),
     (.optZ, decide (∀ o, m.opt? = some o → o.z.val = 0 ∧
        ∀ op ∈ o.options, op.code.val ≠ 65535)),
     (.tsigLast, lastOnly isTsigOrSig0 m.additional),
     (.oneQuestion, decide (m.header.opcode.val = 0 → m.question.length ≤ 1))]

def senderFailures (m : Message) : List SenderClause :=
  (senderChecks m).filterMap fun (c, ok) => if ok then none else some c

/-- The clauses of the exchange relations. -/
inductive Clause where
  | queryDecode (e : DecodeError)
  /-- `Encodes`: literal name spelling of the query. -/
  | querySpelling
  | querySender (c : SenderClause)
  /-- `QuerySenderRules`: QR clear. -/
  | queryQr
  /-- `QuerySenderRules`: a defined OPCODE. -/
  | queryOpcode
  /-- `QuerySenderRules`: EDNS version 0. -/
  | queryVersion
  | replyDecode (e : DecodeError)
  /-- `Encodes`: literal name spelling of the reply. -/
  | replySpelling
  | replySender (c : SenderClause)
  /-- `ResponseTo`: QR, ID, OPCODE and RD (RFC 1035 4.1.1). -/
  | replyQr
  | replyId
  | replyOpcode
  | replyRd
  /-- `ResponseTo`: no OPT in the query, none in the reply (RFC 6891 7). -/
  | replyOptWithout
  /-- `ResponseTo`: OPT in the query, version-0 OPT in the reply (6.1.1). -/
  | replyOptMissing
  /-- `ResponseTo`: the question section (RFC 6891 7, RFC 9619 4). -/
  | replyQuestions
  /-- `ResponseTo`: BADVERS exactly for an unsupported version (6.1.3). -/
  | replyVersionRcode
  /-- `ResponseRRSetRules`: one TTL per RRSet (RFC 2181 5.2). -/
  | rrsetTtl
  /-- `ResponseRRSetRules`: no duplicate RR (RFC 2181 5). -/
  | rrsetDuplicate
  /-- `ResponseRRSetRules`: an RRSet in one section only (RFC 2181 5.5). -/
  | rrsetRepeated
  /-- `ResponseRRSetRules`: no SOA in additional (RFC 2181 7.1). -/
  | soaInAdditional
  /-- `UdpResponseFits` (RFC 1035 4.2.1, RFC 6891 6.2.3-6.2.5). -/
  | udpTooLong
  /-- TCP: octets after the last complete frame. -/
  | tcpIncomplete
  /-- TCP: a query reuses an ID still in flight (RFC 7766 6.2.1). -/
  | tcpIdInFlight
  /-- UDP: the reply does not match the query by ID and question (RFC 7766 7). -/
  | replyNotMatching
  /-- UDP: the reply carries no question (engine `Matches`, RFC 5452 9.1). -/
  | replyNoQuestion
  /-- UDP: the reply is not addressed back along the query's path (RFC 2181 4). -/
  | replyAddressing
  /-- TCP: a reply matching no query in flight (RFC 7766 7). -/
  | tcpUnmatched
deriving DecidableEq, Repr

def queryFailures (qb : Bytes) : List Clause :=
  match decode qb with
  | .error e => [.queryDecode e]
  | .ok q =>
    (if q.literalSpelling qb then [] else [.querySpelling]) ++
    (senderFailures q).map .querySender ++
    (if q.header.qr = false then [] else [.queryQr]) ++
    (if q.header.opcode.val ≤ Opcode.status then [] else [.queryOpcode]) ++
    (if decide (∀ o, q.opt? = some o → o.version.val = 0) then [] else [.queryVersion])

/-- The failing clauses of `ResponseTo q r` and of the reply's encoding. -/
def responseFailures (q r : Message) (rb : Bytes) : List Clause :=
  (if r.literalSpelling rb then [] else [.replySpelling]) ++
  (senderFailures r).map .replySender ++
  (if r.header.qr = true then [] else [.replyQr]) ++
  (if r.header.id = q.header.id then [] else [.replyId]) ++
  (if r.header.opcode = q.header.opcode then [] else [.replyOpcode]) ++
  (if r.header.rd = q.header.rd then [] else [.replyRd]) ++
  (if decide (q.opt? = none → r.opt? = none) then [] else [.replyOptWithout]) ++
  (match q.opt? with
    | none => []
    | some o =>
      (if decide (∃ o', r.opt? = some o' ∧ o'.version.val = 0) then [] else [.replyOptMissing]) ++
      (if decide (ResponseQuestions q.header.opcode r.rcode q.question r.question) then []
        else [.replyQuestions]) ++
      (if decide (if StandardQuestionOverflow q then r.rcode = Rcode.formErr
          else (o.version.val ≠ 0 ↔ r.rcode = Rcode.badVers)) then [] else [.replyVersionRcode])) ++
  (if decide (∀ a ∈ r.records, ∀ b ∈ r.records, SameRRSet a b → a.ttlRaw = b.ttlRaw) then []
    else [.rrsetTtl]) ++
  (if decide (r.records.Pairwise (fun a b => ¬ SameRR a b)) then [] else [.rrsetDuplicate]) ++
  (if decide ((∀ a ∈ r.answer, ∀ b ∈ r.authority ++ r.additionalRRs, ¬ SameRRSet a b) ∧
      (∀ a ∈ r.authority, ∀ b ∈ r.additionalRRs, ¬ SameRRSet a b)) then []
    else [.rrsetRepeated]) ++
  (if decide (∀ x ∈ r.additionalRRs, x.type.val ≠ RRType.soa) then [] else [.soaInAdditional])

def udpAnswerFailures (qb rb : Bytes) : List Clause :=
  match decode qb, decode rb with
  | .error e, _ => [.queryDecode e]
  | _, .error e => [.replyDecode e]
  | .ok q, .ok r =>
    responseFailures q r rb ++
      (if rb.length ≤ udpResponseLimit q then [] else [.udpTooLong])

def udpMatchFailures (qb rb : Bytes) (qSrc qDst rSrc rDst : Endpoint) : List Clause :=
  match decode qb, decode rb with
  | .error e, _ => [.queryDecode e]
  | _, .error e => [.replyDecode e]
  | .ok q, .ok r =>
    (if decide (ResponseMatches q r) then [] else [.replyNotMatching]) ++
    (if r.question = [] then [.replyNoQuestion] else []) ++
    (if decide (ReplyAddressed qSrc qDst rSrc rDst) then [] else [.replyAddressing])

/-- The client's side of a TCP connection, message by message: the index of
each failing message and its clauses. Replies move the in-flight list as
`check` would with the first match. -/
def clientFailures : List Message → List TcpMsg → Nat → List (Nat × Clause)
  | _, [], _ => []
  | inflight, .query b :: rest, i =>
    match decode b with
    | .error e => [(i, .queryDecode e)]
    | .ok q =>
      (queryFailures b).map (i, ·) ++
        (if decide (MayIssueOnConnection inflight q) then [] else [(i, .tcpIdInFlight)]) ++
        clientFailures (inflight ++ [q]) rest (i + 1)
  | inflight, .reply b :: rest, i =>
    match decode b with
    | .error _ => clientFailures inflight rest (i + 1)
    | .ok r =>
      match inflight.find? (fun q => decide (ResponseMatches q r)) with
      | some q => clientFailures (inflight.erase q) rest (i + 1)
      | none => clientFailures inflight rest (i + 1)

/-- The server's side, message by message. -/
def serverFailures : List Message → List TcpMsg → Nat → List (Nat × Clause)
  | _, [], _ => []
  | inflight, .query b :: rest, i =>
    match decode b with
    | .ok q => serverFailures (inflight ++ [q]) rest (i + 1)
    | .error _ => serverFailures inflight rest (i + 1)
  | inflight, .reply b :: rest, i =>
    match decode b with
    | .error e => [(i, .replyDecode e)]
    | .ok r =>
      match inflight.find? (fun q => decide (ResponseMatches q r)) with
      | none => [(i, .tcpUnmatched)]
      | some q => (responseFailures q r b).map (i, ·) ++ serverFailures (inflight.erase q) rest (i + 1)

def tcpClientFailures (chunks : List (Dir × Bytes)) : List (Nat × Clause) :=
  (if (messagesOf [] [] chunks).2.1 = [] then [] else [((messagesOf [] [] chunks).1.length, .tcpIncomplete)]) ++
    clientFailures [] (messagesOf [] [] chunks).1 0

def tcpServerFailures (chunks : List (Dir × Bytes)) : List (Nat × Clause) :=
  (if (messagesOf [] [] chunks).2.2 = [] then [] else [((messagesOf [] [] chunks).1.length, .tcpIncomplete)]) ++
    serverFailures [] (messagesOf [] [] chunks).1 0

/-- The clause report of `SenderRules` is exact: no clause is listed exactly
when the spec's `SenderRules` holds. So a message whose only listed clause
is `z` meets every other clause of `SenderRules`. -/
theorem senderFailures_nil_iff (m : Message) : senderFailures m = [] ↔ SenderRules m := by
  have hnil : senderFailures m = [] ↔ ∀ c ∈ senderChecks m, c.2 = true := by
    unfold senderFailures
    rw [List.filterMap_eq_nil_iff]
    constructor
    · intro h c hc
      have := h c hc
      cases hb : c.2 <;> simp_all
    · intro h c hc
      simp [h c hc]
  rw [hnil, senderRules_iff]
  unfold senderChecks SenderClauses
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
    decide_eq_true_eq]

/-! ## The AD and CD bits

RFC 1035 4.1.1 calls the three header bits after RA "Z" and requires them
zero; the spec decodes them as `Header.z` and `SenderRules` requires
`z = 0`. RFC 2535 6.1 assigned two of them, AD (bit 10) and CD (bit 11),
and RFC 4035 3.1.6, 3.2.2, 3.2.3 and RFC 6840 5.7, 5.9 define when they
are set; only bit 9 is still Z (RFC 6895 2). Clearing octet 3's bits
0x20 (AD) and 0x10 (CD) in a capture and checking the result with the
unchanged relations shows what the capture's verdict would be if
`SenderRules` constrained only bit 9. -/

/-- The message with AD and CD cleared (octet 3, bits 0x20 and 0x10). -/
def clearAdCd (b : Bytes) : Bytes := b.set 3 ((b.getD 3 0) &&& 0xCF)

end DnsTrace
