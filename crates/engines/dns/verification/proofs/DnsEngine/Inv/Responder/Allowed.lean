import DnsEngine.Inv.Responder.Run

/-! # What a reply may say

A server speaks for the zones that it holds, and says what the query asks for. `OnlyTells` says so of each section of a reply:

* the answer has RRs for the name asked for, and for the names that the CNAMEs of the answer lead to (`InAnswer`);
* the authority section has the SOA of a negative answer or the NS records of a referral (`InAuthority`);
* the additional section has addresses of the hosts that the records before them name (`InAdditional`), and at most one OPT record, with no
  option but the one that says that a name is blocked.

`Allowed` puts this beside the rules of the RFCs for a reply (`Dns.Run.ResponderFullOk`) and for how it is cut to the size that the transport
takes (`Dns.Truncation`). Those rules alone do not say how long the reply was before the cut. A server could cut every reply and claim that the
whole one held more than the query asks for. That no RR comes twice is one of those rules (`Dns.ResponseRRSetRules`).

One choice is left to the server. QTYPE ANY over UDP may be answered with one RRset or with all of them (RFC 8482, section 4.1). -/

namespace DnsResponderRun

/-- A zone that a server holds: its origin and its cuts, its class and its RRs. -/
abbrev HeldZone := Dns.Zone × Fin (2 ^ 16) × List Dns.RR

/-- The zone `z` answers the question `qn` of `q` for the name `n`: the one that has `n` in it, but the zone above for the DS records of a zone
that starts at `n` (RFC 4035, section 3.1.4.1). -/
structure SpeaksFor (zones : List HeldZone) (q : Dns.Message) (qn : Dns.Question) (z : HeldZone) (n : Dns.Name) : Prop where
  isZone : z ∈ zones
  rclass : z.2.1 = qn.qclass
  here : (z.1.Contains n ∧ ¬ (Dns.Run.ParentDsAt zones q z ∧ Dns.Name.Equiv n z.1.origin)) ∨
    (qn.qtype.val = 43 ∧ ∃ cut ∈ z.1.cuts, Dns.Name.Equiv n cut)

/-- The query asks for RRs of the TYPE of `x`, or `x` is a CNAME, which leads to them. -/
def Wanted (qn : Dns.Question) (x : Dns.RR) : Prop :=
  Dns.QuestionSelectsType qn.qtype.val x.type.val ∨ x.type.val = Dns.RRType.cname

/-- The RR `x` answers for the name `n` from the zone `z`. -/
inductive InAnswer (qn : Dns.Question) (z : HeldZone) (n : Dns.Name) (x : Dns.RR) : Prop
  | own (mem : x ∈ z.2.2) (owner : Dns.Name.Equiv x.name n) (wanted : Wanted qn x)
  /-- An RR of the wildcard that covers `n`: "set the owner of the RR to be QNAME" (RFC 1034, section 4.3.2, step 3c). -/
  | wildcard {source : Dns.RR} {star : Dns.Name} (mem : source ∈ z.2.2) (covers : Dns.WildcardSource z.1 z.2.1 z.2.2 n star)
      (atStar : Dns.Name.Equiv source.name star) (owner : Dns.Name.Equiv x.name n) (copy : x = { source with «name» := x.name })
      (wanted : Wanted qn x)
  /-- A DNAME that `n` is below (RFC 6672, section 3.2, step 3c). -/
  | dname (mem : x ∈ z.2.2) (type : x.type.val = 39) (below : Dns.Name.AtOrBelow n x.name) (other : ¬ Dns.Name.Equiv n x.name)
  /-- The CNAME that such a DNAME gives `n`: "A CNAME RR with Time to Live (TTL) equal to the corresponding DNAME RR is synthesized" (RFC 6672,
  section 3.1). -/
  | synthesized {dname : Dns.RR} (mem : dname ∈ z.2.2) (made : Dns.CnameSynthesizable dname x) (owner : Dns.Name.Equiv x.name n)
      (ttlRaw : x.ttlRaw = dname.ttlRaw)

/-- The RR `x` says that there is no answer for the name `n`, or where to ask for it. -/
inductive InAuthority (zones : List HeldZone) (q : Dns.Message) (qn : Dns.Question) (n : Dns.Name) (x : Dns.RR) : Prop
  /-- The SOA of the zone that `n` is in. "The TTL of this record is set from the minimum of the MINIMUM field of the SOA record and the TTL of
  the SOA itself" (RFC 2308, section 3). -/
  | negative {z : HeldZone} {soa : Dns.RR} {primary mailbox : Dns.Name} {serial refresh retry expire minimum : Fin (2 ^ 32)}
      (speaks : SpeaksFor zones q qn z n) (mem : soa ∈ z.2.2) (type : soa.type.val = Dns.RRType.soa)
      (rdata : soa.rdata = .soa primary mailbox serial refresh retry expire minimum)
      (ttl : x.ttlRaw.val = min soa.ttl (Dns.ttlClamp minimum.val)) (copy : x = { soa with ttlRaw := x.ttlRaw })
  /-- An NS record of the cut that `n` is at or below (RFC 1034, section 4.3.2, step 3b). -/
  | referral {z : HeldZone} {cut : Dns.Name} (isZone : z ∈ zones) (rclass : z.2.1 = qn.qclass) (mem : x ∈ z.2.2)
      (type : x.type.val = Dns.RRType.ns) (isCut : cut ∈ z.1.cuts) (owner : Dns.Name.Equiv x.name cut) (below : Dns.Name.AtOrBelow n cut)

/-- The RR `x` is an address of a host that one of `records` names (`Dns.additionalTarget`). -/
def InAdditional (held records : List Dns.RR) (x : Dns.RR) : Prop :=
  x ∈ held ∧ ∃ r ∈ records, ∃ host six, Dns.additionalTarget r = some (host, six) ∧ Dns.Name.Equiv x.name host ∧ x.rclass = r.rclass ∧
    (x.type.val = Dns.RRType.a ∨ six = true ∧ x.type.val = Dns.RRType.aaaa)

/-- The option that says that a name is blocked: Extended DNS Error (15) with the INFO-CODE 15 and no text (RFC 8914, sections 2 and 4.16). -/
def blockedOption : Dns.EdnsOption := ⟨15, [0, 15]⟩

/-- The reply `full` says nothing but what the server `p` holds for the query `q`, and at most that the name is blocked. -/
structure OnlyTells (p : Dns.Run.Responder) (q full : Dns.Message) : Prop where
  answer : ∀ x ∈ full.answer, ∃ qn ∈ q.question, x.rclass = qn.qclass ∧ ∃ n, Dns.AnswerName qn full.answer qn.qclass n ∧
    ∃ z, SpeaksFor p.zones q qn z n ∧ InAnswer qn z n x
  authority : ∀ x ∈ full.authority, ∃ qn ∈ q.question, x.rclass = qn.qclass ∧ ∃ n, Dns.AnswerName qn full.answer qn.qclass n ∧
    InAuthority p.zones q qn n x
  additional : ∀ x ∈ full.additionalRRs, InAdditional p.held (full.answer ++ full.authority) x
  options : ∀ opt, .opt opt ∈ full.additional → opt.options.Sublist [blockedOption]
  /-- "When an OPT RR is included within any DNS message, it MUST be the only OPT RR in that message" (RFC 6891, section 6.1.1). -/
  one : Dns.optCount full.additional ≤ 1

/-- The server `p` may answer the query `q` with `octets`: they are the message `reply`, which is `full` or what is left of it when it does not
fit. -/
structure Allowed (p : Dns.Run.Responder) (on : Dns.Transport) (q full reply : Dns.Message) (octets : Dns.Bytes) : Prop where
  rules : Dns.Run.ResponderFullOk p q full on
  tells : OnlyTells p q full
  cut : ∃ whole, Dns.Truncation (Dns.Run.responderLimit p on q) q full whole reply octets
  /-- A reply that fits is not cut. -/
  uncut : (Dns.Encode.message full).length ≤ Dns.Run.responderLimit p on q → reply = full

end DnsResponderRun
