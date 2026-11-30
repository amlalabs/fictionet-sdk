import Dns.Spec.Encode
import Dns.Spec.Mathlib
import Dns.Spec.Run

section

/-!
# The DNS rules can all be met at once, by a run that does the work

A small DNS world: an authoritative server for `ex.` (with a second server
for the zone, which is down), a caching stub resolver that asks it over UDP
and TCP, and a middlebox between them that passes DNS untouched. The run:

1. `www.ex. A` over UDP with EDNS: answered with the address, cached.
2. `nx.ex. A` over UDP: NXDOMAIN with the negative SOA (TTL min(3600,
   300)), cached as a name error.
3. A query with two OPT records: answered FORMERR with OPT (RFC 6891 6.1.1).
4. A query with EDNS VERSION 1: answered BADVERS (RFC 6891 6.1.3).
5. `big.ex. TXT` over UDP without EDNS: the answer does not fit in 512
   octets, so the reply is the header and question with TC set (RFC 2181 9);
   the resolver ignores it and asks again over TCP.
6. On one TCP connection, the `big.ex. TXT` query and a `www.ex. A` query
   pipelined (RFC 7766 6.2.1.1); the server answers the second first and
   the resolver matches both (RFC 7766 7).
7. A STATUS query: answered NOTIMP (RFC 1035 4.1.1).
8. `www.ex. A` to the second server, which never answers: the resolver
   retransmits up to its limit, gives up and returns a soft error (RFC 1123
   6.1.3.3), and records the server as dead (RFC 2308 7.2).
9. From its caches the resolver answers `www.ex. A` and, under the NXDOMAIN
   cut, `a.nx.ex. A` (RFC 2308 6, RFC 8020 2).

`satisfiable` proves every mandatory rule of `DnsProtoSpec`, `DnsResolver`
and `DnsRun` of this world at once. `DnsDoNothing` proves the endpoints that
do nothing break them.
-/

namespace Dns.Satisfiable

open Dns.Encode Dns.Run Dns.Resolver
/-! ## The world -/

/-- A name from its labels' text. -/
@[simp] def nm (s : List String) : Name := s.map asciiLabel

@[simp] def exN : Name := nm ["ex"]
@[simp] def wwwN : Name := nm ["www", "ex"]
@[simp] def nsN : Name := nm ["ns", "ex"]
@[simp] def ns2N : Name := nm ["ns2", "ex"]
@[simp] def hostmasterN : Name := nm ["h", "ex"]
@[simp] def nxN : Name := nm ["nx", "ex"]
@[simp] def subN : Name := nm ["a", "nx", "ex"]
@[simp] def bigN : Name := nm ["big", "ex"]

/-- The zone `ex.`, with no delegations. -/
@[simp] def zone : Zone := ⟨exN, []⟩

@[simp] def soaRR : RR := ⟨exN, 6, 1, 3600, .soa nsN hostmasterN 1 3600 600 86400 300⟩
@[simp] def ns1RR : RR := ⟨exN, 2, 1, 3600, .ns nsN⟩
@[simp] def ns2RR : RR := ⟨exN, 2, 1, 3600, .ns ns2N⟩
@[simp] def nsA : RR := ⟨nsN, 1, 1, 3600, .a 0xC0000201⟩
@[simp] def ns2A : RR := ⟨ns2N, 1, 1, 3600, .a 0xC0000202⟩
@[simp] def wwwA : RR := ⟨wwwN, 1, 1, 300, .a 0xC0000250⟩
/-- Two 255-octet strings: an answer too large for a 512-octet reply. -/
@[simp] def bigTxt : RR := ⟨bigN, 16, 1, 300, .txt [List.replicate 255 97, List.replicate 255 98]⟩

/-- The zone data the server is configured with. -/
@[simp] def configured : List RR := [soaRR, ns1RR, ns2RR, nsA, ns2A, wwwA, bigTxt]

/-- The negative SOA as sent: TTL min(3600, MINIMUM 300) (RFC 2308 3). -/
@[simp] def soaSent : RR := { soaRR with ttlRaw := 300 }

/-- The endpoints. -/
@[simp] def server : Endpoint := ⟨[192, 0, 2, 1], 53⟩
@[simp] def server2 : Endpoint := ⟨[192, 0, 2, 2], 53⟩
@[simp] def client (port : Fin (2 ^ 16)) : Endpoint := ⟨[192, 0, 2, 9], port⟩
@[simp] def other : Endpoint := ⟨[192, 0, 2, 10], 50000⟩

/-- A header: ID, QR, OPCODE, AA, TC, RCODE (RD and RA clear, Z, AD, CD zero). -/
@[simp] def hdr (id : Fin (2 ^ 16)) (qr : Bool) (opcode : Fin 16) (aa tc : Bool) (rcode : Fin 16) :
    Header :=
  ⟨id, qr, opcode, aa, tc, false, false, 0, rcode⟩

/-- EDNS version 0 with a payload size. -/
@[simp] def edns (size : Fin (2 ^ 16)) : AdditionalRecord := .opt ⟨size, 0, 0, false, 0, []⟩

@[simp] def wwwQ : Question := ⟨wwwN, 1, 1⟩
@[simp] def nxQ : Question := ⟨nxN, 1, 1⟩
@[simp] def bigQ : Question := ⟨bigN, 16, 1⟩
@[simp] def subQ : Question := ⟨subN, 1, 1⟩

/-! ### Messages -/

@[simp] def q1 : Message := ⟨hdr 1 false 0 false false 0, [wwwQ], [], [], [edns 1232]⟩
@[simp] def r1 : Message := ⟨hdr 1 true 0 true false 0, [wwwQ], [wwwA], [], [edns 1232]⟩

@[simp] def q2 : Message := ⟨hdr 2 false 0 false false 0, [nxQ], [], [], []⟩
@[simp] def r2 : Message := ⟨hdr 2 true 0 true false 3, [nxQ], [], [soaSent], []⟩

/-- Two OPT records: does not decode (RFC 6891 6.1.1). -/
@[simp] def q3 : Message := ⟨hdr 3 false 0 false false 0, [wwwQ], [], [], [edns 1232, edns 512]⟩
@[simp] def r3 : Message := ⟨hdr 3 true 0 false false 1, [wwwQ], [], [], [edns 1232]⟩

/-- EDNS VERSION 1. -/
@[simp] def q4 : Message :=
  ⟨hdr 4 false 0 false false 0, [wwwQ], [], [], [.opt ⟨1232, 0, 1, false, 0, []⟩]⟩
/-- BADVERS (16): extended RCODE 1, header RCODE 0. -/
@[simp] def r4 : Message :=
  ⟨hdr 4 true 0 false false 0, [wwwQ], [], [], [.opt ⟨1232, 1, 0, false, 0, []⟩]⟩

@[simp] def q5 : Message := ⟨hdr 5 false 0 false false 0, [bigQ], [], [], []⟩
@[simp] def full5 : Message := ⟨hdr 5 true 0 true false 0, [bigQ], [bigTxt], [], []⟩
@[simp] def r5 : Message := ⟨hdr 5 true 0 true true 0, [bigQ], [], [], []⟩

@[simp] def q6 : Message := ⟨hdr 6 false 0 false false 0, [bigQ], [], [], []⟩
@[simp] def r6 : Message := ⟨hdr 6 true 0 true false 0, [bigQ], [bigTxt], [], []⟩

@[simp] def q7 : Message := ⟨hdr 7 false 0 false false 0, [wwwQ], [], [], []⟩
@[simp] def r7 : Message := ⟨hdr 7 true 0 true false 0, [wwwQ], [wwwA], [], []⟩

/-- A STATUS query (OPCODE 2). -/
@[simp] def q8 : Message := ⟨hdr 8 false 2 false false 0, [wwwQ], [], [], []⟩
@[simp] def r8 : Message := ⟨hdr 8 true 2 false false 4, [wwwQ], [], [], []⟩

/-- The query to the second server, which never answers. -/
@[simp] def q9 : Message := ⟨hdr 9 false 0 false false 0, [wwwQ], [], [], []⟩

/-- Served from the resolver's caches at time 1100. -/
@[simp] def wwwCached : RR := { wwwA with ttlRaw := 200 }
@[simp] def q10 : Message := ⟨hdr 10 false 0 false false 0, [wwwQ], [], [], []⟩
@[simp] def r10 : Message := ⟨hdr 10 true 0 false false 0, [wwwQ], [wwwCached], [], []⟩
@[simp] def soaCached : RR := { soaSent with ttlRaw := 210 }
@[simp] def q11 : Message := ⟨hdr 11 false 0 false false 0, [subQ], [], [], []⟩
@[simp] def r11 : Message := ⟨hdr 11 true 0 false false 3, [subQ], [], [soaCached], []⟩

/-! ### Octets -/

def b (m : Message) : Bytes := Encode.message m

/-- The resolver: lenient receiver profile, 128 units of work and 3 retries
per request, its servers not configured as authoritative sources, no learned
payload size, and it caches. -/
def limits : RequestLimits := ⟨128, 3, by decide, by decide⟩
/-- The resolver's cache entry for `www.ex. A`, from an authoritative answer
at time 1000 with TTL 300. -/
def e1 : CacheEntry := ⟨wwwA, .authAnswer, true, 1300⟩
/-- The name error for `nx.ex.` stored at time 1010 for the SOA's 300 s. -/
def n1 : NegativeEntry := ⟨nxN, 1, .nameError, soaSent, [], [], 1010, 1310⟩

/-! ## Facts about the run's octets -/

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

attribute [local simp] Message.records Message.additionalRRs Message.opt? Message.rcode isTsigOrSig0 Rcode.baseLimit RRType.isQueryOnly RRClass.any Rcode.formErr Rcode.badVers Rcode.noError Rcode.nxDomain Rcode.notImp StandardQuestionOverflow RRType.axfr Opt.dnssecOk RRType.a RRType.ns RRType.cname RRType.soa RRType.mx RRType.aaaa RRType.md RRType.mf RRType.mb RRType.mg RRType.mr RRType.any RRType.mailb RRType.maila Opcode.query

instance : DecidableRel Name.Equiv := fun a b =>
  inferInstanceAs (Decidable (Name.canon a = Name.canon b))

instance : DecidableRel SameOwnerType := fun a b => by
  unfold SameOwnerType; infer_instance

instance : DecidablePred Name.Valid := fun n => by
  unfold Name.Valid Label.Valid; infer_instance

instance : DecidableRel Name.AtOrBelow := fun n o => by
  unfold Name.AtOrBelow; infer_instance

instance (z : Zone) : DecidablePred z.Contains := fun n => by
  unfold Zone.Contains; infer_instance

instance (z : Zone) (cls : Fin (2 ^ 16)) (conf : List RR) : DecidablePred (z.NameExists cls conf) :=
  fun n => by unfold Zone.NameExists; infer_instance

instance : DecidableRel SameRRSet := fun a b => by
  unfold SameRRSet; infer_instance

instance : DecidableRel SameRR := fun a b => by
  unfold SameRR; infer_instance

/-! ## Reading a lookup's log -/

instance : DecidableRel QuestionMatches := fun a b =>
  inferInstanceAs (Decidable (Name.Equiv a.qname b.qname ∧ a.qtype = b.qtype ∧ a.qclass = b.qclass))

instance decPairwise₂ {α : Type} (R : α → α → Prop) [DecidableRel R] :
    (xs ys : List α) → Decidable (Pairwise₂ R xs ys)
  | [], [] => isTrue trivial
  | x :: xs, y :: ys =>
    have := decPairwise₂ R xs ys
    inferInstanceAs (Decidable (R x y ∧ Pairwise₂ R xs ys))
  | [], _ :: _ => isFalse id
  | _ :: _, [] => isFalse id

instance (qs qd rs rd : Endpoint) (q r : Message) :
    Decidable (ResolverResponseMatches qs qd rs rd q r) := by
  unfold ResolverResponseMatches; infer_instance

/-- The names the server holds: those of its zone, in class IN. -/
def held (n : Name) (c : Fin (2 ^ 16)) : Prop := zone.Contains n ∧ c = 1

/-! ## Provisioning -/

/-- All the zone's RRs in one message: each RR has a valid wire form. -/
@[simp] def zoneMessage : Message := ⟨hdr 0 true 0 true false 0, [], configured, [], []⟩

end Dns.Satisfiable

end
