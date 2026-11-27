import DnsRun
import DnsEncode
import DnsMathlib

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

/-! ## Deciding a decode -/

/-- Whether a decode produced exactly `t`. -/
def okIs {ε α : Type} [DecidableEq α] (d : Except ε α) (t : α) : Bool :=
  match d with
  | .ok m => decide (m = t)
  | .error _ => false

theorem of_okIs {ε α : Type} [DecidableEq α] {d : Except ε α} {t : α} (h : okIs d t = true) :
    d = .ok t := by
  unfold okIs at h
  split at h <;> simp_all

/-- Whether a decode failed. -/
def isError {ε α : Type} (d : Except ε α) : Bool :=
  match d with
  | .ok _ => false
  | .error _ => true

theorem of_isError {ε α : Type} {d : Except ε α} (h : isError d = true) : ∃ e, d = .error e := by
  unfold isError at h
  split at h
  · cases h
  · exact ⟨_, rfl⟩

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

/-- The TCP connection: both queries, framed and pipelined. -/
def stream : Bytes := tcpFrame (b q6) ++ tcpFrame (b q7)

/-! ### The run -/

/-- The authoritative server: decodes with the RFC 3597 4 recommended
profile, vouches for nothing (it validates nothing), may reply from any of
its addresses, and serves the authoritative zone `ex.` (`configured`). -/
def responder : Responder :=
  { opq := true
    authentic := fun _ => False
    permitted := fun _ => True
    addresses := [server.addr]
    zones := [(zone, 1, configured)]
    held := configured
    recursionAvailable := false }

def s1 : Served := ⟨.udp, client 40000, server, b q1, some (server, client 40000, b r1), false⟩
def s2 : Served := ⟨.udp, client 40001, server, b q2, some (server, client 40001, b r2), false⟩
def s3 : Served := ⟨.udp, other, server, b q3, some (server, other, b r3), false⟩
def s4 : Served := ⟨.udp, other, server, b q4, some (server, other, b r4), false⟩
def s5 : Served := ⟨.udp, client 40002, server, b q5, some (server, client 40002, b r5), false⟩
def s6 : Served := ⟨.tcp 1, client 40100, server, b q6, some (server, client 40100, b r6), false⟩
def s7 : Served := ⟨.tcp 1, client 40100, server, b q7, some (server, client 40100, b r7), false⟩
def s8 : Served := ⟨.udp, other, server, b q8, some (server, other, b r8), false⟩

def responderRun : ResponderRun := ⟨[s1, s2, s3, s4, s5, s6, s7, s8], [(1, stream)]⟩

/-- The resolver: lenient receiver profile, 128 units of work and 3 retries
per request, its servers not configured as authoritative sources, no learned
payload size, and it caches. -/
def limits : RequestLimits := ⟨128, 3, by decide, by decide⟩
def requestor : Requestor :=
  { opq := true, limits := limits, configured := false, learnedPayload := none, caching := true }

/-- The resolver's cache entry for `www.ex. A`, from an authoritative answer
at time 1000 with TTL 300. -/
def e1 : CacheEntry := ⟨wwwA, .authAnswer, true, 1300⟩
/-- The name error for `nx.ex.` stored at time 1010 for the SOA's 300 s. -/
def n1 : NegativeEntry := ⟨nxN, 1, .nameError, soaSent, [], [], 1010, 1310⟩

def l1 : Lookup :=
  ⟨wwwQ, [.sent 1000 .udp (client 40000) server (b q1),
      .received 1000 .udp server (client 40000) (b r1)],
    some 1, some (.data [wwwA]), 1000, ([], [e1]), ([], []), 0, [server, server2], none, 0, false⟩
def l2 : Lookup :=
  ⟨nxQ, [.sent 1010 .udp (client 40001) server (b q2),
      .received 1010 .udp server (client 40001) (b r2)],
    some 1, some .nameError, 1010, ([e1], [e1]), ([], [n1]), 0, [server, server2], none, 0, false⟩
def l3 : Lookup :=
  ⟨bigQ, [.sent 1020 .udp (client 40002) server (b q5),
      .received 1020 .udp server (client 40002) (b r5),
      .sent 1020 (.tcp 1) (client 40100) server (b q6),
      .received 1020 (.tcp 1) server (client 40100) (b r6)],
    some 3, some (.data [bigTxt]), 1020, ([e1], [e1]), ([n1], [n1]), 0, [server, server2], none, 0, false⟩
def l4 : Lookup :=
  ⟨wwwQ, [.sent 1020 (.tcp 1) (client 40100) server (b q7),
      .received 1020 (.tcp 1) server (client 40100) (b r7)],
    some 1, some (.data [wwwA]), 1020, ([e1], [e1]), ([n1], [n1]), 0, [server, server2], none, 0, false⟩
def l5 : Lookup :=
  ⟨wwwQ, [.sent 1000 .udp (client 40003) server2 (b q9),
      .sent 8500 .udp (client 40003) server2 (b q9),
      .sent 23500 .udp (client 40003) server2 (b q9),
      .sent 53500 .udp (client 40003) server2 (b q9)],
    none, some .temporaryFailure, 1030, ([e1], [e1]), ([n1], [n1]), 0, [server, server2], none, 0, false⟩

/-- The second server, deemed dead after 120 s without a reply (RFC 2308
7.2), held for five minutes against the query tuple. -/
def dead : FailureEntry := ⟨server2.addr, some wwwQ, 1030, 1330⟩

/-- The retransmission intervals: 7.5 s doubling to a 250 s cap. -/
def interval (k : Nat) : Nat := min (7500 * 2 ^ k) 250000

/-! ## Facts about the run's octets -/

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

attribute [local simp] Message.records Message.additionalRRs Message.opt? Message.rcode
  isTsigOrSig0 Rcode.baseLimit RRType.isQueryOnly RRClass.any Rcode.formErr Rcode.badVers
  Rcode.noError Rcode.nxDomain Rcode.notImp StandardQuestionOverflow RRType.axfr Opt.dnssecOk
  RRType.a RRType.ns RRType.cname RRType.soa RRType.mx RRType.aaaa RRType.md RRType.mf RRType.mb
  RRType.mg RRType.mr RRType.any RRType.mailb RRType.maila Opcode.query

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

/-- The TSIG/SIG(0)-last rule holds when no entry before the last is one. -/
theorem tail_of_dropLast {α : Type} (l : List α) (p : α → Bool)
    (h : ∀ x ∈ l.dropLast, p x = false) :
    ∀ pre x post, l = pre ++ x :: post → p x = true → post = [] := by
  intro pre x post hl hx
  cases post with
  | nil => rfl
  | cons y ys =>
    have : x ∈ l.dropLast := by
      rw [hl, List.dropLast_append_cons, List.dropLast_cons_cons]
      simp
    simp [h x this] at hx

/-- The rules of `SenderRules`, with the TSIG-last rule in a form `decide`
reads. -/
theorem senderRules_of {m : Message} (h1 : m.header.z.val < 4)
    (h2 : m.rcode ≤ Rcode.baseLimit m.header.qr ∨
      (m.header.qr = true ∧ m.rcode = 9) ∨
      (m.header.qr = true ∧ m.rcode = Rcode.badVers ∧ m.opt?.isSome))
    (h3 : ∀ r ∈ m.records, r.ttlRaw.val < 2 ^ 31)
    (h4 : ∀ r ∈ m.records, RRType.isQueryOnly r.type.val = false)
    (h5 : ∀ r ∈ m.records, r.type.val ≠ 33)
    (h6 : ∀ r ∈ m.additional, ∀ x, r = .rr x → x.rclass.val ≠ RRClass.any)
    (h7 : ∀ r ∈ m.answer ++ m.authority, r.rclass.val ≠ RRClass.any)
    (h7a : ∀ r ∈ m.answer ++ m.authority, r.type.val ≠ 250)
    (h7b : ∀ r ∈ m.additionalRRs, r.type.val ≠ 250)
    (h8 : ∀ o ∈ m.opt?.toList, o.z.val = 0 ∧ ∀ op ∈ o.options, op.code.val ≠ 65535)
    (h9 : ∀ x ∈ m.additional.dropLast, isTsigOrSig0 x = false)
    (h10 : m.header.opcode.val = 0 → m.question.length ≤ 1) : SenderRules m :=
  ⟨h1, h2, h3, h4, fun r hr h _ => absurd h (h5 r hr),
    fun r hr x hx hc => absurd hc (h6 r hr x hx), h7, h7a,
    fun r hr h => absurd h (h7b r hr),
    fun o ho => h8 o (by rw [ho]; exact List.mem_singleton.mpr rfl), tail_of_dropLast _ _ h9, h10⟩

macro "sender_rules" : tactic =>
  `(tactic| (apply senderRules_of <;> simp +decide))


/-- An `Encodes` from its three parts with the decoded message itself. -/
theorem encodes_of {m : Message} {bs : Bytes} (hd : decode bs = .ok m)
    (hl : m.literalSpelling bs = true) (hs : SenderRules m) : Encodes m bs :=
  ⟨⟨m, hd, rfl⟩, hl, hs⟩

theorem dec_q1 : decode (b q1) = .ok q1 := of_okIs (by decide +kernel)
theorem decT_q1 : decodeWith true (b q1) = .ok q1 := of_okIs (by decide +kernel)
theorem lit_q1 : q1.literalSpelling (b q1) = true := by decide +kernel
theorem dec_r1 : decode (b r1) = .ok r1 := of_okIs (by decide +kernel)
theorem decT_r1 : decodeWith true (b r1) = .ok r1 := of_okIs (by decide +kernel)
theorem lit_r1 : r1.literalSpelling (b r1) = true := by decide +kernel
theorem dec_q2 : decode (b q2) = .ok q2 := of_okIs (by decide +kernel)
theorem decT_q2 : decodeWith true (b q2) = .ok q2 := of_okIs (by decide +kernel)
theorem lit_q2 : q2.literalSpelling (b q2) = true := by decide +kernel
theorem dec_r2 : decode (b r2) = .ok r2 := of_okIs (by decide +kernel)
theorem decT_r2 : decodeWith true (b r2) = .ok r2 := of_okIs (by decide +kernel)
theorem lit_r2 : r2.literalSpelling (b r2) = true := by decide +kernel
theorem dec_r3 : decode (b r3) = .ok r3 := of_okIs (by decide +kernel)
theorem decT_r3 : decodeWith true (b r3) = .ok r3 := of_okIs (by decide +kernel)
theorem lit_r3 : r3.literalSpelling (b r3) = true := by decide +kernel
theorem dec_q4 : decode (b q4) = .ok q4 := of_okIs (by decide +kernel)
theorem decT_q4 : decodeWith true (b q4) = .ok q4 := of_okIs (by decide +kernel)
theorem lit_q4 : q4.literalSpelling (b q4) = true := by decide +kernel
theorem dec_r4 : decode (b r4) = .ok r4 := of_okIs (by decide +kernel)
theorem decT_r4 : decodeWith true (b r4) = .ok r4 := of_okIs (by decide +kernel)
theorem lit_r4 : r4.literalSpelling (b r4) = true := by decide +kernel
theorem dec_q5 : decode (b q5) = .ok q5 := of_okIs (by decide +kernel)
theorem decT_q5 : decodeWith true (b q5) = .ok q5 := of_okIs (by decide +kernel)
theorem lit_q5 : q5.literalSpelling (b q5) = true := by decide +kernel
theorem dec_full5 : decode (b full5) = .ok full5 := of_okIs (by decide +kernel)
theorem decT_full5 : decodeWith true (b full5) = .ok full5 := of_okIs (by decide +kernel)
theorem lit_full5 : full5.literalSpelling (b full5) = true := by decide +kernel
theorem dec_r5 : decode (b r5) = .ok r5 := of_okIs (by decide +kernel)
theorem decT_r5 : decodeWith true (b r5) = .ok r5 := of_okIs (by decide +kernel)
theorem lit_r5 : r5.literalSpelling (b r5) = true := by decide +kernel
theorem dec_q6 : decode (b q6) = .ok q6 := of_okIs (by decide +kernel)
theorem decT_q6 : decodeWith true (b q6) = .ok q6 := of_okIs (by decide +kernel)
theorem lit_q6 : q6.literalSpelling (b q6) = true := by decide +kernel
theorem dec_r6 : decode (b r6) = .ok r6 := of_okIs (by decide +kernel)
theorem decT_r6 : decodeWith true (b r6) = .ok r6 := of_okIs (by decide +kernel)
theorem lit_r6 : r6.literalSpelling (b r6) = true := by decide +kernel
theorem dec_q7 : decode (b q7) = .ok q7 := of_okIs (by decide +kernel)
theorem decT_q7 : decodeWith true (b q7) = .ok q7 := of_okIs (by decide +kernel)
theorem lit_q7 : q7.literalSpelling (b q7) = true := by decide +kernel
theorem dec_r7 : decode (b r7) = .ok r7 := of_okIs (by decide +kernel)
theorem decT_r7 : decodeWith true (b r7) = .ok r7 := of_okIs (by decide +kernel)
theorem lit_r7 : r7.literalSpelling (b r7) = true := by decide +kernel
theorem dec_q8 : decode (b q8) = .ok q8 := of_okIs (by decide +kernel)
theorem decT_q8 : decodeWith true (b q8) = .ok q8 := of_okIs (by decide +kernel)
theorem lit_q8 : q8.literalSpelling (b q8) = true := by decide +kernel
theorem dec_r8 : decode (b r8) = .ok r8 := of_okIs (by decide +kernel)
theorem decT_r8 : decodeWith true (b r8) = .ok r8 := of_okIs (by decide +kernel)
theorem lit_r8 : r8.literalSpelling (b r8) = true := by decide +kernel
theorem dec_q9 : decode (b q9) = .ok q9 := of_okIs (by decide +kernel)
theorem decT_q9 : decodeWith true (b q9) = .ok q9 := of_okIs (by decide +kernel)
theorem lit_q9 : q9.literalSpelling (b q9) = true := by decide +kernel
theorem dec_q10 : decode (b q10) = .ok q10 := of_okIs (by decide +kernel)
theorem decT_q10 : decodeWith true (b q10) = .ok q10 := of_okIs (by decide +kernel)
theorem lit_q10 : q10.literalSpelling (b q10) = true := by decide +kernel
theorem dec_r10 : decode (b r10) = .ok r10 := of_okIs (by decide +kernel)
theorem decT_r10 : decodeWith true (b r10) = .ok r10 := of_okIs (by decide +kernel)
theorem lit_r10 : r10.literalSpelling (b r10) = true := by decide +kernel
theorem dec_q11 : decode (b q11) = .ok q11 := of_okIs (by decide +kernel)
theorem decT_q11 : decodeWith true (b q11) = .ok q11 := of_okIs (by decide +kernel)
theorem lit_q11 : q11.literalSpelling (b q11) = true := by decide +kernel
theorem dec_r11 : decode (b r11) = .ok r11 := of_okIs (by decide +kernel)
theorem decT_r11 : decodeWith true (b r11) = .ok r11 := of_okIs (by decide +kernel)
theorem lit_r11 : r11.literalSpelling (b r11) = true := by decide +kernel

theorem decT_q3 : ∃ e, decodeWith true (b q3) = .error e := of_isError (by decide +kernel)

theorem sr_q1 : SenderRules q1 := by sender_rules
theorem enc_q1 : Encodes q1 (b q1) := ⟨⟨q1, dec_q1, rfl⟩, lit_q1, sr_q1⟩
theorem sr_r1 : SenderRules r1 := by sender_rules
theorem enc_r1 : Encodes r1 (b r1) := ⟨⟨r1, dec_r1, rfl⟩, lit_r1, sr_r1⟩
theorem sr_q2 : SenderRules q2 := by sender_rules
theorem enc_q2 : Encodes q2 (b q2) := ⟨⟨q2, dec_q2, rfl⟩, lit_q2, sr_q2⟩
theorem sr_r2 : SenderRules r2 := by sender_rules
theorem enc_r2 : Encodes r2 (b r2) := ⟨⟨r2, dec_r2, rfl⟩, lit_r2, sr_r2⟩
theorem sr_r3 : SenderRules r3 := by sender_rules
theorem enc_r3 : Encodes r3 (b r3) := ⟨⟨r3, dec_r3, rfl⟩, lit_r3, sr_r3⟩
theorem sr_r4 : SenderRules r4 := by sender_rules
theorem enc_r4 : Encodes r4 (b r4) := ⟨⟨r4, dec_r4, rfl⟩, lit_r4, sr_r4⟩
theorem sr_q5 : SenderRules q5 := by sender_rules
theorem enc_q5 : Encodes q5 (b q5) := ⟨⟨q5, dec_q5, rfl⟩, lit_q5, sr_q5⟩
theorem sr_full5 : SenderRules full5 := by sender_rules
theorem enc_full5 : Encodes full5 (b full5) := ⟨⟨full5, dec_full5, rfl⟩, lit_full5, sr_full5⟩
theorem sr_r5 : SenderRules r5 := by sender_rules
theorem enc_r5 : Encodes r5 (b r5) := ⟨⟨r5, dec_r5, rfl⟩, lit_r5, sr_r5⟩
theorem sr_q6 : SenderRules q6 := by sender_rules
theorem enc_q6 : Encodes q6 (b q6) := ⟨⟨q6, dec_q6, rfl⟩, lit_q6, sr_q6⟩
theorem sr_r6 : SenderRules r6 := by sender_rules
theorem enc_r6 : Encodes r6 (b r6) := ⟨⟨r6, dec_r6, rfl⟩, lit_r6, sr_r6⟩
theorem sr_q7 : SenderRules q7 := by sender_rules
theorem enc_q7 : Encodes q7 (b q7) := ⟨⟨q7, dec_q7, rfl⟩, lit_q7, sr_q7⟩
theorem sr_r7 : SenderRules r7 := by sender_rules
theorem enc_r7 : Encodes r7 (b r7) := ⟨⟨r7, dec_r7, rfl⟩, lit_r7, sr_r7⟩
theorem sr_r8 : SenderRules r8 := by sender_rules
theorem enc_r8 : Encodes r8 (b r8) := ⟨⟨r8, dec_r8, rfl⟩, lit_r8, sr_r8⟩
theorem sr_q9 : SenderRules q9 := by sender_rules
theorem enc_q9 : Encodes q9 (b q9) := ⟨⟨q9, dec_q9, rfl⟩, lit_q9, sr_q9⟩
theorem sr_q10 : SenderRules q10 := by sender_rules
theorem enc_q10 : Encodes q10 (b q10) := ⟨⟨q10, dec_q10, rfl⟩, lit_q10, sr_q10⟩
theorem sr_r10 : SenderRules r10 := by sender_rules
theorem enc_r10 : Encodes r10 (b r10) := ⟨⟨r10, dec_r10, rfl⟩, lit_r10, sr_r10⟩
theorem sr_q11 : SenderRules q11 := by sender_rules
theorem enc_q11 : Encodes q11 (b q11) := ⟨⟨q11, dec_q11, rfl⟩, lit_q11, sr_q11⟩
theorem sr_r11 : SenderRules r11 := by sender_rules
theorem enc_r11 : Encodes r11 (b r11) := ⟨⟨r11, dec_r11, rfl⟩, lit_r11, sr_r11⟩

/-! ## Responses -/

theorem rt_q1_r1 : ResponseTo q1 r1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sr_r1⟩ <;>
    simp +decide [ResponseQuestions, ResponseRRSetRules, SameRRSet, SameRR]
theorem rt_q2_r2 : ResponseTo q2 r2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sr_r2⟩ <;>
    simp +decide [ResponseQuestions, ResponseRRSetRules, SameRRSet, SameRR]
theorem rt_q4_r4 : ResponseTo q4 r4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sr_r4⟩ <;>
    simp +decide [ResponseQuestions, ResponseRRSetRules, SameRRSet, SameRR]
theorem rt_q5_full5 : ResponseTo q5 full5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sr_full5⟩ <;>
    simp +decide [ResponseQuestions, ResponseRRSetRules, SameRRSet, SameRR]
theorem rt_q5_r5 : ResponseTo q5 r5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sr_r5⟩ <;>
    simp +decide [ResponseQuestions, ResponseRRSetRules, SameRRSet, SameRR]
theorem rt_q6_r6 : ResponseTo q6 r6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sr_r6⟩ <;>
    simp +decide [ResponseQuestions, ResponseRRSetRules, SameRRSet, SameRR]
theorem rt_q7_r7 : ResponseTo q7 r7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sr_r7⟩ <;>
    simp +decide [ResponseQuestions, ResponseRRSetRules, SameRRSet, SameRR]
theorem rt_q8_r8 : ResponseTo q8 r8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sr_r8⟩ <;>
    simp +decide [ResponseQuestions, ResponseRRSetRules, SameRRSet, SameRR]
theorem rt_q10_r10 : ResponseTo q10 r10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sr_r10⟩ <;>
    simp +decide [ResponseQuestions, ResponseRRSetRules, SameRRSet, SameRR]
theorem rt_q11_r11 : ResponseTo q11 r11 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sr_r11⟩ <;>
    simp +decide [ResponseQuestions, ResponseRRSetRules, SameRRSet, SameRR]

/-- A response that fits goes out whole with TC clear (RFC 1035 4.2.1, RFC
2181 9). -/
theorem truncation_whole {limit : Nat} {q full : Message} {fb : Bytes}
    (hr : ResponseTo q full) (htc : full.header.tc = false) (he : Encodes full fb)
    (hl : fb.length ≤ limit) : Truncation limit q full (some fb) full fb := by
  refine ⟨hr, htc, he, hr, he, hl, fun _ _ _ => rfl, fun h => by simp [htc] at h,
    ⟨rfl, List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _,
      ⟨List.Sublist.refl _, fun o ho => ⟨o, ho, rfl, rfl, rfl, rfl, rfl, List.Sublist.refl _⟩⟩⟩,
    ?_, fun r hr hn => absurd hr hn⟩
  simp only [htc, Bool.false_eq_true, false_iff, not_exists, not_and]
  intro r hr _ hn
  exact hn hr

theorem tr_q1 : Truncation 1232 q1 r1 (some (b r1)) r1 (b r1) :=
  truncation_whole rt_q1_r1 (by decide) enc_r1 (by decide +kernel)
theorem tr_q2 : Truncation 512 q2 r2 (some (b r2)) r2 (b r2) :=
  truncation_whole rt_q2_r2 (by decide) enc_r2 (by decide +kernel)
theorem tr_q4 : Truncation 1232 q4 r4 (some (b r4)) r4 (b r4) :=
  truncation_whole rt_q4_r4 (by decide) enc_r4 (by decide +kernel)
theorem tr_q6 : Truncation tcpMessageLimit q6 r6 (some (b r6)) r6 (b r6) :=
  truncation_whole rt_q6_r6 (by decide) enc_r6 (by decide +kernel)
theorem tr_q7 : Truncation tcpMessageLimit q7 r7 (some (b r7)) r7 (b r7) :=
  truncation_whole rt_q7_r7 (by decide) enc_r7 (by decide +kernel)
theorem tr_q8 : Truncation 512 q8 r8 (some (b r8)) r8 (b r8) :=
  truncation_whole rt_q8_r8 (by decide) enc_r8 (by decide +kernel)
theorem tr_q10 : Truncation 512 q10 r10 (some (b r10)) r10 (b r10) :=
  truncation_whole rt_q10_r10 (by decide) enc_r10 (by decide +kernel)
theorem tr_q11 : Truncation 512 q11 r11 (some (b r11)) r11 (b r11) :=
  truncation_whole rt_q11_r11 (by decide) enc_r11 (by decide +kernel)

/-- The `big.ex. TXT` answer is 554 octets: over UDP without EDNS the reply
keeps the header and question and sets TC (RFC 1035 4.2.1, RFC 2181 9). -/
theorem tr_q5 : Truncation 512 q5 full5 (some (b full5)) r5 (b r5) := by
  refine ⟨rt_q5_full5, by decide, enc_full5, rt_q5_r5, enc_r5, by decide +kernel,
    fun x hx hl => ?_, fun _ => ?_, ?_, ?_, ?_⟩
  · cases hx
    exact absurd hl (by decide +kernel)
  · have : RequiredPart q5 full5 = full5 := by simp [RequiredPart]
    rw [this]
    exact Or.inr ⟨b full5, enc_full5, by decide +kernel⟩
  · refine ⟨rfl, by simp, by simp, by simp, ⟨by simp, by simp⟩⟩
  · simp only [r5, hdr, true_iff]
    exact ⟨bigTxt, by simp, Or.inl (by simp), by simp⟩
  · intro r _ _
    left
    simp

/-! ## The FORMERR for two OPT records (RFC 6891 6.1.1) -/

theorem count_q3 : (optScan true (b q3)).count = 2 := by decide +kernel
theorem rq_q3 : receivedQuestions (b q3) = some [wwwQ] := by decide +kernel
theorem recOpt_q3 : recoveredOpt true (b q3) = none := by decide +kernel

theorem mustReply_q3 : MustReplyFormErr true (b q3) :=
  ⟨by decide +kernel, by decide +kernel, Or.inl (by rw [count_q3])⟩

theorem formErr_q3 : FormErrReply true (b q3) r3 := by
  refine ⟨by decide +kernel, by decide +kernel, decT_q3, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide, ?_, ?_, ?_, ?_, sr_r3⟩
  · intro qs h
    rw [rq_q3] at h
    cases h
    exact Or.inl (by decide)
  · intro _
    exact ⟨⟨1232, 0, 0, false, 0, []⟩, by simp, rfl⟩
  · intro qo h
    rw [recOpt_q3] at h
    cases h
  · intro h
    rw [count_q3] at h
    cases h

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

/-- `Lookup.Answers` as a computation: the query and reply it pairs. -/
def answersB (opq : Bool) (l : Lookup) (i j : Nat) : Option (Message × Message) :=
  if j < i then
    match l.queryAt j, l.replyAt opq i with
    | some (on, qs, qd, q), some (on', rs, rd, r) =>
      if on = on' ∧ ResolverResponseMatches qs qd rs rd q r then some (q, r) else none
    | _, _ => none
  else none

theorem answers_of {opq : Bool} {l : Lookup} {i j : Nat} {q r : Message}
    (h : answersB opq l i j = some (q, r)) : l.Answers opq i j q r := by
  unfold answersB at h
  split at h
  · rename_i hji
    split at h
    · rename_i on qs qd q' on' rs rd r' hq hr
      split at h
      · rename_i hc
        obtain ⟨rfl, hm⟩ := hc
        cases h
        exact ⟨hji, on, qs, qd, rs, rd, hq, hr, hm⟩
      · cases h
    · cases h
  · cases h

theorem answersB_of {opq : Bool} {l : Lookup} {i j : Nat} {q r : Message}
    (h : l.Answers opq i j q r) : answersB opq l i j = some (q, r) := by
  obtain ⟨hji, on, qs, qd, rs, rd, hq, hr, hm⟩ := h
  simp [answersB, hji, hq, hr, hm]

theorem replyAt_lt {opq : Bool} {l : Lookup} {i : Nat} {x} (h : l.replyAt opq i = some x) :
    i < l.log.length := by
  unfold Lookup.replyAt at h
  split at h
  · rename_i hi
    exact (List.getElem?_eq_some_iff.mp hi).1
  · cases h

/-- What a lookup's replies answer, from a table over its log. -/
theorem answers_table {opq : Bool} {l : Lookup} {n : Nat}
    {t : Nat → Nat → Option (Message × Message)} (hn : l.log.length ≤ n)
    (ht : ∀ i < n, ∀ j < n, answersB opq l i j = t i j) {i j : Nat} {q r : Message}
    (h : l.Answers opq i j q r) : t i j = some (q, r) := by
  have hi : i < n := Nat.lt_of_lt_of_le (by
    obtain ⟨_, _, _, _, _, _, _, hr, _⟩ := h
    exact replyAt_lt hr) hn
  rw [← ht i hi j (Nat.lt_trans h.1 hi)]
  exact answersB_of h

/-- An `AnswerName` with no CNAME RRs in `ans` is the question's name. -/
theorem answerName_no_cname {qn : Question} {ans : List RR} {cls : Fin (2 ^ 16)} {n : Name}
    (hno : ∀ r ∈ ans, r.type.val ≠ RRType.cname)
    (h : AnswerName qn ans cls n) : Name.Equiv n qn.qname := by
  induction h with
  | question _ he => exact he
  | cname r _ hr _ ht => exact absurd ht (hno r hr)
  | equiv _ _ _ he ih => exact he.symm.trans ih

/-- An `AnswerName` with no answer RRs is the question's name. -/
theorem answerName_nil {qn : Question} {cls : Fin (2 ^ 16)} {n : Name}
    (h : AnswerName qn [] cls n) : Name.Equiv n qn.qname :=
  answerName_no_cname (fun _ hr => by cases hr) h

/-! ## Caches -/

/-- What `CacheUpdate` receives from `m`: nothing from a truncated reply,
else every RR with its rank whose RRSet has a TTL it may be cached with. -/
noncomputable def receivedOf (configured : Bool) (m : Message) : List (RR × Trust) :=
  open Classical in
  if m.header.tc = true then [] else
    m.ranked.filter (fun p => decide (∃ t, RRSetTtl configured m p.1 (some t)))

theorem receivedOf_eq {c : Bool} {m : Message} (htc : m.header.tc = false)
    (h : ∀ p ∈ m.ranked, ∃ t, RRSetTtl c m p.1 (some t)) : receivedOf c m = m.ranked := by
  unfold receivedOf
  rw [htc]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact List.filter_eq_self.mpr fun p hp => by simpa using h p hp

/-- With equal TTLs across its RRSet, an RRSet may be cached for its TTL
(RFC 2181 5.2). -/
theorem rrsetTtl_of {c : Bool} {m : Message} {a : RR} (h : m.ttlsDiffer RR.ttl a = false) :
    RRSetTtl c m a (some (m.lowestTtl RR.ttl a)) :=
  ⟨fun _ => ⟨_, rfl, Nat.le_refl _⟩, fun hd => (by rw [h] at hd; cases hd),
    fun hd => (by rw [h] at hd; cases hd)⟩

theorem sameRR_refl (a : RR) : SameRR a a := ⟨⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩, rfl⟩

theorem sameRRSet_refl (a : RR) : SameRRSet a a := ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem sameData_refl (xs : List RR) : SameData xs xs :=
  ⟨fun x hx => ⟨x, hx, sameRR_refl x⟩, fun x hx => ⟨x, hx, sameRR_refl x⟩⟩

theorem ranked_fst {m : Message} {p : RR × Trust} (h : p ∈ m.ranked) : p.1 ∈ m.records := by
  unfold Message.ranked at h
  simp only [List.mem_append, List.mem_map] at h
  simp only [Message.records, List.mem_append]
  rcases h with (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩
  · exact Or.inl (Or.inl ha)
  · exact Or.inl (Or.inr ha)
  · exact Or.inr ha

theorem receivedOf_fst {c : Bool} {m : Message} {p : RR × Trust} (h : p ∈ receivedOf c m) :
    p.1 ∈ m.records := by
  unfold receivedOf at h
  split at h
  · cases h
  · exact ranked_fst (List.mem_filter.mp h).1

/-- A cache kept as it was: every entry current, and no RR of `m` in the
RRSet of any entry, so nothing of `m` competes with it (RFC 2181 5.4). -/
theorem cacheUpdate_keep {c : Bool} {now : Nat} {old : List CacheEntry} {m : Message}
    (hcur : CacheCurrent now old)
    (hdis : ∀ e ∈ old, ∀ x ∈ m.records, ¬ SameRRSet x e.rr)
    (hexp : ∀ e ∈ old, ∀ e' ∈ old, SameRRSet e.rr e'.rr → e.expires = e'.expires)
    (hdup : (cacheRRs old).Pairwise (fun a b => ¬ SameRR a b))
    (hleast : ∀ e ∈ old, e.trust = .least → e.answerable = false) :
    CacheUpdate c now old m old := by
  have hold : old.filter (fun e => now < e.expires) = old :=
    List.filter_eq_self.mpr fun e he => by simpa using hcur e he
  unfold CacheUpdate
  intro old' received fromM identical
  have ho : old' = old := hold
  have hr : received = receivedOf c m := rfl
  rw [ho, hr]
  refine ⟨hcur, fun e he => Or.inl ⟨e, he, sameRR_refl _, rfl, rfl, Or.inl rfl⟩,
    fun e _ => Or.inl (sameData_refl _), hexp, hdup, fun e _ hn => absurd (sameData_refl _) hn,
    fun e he _ p hp hs => absurd hs (hdis e he p.1 (receivedOf_fst hp)),
    fun e he o _ p hp _ hs => absurd hs.1 (hdis e he p.1 (receivedOf_fst hp)), hleast,
    fun e he ha _ => Or.inl ⟨e, he, ha, sameRR_refl _⟩⟩

/-! ## The resolver's lookups -/

theorem qsr_q1 : QuerySenderRules q1 :=
  ⟨sr_q1, rfl, by decide, fun o h => by simp at h; subst h; rfl, fun r hr => by simp at hr⟩
theorem qsr_q2 : QuerySenderRules q2 :=
  ⟨sr_q2, rfl, by decide, fun o h => by simp at h, fun r hr => by simp at hr⟩
theorem qsr_q5 : QuerySenderRules q5 :=
  ⟨sr_q5, rfl, by decide, fun o h => by simp at h, fun r hr => by simp at hr⟩
theorem qsr_q6 : QuerySenderRules q6 :=
  ⟨sr_q6, rfl, by decide, fun o h => by simp at h, fun r hr => by simp at hr⟩
theorem qsr_q7 : QuerySenderRules q7 :=
  ⟨sr_q7, rfl, by decide, fun o h => by simp at h, fun r hr => by simp at hr⟩
theorem qsr_q9 : QuerySenderRules q9 :=
  ⟨sr_q9, rfl, by decide, fun o h => by simp at h, fun r hr => by simp at hr⟩

theorem sendOk_of {q : Message} {qn : Question} {on : Transport} {src dst : Endpoint} {bs : Bytes}
    (he : Encodes q bs) (hs : QuerySenderRules q) (hq : q.question = [qn])
    {servers : List Endpoint} (hd : QueryAddressing servers dst) (hp : QueryPortRange src.port) (hax : qn.qtype.val ≠ RRType.axfr)
    (hu : on = .udp → UdpRequestFits none bs) :
    ∃ q', Encodes q' bs ∧ QuerySenderRules q' ∧ q'.question = [qn] ∧ QueryAddressing servers dst ∧
      QueryPortRange src.port ∧ ¬ (fun _ => False) src.port ∧ AxfrQueryTransportOk q' on ∧
      (on = .udp → UdpRequestFits none bs) := by
  refine ⟨q, he, hs, hq, hd, hp, id, ?_, hu⟩
  rintro ⟨x, hx, ht⟩
  rw [hq] at hx
  simp only [List.mem_singleton] at hx
  subst hx
  exact absurd ht hax

/-- One query's transmissions to a destination are among all transmissions. -/
theorem sendsTo_le (l : Lookup) (on : Transport) (dst : Endpoint) (qn : Question) :
    l.sendsTo on dst qn ≤ l.transmissions := by
  unfold Lookup.sendsTo Lookup.transmissions
  generalize l.log = es
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    cases e with
    | sent t on' src dst' b' =>
      simp only [List.filter_cons, Event.isSent, ↓reduceIte]
      split
      · exact Nat.succ_le_succ ih
      · exact Nat.le_succ_of_le ih
    | received => simpa [List.filter_cons, Event.isSent] using ih

theorem sendsTcp_le (l : Lookup) (dst : Endpoint) (qn : Question) :
    l.sendsTcp dst qn ≤ l.transmissions := by
  unfold Lookup.sendsTcp Lookup.transmissions
  generalize l.log = es
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    cases e with
    | sent t on' src dst' b' =>
      cases on' with
      | udp => simpa [List.filter_cons, Event.isSent] using Nat.le_succ_of_le ih
      | tcp c =>
        simp only [List.filter_cons, Event.isSent, ↓reduceIte]
        split
        · exact Nat.succ_le_succ ih
        · exact Nat.le_succ_of_le ih
    | received => simpa [List.filter_cons, Event.isSent] using ih

/-- A query the log names is a transmission in the log. -/
theorem queryAt_mem {l : Lookup} {j : Nat} {on : Transport} {qs qd : Endpoint} {q : Message}
    (h : l.queryAt j = some (on, qs, qd, q)) : ∃ t b, Event.sent t on qs qd b ∈ l.log := by
  unfold Lookup.queryAt at h
  split at h
  · rename_i t on' src dst b hj
    split at h
    · cases h
      exact ⟨t, b, List.mem_of_getElem? hj⟩
    · cases h
  · cases h

/-- A server the log received nothing from sent no reply. -/
theorem replyAt_none_of {opq : Bool} {l : Lookup} {dst : Endpoint}
    (h : ∀ t on rd b, Event.received t on dst rd b ∉ l.log) :
    ∀ i on rd r, l.replyAt opq i ≠ some (on, dst, rd, r) := by
  intro i on rd r hr
  unfold Lookup.replyAt at hr
  split at hr
  · rename_i t on' src dst' b hi
    split at hr
    · simp only [Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨-, rfl, -, -⟩ := hr
      exact h _ _ _ _ (List.mem_of_getElem? hi)
    · cases hr
  · cases hr

/-- A lookup with work left, fewer transmissions than one server may get, no
deadline, no server list or a server it heard nothing from, a requestor that
names no host sources, no EDNS requirement and no TCP transmission has no
reason to end with a soft error. -/
theorem softError_none {p : Requestor} {l : Lookup}
    (hw : l.transmissions + l.otherWork < p.limits.work)
    (hr : l.transmissions < 1 + p.limits.retries) (hd : l.deadline = none)
    (hs : l.servers = [] ∨ ∃ dst ∈ l.servers, ∀ i on rd r, l.replyAt p.opq i ≠ some (on, dst, rd, r))
    (hsrc : p.sources = none) (he : l.ednsRequired = false)
    (htcp : ∀ t c src dst b, Event.sent t (.tcp c) src dst b ∉ l.log) :
    ¬ l.SoftErrorAllowed p := by
  rintro (h | ⟨dst, h | h⟩ | ⟨t, h, -⟩ | h | ⟨h, -⟩ | ⟨i, j, q, r, c, qs, qd, -, -, h⟩ | h)
  · omega
  · have := sendsTo_le l .udp dst l.question; omega
  · have := sendsTcp_le l dst l.question; omega
  · rw [hd] at h; cases h
  · rcases hs with hs | ⟨dst, hd, hno⟩
    · exact h.1 hs
    · obtain ⟨i, j, q, r, on, rd, -, hr, -⟩ := h.2 dst hd
      exact hno _ _ _ _ hr
  · rw [he] at h; cases h
  · obtain ⟨t, b, hm⟩ := queryAt_mem h
    exact htcp _ _ _ _ _ hm
  · rcases hs with hs | ⟨dst, hd, hno⟩
    · exact h.1 hs
    · rcases h.2 dst hd with ⟨i, j, q, r, on, rd, -, hr, -⟩ | h | h | ⟨srcs, h, -⟩
      · exact hno _ _ _ _ hr
      · have := sendsTo_le l .udp dst l.question; omega
      · have := sendsTcp_le l dst l.question; omega
      · rw [hsrc] at h; cases h

theorem requestor_timing_and_ports :
    MinIntervalOk requestor.rate requestor.minInterval ∧
    TimeoutOk requestor.minInterval requestor.noHistoryRtt (requestor.backoff 0) ∧
    BackoffOk requestor.minInterval requestor.maxInterval requestor.backoff ∧
    PortExclusionsUnavailable requestor.excludedPorts requestor.unavailablePort ∧
    UnpredictableQueryIdentity requestor.unavailablePort requestor.idPortWeight := by
  refine ⟨by decide, by decide, ?_, fun _ h => absurd h List.not_mem_nil, ?_⟩
  · refine ⟨by decide, fun k => ⟨?_, Nat.min_le_right _ _⟩, 2, 1, by decide, by decide, fun k => ?_⟩
    · have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      dsimp only [requestor]
      omega
    · dsimp only [requestor]
      rw [Nat.pow_succ]
      omega
  · intro _
    refine ⟨1, by decide, fun id port => ⟨fun ⟨h, _⟩ => ?_, fun h => ?_⟩⟩
    · simp only [QueryPortRange] at h
      simp [requestor, h]
    · simp only [QueryPortRange, requestor, not_false_eq_true, and_true] at h
      simp [requestor, h]

theorem udpSendTimes_short {l : Lookup} (h : ∀ dst, (l.udpSendTimes dst).length ≤ 1) :
    ∀ dst k t1 t2, (l.udpSendTimes dst)[k]? = some t1 →
      (l.udpSendTimes dst)[k + 1]? = some t2 → requestor.backoff k ≤ t2 - t1 := by
  intro dst k t1 t2 _ h2
  have hlt := (List.getElem?_eq_some_iff.mp h2).1
  have := h dst
  omega

theorem tab_l1 : ∀ i < 2, ∀ j < 2,
    answersB true l1 i j = if i = 1 ∧ j = 0 then some (q1, r1) else none := by decide +kernel
theorem tab_l2 : ∀ i < 2, ∀ j < 2,
    answersB true l2 i j = if i = 1 ∧ j = 0 then some (q2, r2) else none := by decide +kernel
theorem tab_l3 : ∀ i < 4, ∀ j < 4,
    answersB true l3 i j = if i = 1 ∧ j = 0 then some (q5, r5) else
      if i = 3 ∧ j = 2 then some (q6, r6) else none := by decide +kernel
theorem tab_l4 : ∀ i < 2, ∀ j < 2,
    answersB true l4 i j = if i = 1 ∧ j = 0 then some (q7, r7) else none := by decide +kernel
theorem tab_l5 : ∀ i < 4, ∀ j < 4, answersB true l5 i j = none := by decide +kernel

theorem requery_l3 : l3.requeryLimit 1 = some tcpMessageLimit := by decide +kernel
theorem used_l1 : l1.usedReply true = some r1 := by decide +kernel
theorem used_l2 : l2.usedReply true = some r2 := by decide +kernel
theorem used_l3 : l3.usedReply true = some r6 := by decide +kernel
theorem used_l4 : l4.usedReply true = some r7 := by decide +kernel

theorem ranked_r1 : r1.ranked = [(wwwA, .authAnswer)] := by
  simp [Message.ranked, AaCovers, Name.Equiv]

theorem cacheUpdate_l1 : CacheUpdate false 1000 [] r1 [e1] := by
  unfold CacheUpdate
  intro old' received fromM identical
  have ho : old' = [] := rfl
  have hr : received = [(wwwA, .authAnswer)] := by
    show receivedOf false r1 = _
    rw [receivedOf_eq rfl, ranked_r1]
    intro p hp
    rw [ranked_r1, List.mem_singleton] at hp
    subst hp
    exact ⟨_, rrsetTtl_of (by decide)⟩
  have hc : ∀ e ∈ [e1], SameData (rrsetIn (cacheRRs [e1]) e.rr)
      (rrsetIn (List.map Prod.fst [(wwwA, Trust.authAnswer)]) e.rr) := by
    intro e he
    rw [List.mem_singleton] at he
    subst he
    exact sameData_refl _
  rw [ho, hr]
  refine ⟨fun e he => by simp [e1] at he; subst he; decide, ?_, fun e he => Or.inr (hc e he),
    ?_, by simp [cacheRRs], fun _ _ _ o ho => absurd ho List.not_mem_nil,
    fun e he hn => absurd (hc e he) hn, fun _ _ o ho => absurd ho List.not_mem_nil, ?_, ?_⟩
  · intro e he
    rw [List.mem_singleton] at he
    subst he
    exact Or.inr ⟨(wwwA, .authAnswer), List.mem_singleton_self _, sameRR_refl _, rfl,
      _, rrsetTtl_of (by decide), by decide⟩
  · intro e he e' he' _
    rw [List.mem_singleton] at he he'
    rw [he, he']
  · intro e he h
    rw [List.mem_singleton] at he
    subst he
    cases h
  · intro e he _ h
    rw [List.mem_singleton] at he
    subst he
    rcases h with h | h <;> cases h

/-- A response with the question's type at the question's name is a
completed answer in every class: no denial (RFC 2308 2). -/
theorem not_denies_of_terminal {q m : Message} (hn : m.rcode ≠ Rcode.nxDomain)
    (ht : ∀ cls, TerminalAnswer q m cls) : ∀ n cls d, ¬ Denies q m n cls d := by
  intro n cls d h
  cases d with
  | nameError => exact hn h.1
  | noData t => exact h.2.1 (ht cls)

theorem terminal_r1 (cls : Fin (2 ^ 16)) : TerminalAnswer q1 r1 cls := by
  intro qn hqn hc
  simp only [q1, List.mem_singleton] at hqn
  subst hqn
  rcases hc with hc | hc
  · subst hc
    exact ⟨wwwA, by simp, rfl, .question _ rfl, Or.inl rfl,
      Or.inr fun ⟨c, hcm, _, hct, _⟩ => by simp at hcm; subst hcm; cases hct⟩
  · simp at hc

theorem negUpdate_l1 : NegativeCacheUpdate true 1000 [] q1 r1 [] :=
  ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
    fun _ _ _ n cls d hd => absurd hd (not_denies_of_terminal (by decide) terminal_r1 n cls d)⟩

theorem generalLookup_single {qn : Question} {r : Message} {a : RR}
    (hrc : r.rcode = Rcode.noError) (hans : r.answer = [a])
    (hn : Name.Equiv a.name qn.qname) (hc : a.rclass = qn.qclass) (ht : qn.qtype.val = a.type.val) :
    GeneralLookupResultRecommended qn r (.data [a]) := by
  have hm : QuestionMatchesRR qn r.answer a := ⟨.question _ hn, Or.inr hc, Or.inl ht⟩
  refine ⟨fun h => absurd (hrc.symm.trans h) (by decide), fun h => absurd hrc h, fun _ => ?_⟩
  refine ⟨fun _ => ⟨[a], rfl, fun x => ?_⟩, fun hno => absurd ⟨a, by simp [hans], hm⟩ hno⟩
  constructor
  · intro hx
    rw [List.mem_singleton] at hx
    subst hx
    exact ⟨by simp [hans], hm⟩
  · rintro ⟨hx, -⟩
    rw [hans] at hx
    exact hx

theorem lookup_l1 : LookupOk requestor l1 := by
  have ans : ∀ {i j q r}, l1.Answers true i j q r → i = 1 ∧ j = 0 ∧ q = q1 ∧ r = r1 := by
    intro i j q r h
    have := answers_table (n := 2) (by decide) tab_l1 h
    split at this
    · rename_i hij
      cases this
      exact ⟨hij.1, hij.2, rfl, rfl⟩
    · cases this
  obtain ⟨hmin, hto, hbo, hexcl, hunp⟩ := requestor_timing_and_ports
  refine ⟨?_, by simp [l1, Event.time], hmin, hto, hbo,
    fun dst k t1 t2 h1 h2 _ => udpSendTimes_short (fun dst => by by_cases h : server = dst <;> simp only [server] at h <;> simp [l1, Lookup.udpSendTimes, List.filterMap, h]) dst k t1 t2 h1 h2,
    hexcl, hunp, ?_, ?_, by decide, fun _ _ _ => Nat.le_trans (sendsTo_le _ _ _ _) (by decide),
    Or.inl (by decide), fun _ h => (by cases h), ?_, ?_, ?_, fun h => (by cases h), fun h => (by cases h)⟩
  · intro i t on src dst bs h
    have hm := List.mem_of_getElem? h
    simp [l1] at hm
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hm
    exact sendOk_of enc_q1 qsr_q1 rfl (by decide) (Or.inr (by decide)) (by decide)
      (fun _ => Or.inl (by decide +kernel))
  · intro i hi
    cases hi
    exact ⟨0, q1, r1, answers_of (by
      show answersB true l1 1 0 = _
      rw [tab_l1 1 (by decide) 0 (by decide)]; rfl)⟩
  · intro i j q r h htc
    obtain ⟨-, -, -, rfl⟩ := ans h
    cases htc
  · intro i j q r hi h
    obtain ⟨-, -, -, rfl⟩ := ans h
    exact ⟨.data [wwwA], rfl, generalLookup_single rfl rfl rfl rfl rfl⟩
  · intro res _
    show TemporaryFailureNotAbsence (l1.usedReply true) res
    rw [used_l1]
    intro h
    cases h
  · intro i hi j q r h
    obtain ⟨-, -, rfl, rfl⟩ := ans h
    exact ⟨cacheUpdate_l1, negUpdate_l1⟩

/-- A one-question query whose answer holds an RR of the question's name,
type and class is a completed answer in every class (RFC 1034 4.3.2). -/
theorem terminal_of {q m : Message} {qn : Question} {a : RR} (hq : q.question = [qn])
    (ha : a ∈ m.answer) (hc : a.rclass = qn.qclass) (hn : a.name = qn.qname)
    (ht : qn.qtype.val = a.type.val) (hany : qn.qclass.val ≠ RRClass.any)
    (hno : ∀ c ∈ m.answer, c.type.val ≠ RRType.cname)
    (cls : Fin (2 ^ 16)) : TerminalAnswer q m cls := by
  intro x hx hcls
  rw [hq, List.mem_singleton] at hx
  subst hx
  rcases hcls with hcls | hcls
  · subst hcls
    exact ⟨a, ha, hc, .question _ (by rw [hn]; rfl), Or.inl ht,
      Or.inr fun ⟨c, hcm, _, hct, _⟩ => hno c hcm hct⟩
  · exact absurd hcls hany

/-- A negative cache kept as it was when the reply denies nothing. -/
theorem negKeep {now : Nat} {old : List NegativeEntry} {q m : Message}
    (hcur : ∀ e ∈ old, now < e.expires) (hn : ∀ n cls d, ¬ Denies q m n cls d) :
    NegativeCacheUpdate true now old q m old :=
  ⟨hcur, fun _ he => Or.inl he, fun _ _ _ n cls d hd => absurd hd (hn n cls d)⟩

theorem cur_n1 (now : Nat) (h : now < 1310) : ∀ e ∈ [n1], now < e.expires := by
  intro e he
  rw [List.mem_singleton] at he
  subst he
  exact h

theorem keep_e1 {m : Message} (now : Nat) (hnow : now < 1300)
    (hdis : ∀ x ∈ m.records, ¬ SameRRSet x wwwA) : CacheUpdate false now [e1] m [e1] := by
  apply cacheUpdate_keep
  · intro e he
    rw [List.mem_singleton] at he
    subst he
    exact hnow
  · intro e he x hx
    rw [List.mem_singleton] at he
    subst he
    exact hdis x hx
  · intro e he e' he' _
    rw [List.mem_singleton] at he he'
    rw [he, he']
  · simp [cacheRRs]
  · intro e he h
    rw [List.mem_singleton] at he
    subst he
    cases h

theorem negUpdate_l2 : NegativeCacheUpdate true 1010 [] q2 r2 [n1] := by
  refine ⟨cur_n1 1010 (by decide), ?_, ?_⟩
  · intro e he
    rw [List.mem_singleton] at he
    subst he
    refine Or.inr ⟨rfl, ⟨by decide, nxQ, by simp, rfl, .question _ rfl, ?_⟩, by simp [n1], rfl, rfl,
      rfl, by decide, by simp [n1, isDenialRecord], by simp [n1, isSignature], fun t h => by cases h⟩
    rintro ⟨c, hc, _⟩
    simp at hc
  · intro _ _ _ n cls d hd _ _
    cases d with
    | nameError =>
      obtain ⟨_, qn, hqn, hcls, hden, _⟩ := hd
      simp only [q2, List.mem_singleton] at hqn
      subst hqn
      subst hcls
      exact ⟨n1, List.mem_singleton_self _, (answerName_nil hden).symm, rfl, rfl⟩
    | noData t =>
      exact absurd hd.1 (by decide)

theorem lookup_l2 : LookupOk requestor l2 := by
  have ans : ∀ {i j q r}, l2.Answers true i j q r → i = 1 ∧ j = 0 ∧ q = q2 ∧ r = r2 := by
    intro i j q r h
    have := answers_table (n := 2) (by decide) tab_l2 h
    split at this
    · rename_i hij
      cases this
      exact ⟨hij.1, hij.2, rfl, rfl⟩
    · cases this
  obtain ⟨hmin, hto, hbo, hexcl, hunp⟩ := requestor_timing_and_ports
  refine ⟨?_, by simp [l2, Event.time], hmin, hto, hbo,
    fun dst k t1 t2 h1 h2 _ => udpSendTimes_short (fun dst => by by_cases h : server = dst <;> simp only [server] at h <;> simp [l2, Lookup.udpSendTimes, List.filterMap, h]) dst k t1 t2 h1 h2,
    hexcl, hunp, ?_, ?_, by decide, fun _ _ _ => Nat.le_trans (sendsTo_le _ _ _ _) (by decide),
    Or.inl (by decide), fun _ h => (by cases h), ?_, ?_, ?_, fun h => (by cases h), fun h => (by cases h)⟩
  · intro i t on src dst bs h
    have hm := List.mem_of_getElem? h
    simp [l2] at hm
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hm
    exact sendOk_of enc_q2 qsr_q2 rfl (by decide) (Or.inr (by decide)) (by decide)
      (fun _ => Or.inl (by decide +kernel))
  · intro i hi
    cases hi
    exact ⟨0, q2, r2, answers_of (by
      show answersB true l2 1 0 = _
      rw [tab_l2 1 (by decide) 0 (by decide)]; rfl)⟩
  · intro i j q r h htc
    obtain ⟨-, -, -, rfl⟩ := ans h
    cases htc
  · intro i j q r hi h
    obtain ⟨-, -, -, rfl⟩ := ans h
    exact ⟨.nameError, rfl, ⟨fun _ => rfl, fun _ hne => absurd rfl hne, fun h0 => absurd h0 (by decide)⟩⟩
  · intro res _
    show TemporaryFailureNotAbsence (l2.usedReply true) res
    rw [used_l2]
    intro h
    cases h
  · intro i hi j q r h
    obtain ⟨-, -, rfl, rfl⟩ := ans h
    refine ⟨keep_e1 1010 (by decide) ?_, negUpdate_l2⟩
    intro x hx h
    simp at hx
    subst hx
    exact absurd h.2.2.1 (by decide)

theorem qa_l3_0 : l3.queryAt 0 = some (.udp, client 40002, server, q5) := by decide +kernel

theorem lookup_l3 : LookupOk requestor l3 := by
  have ans : ∀ {i j q r}, l3.Answers true i j q r →
      (i = 1 ∧ j = 0 ∧ q = q5 ∧ r = r5) ∨ (i = 3 ∧ j = 2 ∧ q = q6 ∧ r = r6) := by
    intro i j q r h
    have := answers_table (n := 4) (by decide) tab_l3 h
    split at this
    · rename_i hij
      cases this
      exact Or.inl ⟨hij.1, hij.2, rfl, rfl⟩
    · split at this
      · rename_i hij
        cases this
        exact Or.inr ⟨hij.1, hij.2, rfl, rfl⟩
      · cases this
  obtain ⟨hmin, hto, hbo, hexcl, hunp⟩ := requestor_timing_and_ports
  refine ⟨?_, by simp [l3, Event.time], hmin, hto, hbo,
    fun dst k t1 t2 h1 h2 _ => udpSendTimes_short (fun dst => by by_cases h : server = dst <;> simp only [server] at h <;> simp [l3, Lookup.udpSendTimes, List.filterMap, h]) dst k t1 t2 h1 h2,
    hexcl, hunp, ?_, ?_, by decide, fun _ _ _ => Nat.le_trans (sendsTo_le _ _ _ _) (by decide),
    Or.inl (by decide), fun _ h => (by cases h), ?_, ?_, ?_, fun h => (by cases h), fun h => (by cases h)⟩
  · intro i t on src dst bs h
    have hm := List.mem_of_getElem? h
    simp [l3] at hm
    rcases hm with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact sendOk_of enc_q5 qsr_q5 rfl (by decide) (Or.inr (by decide)) (by decide)
        (fun _ => Or.inl (by decide +kernel))
    · exact sendOk_of enc_q6 qsr_q6 rfl (by decide) (Or.inr (by decide)) (by decide)
        (fun h => by cases h)
  · intro i hi
    cases hi
    exact ⟨2, q6, r6, answers_of (by
      show answersB true l3 3 2 = _
      rw [tab_l3 3 (by decide) 2 (by decide)]; rfl)⟩
  · intro i j q r h htc
    rcases ans h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨-, -, -, rfl⟩
    · refine ⟨.udp, ⟨_, _, qa_l3_0⟩, ?_⟩
      have hl : channelLimit .udp q5 = 512 := by decide
      have hu : (l3.used == some 1) = false := by decide
      rw [hl, hu, requery_l3]
      exact Or.inl
        ⟨by decide, fun n h => by cases h; decide, fun _ => ⟨rfl, fun _ => ⟨_, rfl, by decide⟩⟩⟩
    · cases htc
  · intro i j q r hi h
    cases hi
    rcases ans h with ⟨h1, -⟩ | ⟨-, -, -, rfl⟩
    · cases h1
    exact ⟨.data [bigTxt], rfl, generalLookup_single rfl rfl rfl rfl rfl⟩
  · intro res _
    show TemporaryFailureNotAbsence (l3.usedReply true) res
    rw [used_l3]
    intro h
    cases h
  · intro i hi j q r h
    cases hi
    rcases ans h with ⟨h1, -⟩ | ⟨-, -, rfl, rfl⟩
    · cases h1
    refine ⟨keep_e1 1020 (by decide) ?_, negKeep (cur_n1 1020 (by decide)) ?_⟩
    · intro x hx h
      simp at hx
      subst hx
      exact absurd h.2.2.1 (by decide)
    · exact not_denies_of_terminal (by decide)
        (terminal_of (qn := bigQ) (a := bigTxt) rfl (by simp) rfl rfl rfl (by decide) (by decide))

theorem ranked_r7 : r7.ranked = [(wwwA, .authAnswer)] := by
  simp [Message.ranked, AaCovers, Name.Equiv]

theorem cacheUpdate_l4 : CacheUpdate false 1020 [e1] r7 [e1] := by
  unfold CacheUpdate
  intro old' received fromM identical
  have ho : old' = [e1] := by
    show List.filter _ [e1] = [e1]
    simp [e1]
  have hr : received = [(wwwA, .authAnswer)] := by
    show receivedOf false r7 = _
    rw [receivedOf_eq rfl, ranked_r7]
    intro p hp
    rw [ranked_r7, List.mem_singleton] at hp
    subst hp
    exact ⟨_, rrsetTtl_of (by decide)⟩
  have hc : ∀ e ∈ [e1], SameData (rrsetIn (cacheRRs [e1]) e.rr)
      (rrsetIn (List.map Prod.fst [(wwwA, Trust.authAnswer)]) e.rr) := by
    intro e he
    rw [List.mem_singleton] at he
    subst he
    exact sameData_refl _
  rw [ho, hr]
  refine ⟨fun e he => by simp [e1] at he; subst he; decide,
    fun e he => Or.inl ⟨e, he, sameRR_refl _, rfl, rfl, Or.inl rfl⟩,
    fun e _ => Or.inl (sameData_refl _), ?_, by simp [cacheRRs],
    fun e _ hn => absurd (sameData_refl _) hn, fun e he hn => absurd (hc e he) hn, ?_, ?_, ?_⟩
  · intro e he e' he' _
    rw [List.mem_singleton] at he he'
    rw [he, he']
  · intro e he o ho p hp _ _ _ hlt
    rw [List.mem_singleton] at he ho hp
    subst he ho hp
    exact absurd hlt (by decide)
  · intro e he h
    rw [List.mem_singleton] at he
    subst he
    cases h
  · intro e he _ h
    rw [List.mem_singleton] at he
    subst he
    rcases h with h | h <;> cases h

theorem lookup_l4 : LookupOk requestor l4 := by
  have ans : ∀ {i j q r}, l4.Answers true i j q r → i = 1 ∧ j = 0 ∧ q = q7 ∧ r = r7 := by
    intro i j q r h
    have := answers_table (n := 2) (by decide) tab_l4 h
    split at this
    · rename_i hij
      cases this
      exact ⟨hij.1, hij.2, rfl, rfl⟩
    · cases this
  obtain ⟨hmin, hto, hbo, hexcl, hunp⟩ := requestor_timing_and_ports
  refine ⟨?_, by simp [l4, Event.time], hmin, hto, hbo,
    fun dst k t1 t2 h1 h2 _ => udpSendTimes_short (fun dst => by simp [l4, Lookup.udpSendTimes]) dst k t1 t2 h1 h2,
    hexcl, hunp, ?_, ?_, by decide, fun _ _ _ => Nat.le_trans (sendsTo_le _ _ _ _) (by decide),
    Or.inl (by decide), fun _ h => (by cases h), ?_, ?_, ?_, fun h => (by cases h), fun h => (by cases h)⟩
  · intro i t on src dst bs h
    have hm := List.mem_of_getElem? h
    simp [l4] at hm
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hm
    exact sendOk_of enc_q7 qsr_q7 rfl (by decide) (Or.inr (by decide)) (by decide) (fun h => by cases h)
  · intro i hi
    cases hi
    exact ⟨0, q7, r7, answers_of (by
      show answersB true l4 1 0 = _
      rw [tab_l4 1 (by decide) 0 (by decide)]; rfl)⟩
  · intro i j q r h htc
    obtain ⟨-, -, -, rfl⟩ := ans h
    cases htc
  · intro i j q r hi h
    obtain ⟨-, -, -, rfl⟩ := ans h
    exact ⟨.data [wwwA], rfl, generalLookup_single rfl rfl rfl rfl rfl⟩
  · intro res _
    show TemporaryFailureNotAbsence (l4.usedReply true) res
    rw [used_l4]
    intro h
    cases h
  · intro i hi j q r h
    obtain ⟨-, -, rfl, rfl⟩ := ans h
    exact ⟨cacheUpdate_l4, negKeep (cur_n1 1020 (by decide)) (not_denies_of_terminal (by decide)
      (terminal_of (qn := wwwQ) (a := wwwA) rfl (by simp) rfl rfl rfl (by decide) (by decide)))⟩

theorem lookup_l5 : LookupOk requestor l5 := by
  have ans : ∀ {i j q r}, ¬ l5.Answers true i j q r := by
    intro i j q r h
    have := answers_table (n := 4) (by decide) tab_l5 h
    cases this
  have hsends5 : l5.sendsTo .udp server2 wwwQ = 4 := by
    simp only [Lookup.sendsTo, l5, List.filter_cons, List.filter_nil, dec_q9]
    decide
  obtain ⟨hmin, hto, hbo, hexcl, hunp⟩ := requestor_timing_and_ports
  refine ⟨?_, by simp [l5, Event.time], hmin, hto, hbo, ?_, hexcl, hunp,
    fun i h => (by cases h), fun i j q r h => absurd h ans, by decide,
    fun _ _ _ => Nat.le_trans (sendsTo_le _ _ _ _) (by decide), Or.inl (by decide),
    fun _ _ => ⟨rfl, Or.inr (Or.inl ⟨server2, Or.inl hsends5⟩)⟩,
    fun _ _ _ _ hi => (by cases hi), ?_,
    fun i h => (by cases h), fun _ => ⟨rfl, rfl⟩, fun h => (by cases h)⟩
  · intro i t on src dst bs h
    have hm := List.mem_of_getElem? h
    simp [l5] at hm
    rcases hm with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
    all_goals
      exact sendOk_of enc_q9 qsr_q9 rfl (by decide) (Or.inr (by decide)) (by decide)
        (fun _ => Or.inl (by decide +kernel))
  · intro dst k t1 t2 h1 h2 _
    by_cases hd : server2 = dst
    · subst hd
      simp [l5, Lookup.udpSendTimes, List.filterMap] at h1 h2
      match k with
      | 0 => simp at h1 h2; subst h1 h2; decide
      | 1 => simp at h1 h2; subst h1 h2; decide
      | 2 => simp at h1 h2; subst h1 h2; decide
      | k + 3 => simp at h2
    · simp only [server2] at hd
      simp [l5, Lookup.udpSendTimes, List.filterMap, hd] at h1
  · intro res h
    cases h
    exact fun _ => ⟨by decide, by decide⟩

/-! ## The zone -/

theorem zoneStructure : ZoneStructure zone 1 configured := by
  refine ⟨by decide, ⟨ns1RR, by simp, rfl, rfl, rfl⟩, ⟨soaRR, by simp, rfl, rfl, rfl, ?_⟩,
    fun c hc => by simp at hc, List.Pairwise.nil, ?_, ?_, ?_⟩
  · intro r hr _ _ ht
    simp [configured] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at ht
    exact sameRR_refl _
  · intro r hr _ ht hb hne
    simp [configured] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at ht <;> exact absurd rfl hne
  · intro a ha ht
    simp [configured] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at ht
  · intro a ha _ ht
    simp [configured] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at ht

theorem cnameExclusive : CnameExclusive configured := by
  intro a ha ht
  simp [configured] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at ht

theorem targetsNotAliases : TargetsNotAliases configured := by
  intro a _
  refine ⟨fun n _ ⟨c, hc, hct, _⟩ => ?_, fun n _ ⟨c, hc, hct, _⟩ => ?_,
    fun _ n _ ⟨c, hc, hct, _⟩ => ?_⟩ <;>
  · simp [configured] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hct

theorem nsMxTargetsHaveAddresses : NsMxTargetsHaveAddresses configured := by
  intro a ha
  simp [configured] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨fun n hn => ?_, fun p n hn => ?_⟩ <;> simp at hn
  · subst hn
    exact ⟨nsA, by simp [configured], Or.inl rfl, rfl, rfl⟩
  · subst hn
    exact ⟨ns2A, by simp [configured], Or.inl rfl, rfl, rfl⟩

theorem srvTargetsValid : SrvTargetsValid configured := by
  intro r hr ht
  simp [configured] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at ht

theorem targetRules : TargetRules configured [] := by
  intro r hr t ht
  simp only [List.append_nil]
  simp [configured] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [targetRequirements] at ht <;>
    subst ht <;>
    refine ⟨fun ⟨c, hc, hct, _⟩ => ?_, fun _ => ?_⟩
  all_goals first
    | (simp [configured] at hc; rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hct)
    | exact ⟨nsA, by simp [configured], Or.inl rfl, rfl, rfl⟩
    | exact ⟨ns2A, by simp [configured], Or.inl rfl, rfl, rfl⟩

/-- The names the server holds: those of its zone, in class IN. -/
def held (n : Name) (c : Fin (2 ^ 16)) : Prop := zone.Contains n ∧ c = 1

theorem externalTargetsValid : ExternalTargetsValid held configured [] := by
  refine ⟨fun x hx => absurd hx List.not_mem_nil, ?_⟩
  intro r hr t ht hnh
  simp [configured] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [targetRequirements] at ht <;>
    subst ht <;> exact absurd ⟨⟨by decide, fun c hc => by simp at hc⟩, rfl⟩ hnh

theorem zoneTtlsUniform : ZoneTtlsUniform configured := by
  refine ⟨?_, ?_⟩
  · intro a ha ht
    simp [configured] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at ht
  · intro a ha b hb h
    simp [configured] at ha hb
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (exact absurd h.2.2.1 (by decide)) | (exact absurd h.1 (by decide))

theorem zoneCutDataIgnored : ZoneCutDataIgnored zone configured configured :=
  ⟨fun _ h => h, fun r _ => ⟨fun _ => Or.inl fun c hc => by simp at hc, fun _ => by assumption⟩⟩

theorem soaMnameRule : SoaMnameRule zone nsN configured := by
  intro r hr _ mn rn s rf rt ex mi hd
  simp [configured] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hd
  obtain ⟨rfl, -⟩ := hd
  exact ⟨rfl, by decide⟩

theorem rdataOnLoad : ∀ r ∈ configured, RDataOnLoad r := by decide +kernel

theorem a6PadsOnLoad : ∀ r ∈ configured, A6PadsOnLoad r := by
  intro r hr ht
  simp [configured] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at ht

/-! ## The answers -/

/-- No RR of the zone is a wildcard, so no name has a wildcard source
(RFC 1034 4.3.3). -/
theorem no_wildcard (n src : Name) : ¬ WildcardSource zone 1 configured n src := by
  rintro ⟨-, -, k, -, -, -, -, rfl, w, hw, -, -, hab⟩
  have hmem : Label.canon wildcardLabel ∈ Name.canon w.name :=
    hab.subset (List.mem_cons_self ..)
  simp [configured] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    revert hmem <;> decide

theorem nameExists_congr {z : Zone} {cls : Fin (2 ^ 16)} {conf : List RR} {m n : Name}
    (heq : Name.Equiv m n) : z.NameExists cls conf m ↔ z.NameExists cls conf n := by
  have h1 : ∀ a b, Name.Equiv a b → z.NameExists cls conf a → z.NameExists cls conf b := by
    intro a b hab ⟨r, hr, hc, ho, hba⟩
    refine ⟨r, hr, hc, ho, ?_⟩
    unfold Name.AtOrBelow at hba ⊢
    rw [← hab]
    exact hba
  exact ⟨h1 m n heq, h1 n m heq.symm⟩

theorem zoneAnswer_of_no_cname {q r : Message} {qn : Question} (hq : q.question = [qn])
    (hno : ∀ x ∈ r.answer, x.type.val ≠ RRType.cname)
    (haa : (r.rcode = Rcode.noError ∨ r.rcode = Rcode.nxDomain ∨ r.rcode = Rcode.yxDomain) →
      zone.Contains qn.qname → qn.qclass = 1 → r.header.aa = true)
    (hnx : qn.qclass = 1 → zone.Contains qn.qname → zone.NameExists 1 configured qn.qname →
      r.rcode ≠ Rcode.nxDomain)
    (hdir : r.rcode = Rcode.noError → zone.Contains qn.qname →
      (qn.qclass = 1 ∨ qn.qclass.val = RRClass.any) →
      ∀ a ∈ configured, a.rclass = 1 → Name.Equiv a.name qn.qname →
        QuestionSelectsType qn.qtype.val a.type.val → ∃ x ∈ r.answer, SameRR x a) :
    ZoneAnswerComplete zone 1 configured q r := by
  have hnc : ∀ c ∈ configured, c.type.val ≠ RRType.cname := by decide
  refine ⟨zoneStructure, ?_, ?_, ?_, ?_, fun _ _ _ _ _ _ _ _ x hx _ _ => hno x hx⟩
  · rintro hrc ⟨qn', hqn', hz, hc⟩
    rw [hq, List.mem_singleton] at hqn'; subst hqn'
    exact haa hrc hz hc
  · intro qn' hqn' hcls n han hz hex _
    rw [hq, List.mem_singleton] at hqn'; subst hqn'
    have heq := answerName_no_cname hno han
    have hz' : zone.Contains qn'.qname := by
      refine ⟨?_, fun c hc => by simp at hc⟩
      unfold Name.AtOrBelow; rw [← heq]; exact hz.1.1
    exact hnx hcls hz' ((nameExists_congr heq).mp hex)
  · intro _ qn' _ _ _ _ _ _ _ c hc _ _ hct
    exact absurd hct (hnc c hc)
  · intro hrc qn' hqn' hcls n han hz _ a ha hac hanm hsel
    rw [hq, List.mem_singleton] at hqn'; subst hqn'
    have heq := answerName_no_cname hno han
    have hz' : zone.Contains qn'.qname := by
      refine ⟨?_, fun c hc => by simp at hc⟩
      unfold Name.AtOrBelow; rw [← heq]; exact hz.1.1
    exact hdir hrc hz' hcls a ha hac (hanm.trans heq) hsel

theorem wildcard_of {q r : Message} {qn : Question} (hq : q.question = [qn])
    (hno : ∀ x ∈ r.answer, x.type.val ≠ RRType.cname)
    (habsent : ¬ zone.NameExists 1 configured qn.qname → r.rcode = Rcode.nxDomain ∧ r.header.aa = true)
    (hexist : zone.NameExists 1 configured qn.qname → r.rcode ≠ Rcode.nxDomain)
    (hfrom : ∀ x ∈ r.answer, Name.Equiv x.name qn.qname → x.rclass = 1 → ∃ a ∈ configured, SameRR a x) :
    ZoneWildcardRules zone 1 configured q r := by
  have hnd : ∀ d ∈ configured, d.type.val ≠ 39 := by decide
  intro qn' hqn' _ n han _
  rw [hq, List.mem_singleton] at hqn'
  subst hqn'
  have heq := answerName_no_cname hno han
  refine ⟨fun _ d hd _ hdt => absurd hdt (hnd d hd),
    fun hne _ => ⟨fun ⟨src, hw, _⟩ => absurd hw (no_wildcard _ _),
      fun src hw => absurd hw (no_wildcard _ _),
      fun src hw => absurd hw (no_wildcard _ _),
      fun src hw => absurd hw (no_wildcard _ _),
      fun _ => habsent (fun h => hne ((nameExists_congr heq).mpr h))⟩,
    fun he => ⟨fun _ => hexist ((nameExists_congr heq).mp he),
      fun x hx heqx hc => Or.inl (hfrom x hx (heqx.trans heq) hc)⟩⟩

/-- The negative SOA rule binds only negative answers (RFC 2308 3): a reply
that is neither NXDOMAIN nor NODATA in any class, or the NXDOMAIN of `r2`
with its SOA, meets it. -/
theorem negSoa_of_not {q r : Message} (hn : r.rcode ≠ Rcode.nxDomain)
    (ht : ∀ c, TerminalAnswer q r c ∨ r.rcode ≠ Rcode.noError) : NegativeSoaTtl zone configured q r := by
  intro source _ _ _ hneg
  rcases hneg with h | ⟨h0, hnt⟩
  · exact absurd h hn
  · rcases ht source.rclass with h | h
    · exact absurd h hnt
    · exact absurd h0 h

theorem aaOnly_of {r : Message}
    (hq : ∀ q ∈ r.question, zone.Contains q.qname ∧ q.qclass = 1)
    (ha : ∀ a ∈ r.answer, zone.Contains a.name ∧ a.rclass = 1) :
    AaOnlyForServedZones [(zone, 1)] r :=
  fun _ => ⟨fun q h => ⟨(zone, 1), List.mem_singleton_self _, Or.inl (hq q h).1, (hq q h).2⟩,
    fun a h _ => ⟨(zone, 1), List.mem_singleton_self _, Or.inl (ha a h).1, (ha a h).2⟩⟩

theorem fromZone {r : Message} {qn : Question}
    (h : ∀ x ∈ r.answer, Name.Equiv x.name qn.qname → x.rclass = 1 → ∃ a ∈ configured, SameRR a x) :
    ∀ x ∈ r.answer, Name.Equiv x.name qn.qname → x.rclass = 1 →
      (∃ a ∈ configured, SameRR a x) ∨ (∃ d ∈ configured, CnameSynthesizable d x) :=
  fun x hx he hc => Or.inl (h x hx he hc)

theorem additional_of {r : Message} (h : ∀ x ∈ r.answer ++ r.authority, additionalTarget x = none) :
    AdditionalAddresses configured r := by
  intro x hx n six ht
  rw [h x hx] at ht
  cases ht

theorem zoneAnswer_r1 : ZoneAnswerComplete zone 1 configured q1 r1 :=
  zoneAnswer_of_no_cname rfl (by decide) (by decide) (by decide) (by decide)

theorem wildcard_r1 : ZoneWildcardRules zone 1 configured q1 r1 :=
  wildcard_of rfl (by decide) (by decide) (by decide) (by decide)

theorem negSoa_r1 : NegativeSoaTtl zone configured q1 r1 := negSoa_of_not (by decide)
  (fun c => Or.inl (terminal_of rfl (List.mem_cons_self ..) rfl rfl rfl (by decide) (by decide) c))

theorem aaOnly_r1 : AaOnlyForServedZones [(zone, 1)] r1 := aaOnly_of (by decide) (by decide)

theorem complete_r1 : AnswerRRSetsComplete configured q1 r1 := by
  unfold AnswerRRSetsComplete; decide

theorem additional_r1 : AdditionalAddresses configured r1 := additional_of (by decide)

theorem recursion_r1 : RecursionResponseRules false false q1 r1 := by
  unfold RecursionResponseRules; decide

theorem axfr_r1 (on : Transport) : AxfrTransportOk q1 on (some r1) := by
  rintro ⟨qn, hqn, ht⟩
  simp at hqn
  subst hqn
  simp at ht

theorem zoneAnswer_r2 : ZoneAnswerComplete zone 1 configured q2 r2 :=
  zoneAnswer_of_no_cname rfl (by decide) (by decide) (by decide) (by decide)

theorem wildcard_r2 : ZoneWildcardRules zone 1 configured q2 r2 :=
  wildcard_of rfl (by decide) (by decide) (by decide) (by decide)

theorem aaOnly_r2 : AaOnlyForServedZones [(zone, 1)] r2 := aaOnly_of (by decide) (by decide)

theorem complete_r2 : AnswerRRSetsComplete configured q2 r2 := by
  unfold AnswerRRSetsComplete; decide

theorem additional_r2 : AdditionalAddresses configured r2 := additional_of (by decide)

theorem recursion_r2 : RecursionResponseRules false false q2 r2 := by
  unfold RecursionResponseRules; decide

theorem axfr_r2 (on : Transport) : AxfrTransportOk q2 on (some r2) := by
  rintro ⟨qn, hqn, ht⟩
  simp at hqn
  subst hqn
  simp at ht

theorem zoneAnswer_r4 : ZoneAnswerComplete zone 1 configured q4 r4 :=
  zoneAnswer_of_no_cname rfl (by decide) (by decide) (by decide) (by decide)

theorem wildcard_r4 : ZoneWildcardRules zone 1 configured q4 r4 :=
  wildcard_of rfl (by decide) (by decide) (by decide) (by decide)

theorem negSoa_r4 : NegativeSoaTtl zone configured q4 r4 := negSoa_of_not (by decide)
  (fun _ => Or.inr (by decide))

theorem aaOnly_r4 : AaOnlyForServedZones [(zone, 1)] r4 := aaOnly_of (by decide) (by decide)

theorem complete_r4 : AnswerRRSetsComplete configured q4 r4 := by
  unfold AnswerRRSetsComplete; decide

theorem additional_r4 : AdditionalAddresses configured r4 := additional_of (by decide)

theorem recursion_r4 : RecursionResponseRules false false q4 r4 := by
  unfold RecursionResponseRules; decide

theorem axfr_r4 (on : Transport) : AxfrTransportOk q4 on (some r4) := by
  rintro ⟨qn, hqn, ht⟩
  simp at hqn
  subst hqn
  simp at ht

theorem zoneAnswer_full5 : ZoneAnswerComplete zone 1 configured q5 full5 :=
  zoneAnswer_of_no_cname rfl (by decide) (by decide) (by decide) (by decide)

theorem wildcard_full5 : ZoneWildcardRules zone 1 configured q5 full5 :=
  wildcard_of rfl (by decide) (by decide) (by decide) (by decide)

theorem negSoa_full5 : NegativeSoaTtl zone configured q5 full5 := negSoa_of_not (by decide)
  (fun c => Or.inl (terminal_of rfl (List.mem_cons_self ..) rfl rfl rfl (by decide) (by decide) c))

theorem aaOnly_full5 : AaOnlyForServedZones [(zone, 1)] full5 := aaOnly_of (by decide) (by decide)

theorem complete_full5 : AnswerRRSetsComplete configured q5 full5 := by
  unfold AnswerRRSetsComplete; decide

theorem additional_full5 : AdditionalAddresses configured full5 := additional_of (by decide)

theorem recursion_full5 : RecursionResponseRules false false q5 full5 := by
  unfold RecursionResponseRules; decide

theorem axfr_full5 (on : Transport) : AxfrTransportOk q5 on (some full5) := by
  rintro ⟨qn, hqn, ht⟩
  simp at hqn
  subst hqn
  simp at ht

theorem zoneAnswer_r6 : ZoneAnswerComplete zone 1 configured q6 r6 :=
  zoneAnswer_of_no_cname rfl (by decide) (by decide) (by decide) (by decide)

theorem wildcard_r6 : ZoneWildcardRules zone 1 configured q6 r6 :=
  wildcard_of rfl (by decide) (by decide) (by decide) (by decide)

theorem negSoa_r6 : NegativeSoaTtl zone configured q6 r6 := negSoa_of_not (by decide)
  (fun c => Or.inl (terminal_of rfl (List.mem_cons_self ..) rfl rfl rfl (by decide) (by decide) c))

theorem aaOnly_r6 : AaOnlyForServedZones [(zone, 1)] r6 := aaOnly_of (by decide) (by decide)

theorem complete_r6 : AnswerRRSetsComplete configured q6 r6 := by
  unfold AnswerRRSetsComplete; decide

theorem additional_r6 : AdditionalAddresses configured r6 := additional_of (by decide)

theorem recursion_r6 : RecursionResponseRules false false q6 r6 := by
  unfold RecursionResponseRules; decide

theorem axfr_r6 (on : Transport) : AxfrTransportOk q6 on (some r6) := by
  rintro ⟨qn, hqn, ht⟩
  simp at hqn
  subst hqn
  simp at ht

theorem zoneAnswer_r7 : ZoneAnswerComplete zone 1 configured q7 r7 :=
  zoneAnswer_of_no_cname rfl (by decide) (by decide) (by decide) (by decide)

theorem wildcard_r7 : ZoneWildcardRules zone 1 configured q7 r7 :=
  wildcard_of rfl (by decide) (by decide) (by decide) (by decide)

theorem negSoa_r7 : NegativeSoaTtl zone configured q7 r7 := negSoa_of_not (by decide)
  (fun c => Or.inl (terminal_of rfl (List.mem_cons_self ..) rfl rfl rfl (by decide) (by decide) c))

theorem aaOnly_r7 : AaOnlyForServedZones [(zone, 1)] r7 := aaOnly_of (by decide) (by decide)

theorem complete_r7 : AnswerRRSetsComplete configured q7 r7 := by
  unfold AnswerRRSetsComplete; decide

theorem additional_r7 : AdditionalAddresses configured r7 := additional_of (by decide)

theorem recursion_r7 : RecursionResponseRules false false q7 r7 := by
  unfold RecursionResponseRules; decide

theorem axfr_r7 (on : Transport) : AxfrTransportOk q7 on (some r7) := by
  rintro ⟨qn, hqn, ht⟩
  simp at hqn
  subst hqn
  simp at ht

theorem zoneAnswer_r8 : ZoneAnswerComplete zone 1 configured q8 r8 :=
  zoneAnswer_of_no_cname rfl (by decide) (by decide) (by decide) (by decide)

theorem wildcard_r8 : ZoneWildcardRules zone 1 configured q8 r8 :=
  wildcard_of rfl (by decide) (by decide) (by decide) (by decide)

theorem negSoa_r8 : NegativeSoaTtl zone configured q8 r8 := negSoa_of_not (by decide)
  (fun _ => Or.inr (by decide))

theorem aaOnly_r8 : AaOnlyForServedZones [(zone, 1)] r8 := aaOnly_of (by decide) (by decide)

theorem complete_r8 : AnswerRRSetsComplete configured q8 r8 := by
  unfold AnswerRRSetsComplete; decide

theorem additional_r8 : AdditionalAddresses configured r8 := additional_of (by decide)

theorem recursion_r8 : RecursionResponseRules false false q8 r8 := by
  unfold RecursionResponseRules; decide

theorem axfr_r8 (on : Transport) : AxfrTransportOk q8 on (some r8) := by
  rintro ⟨qn, hqn, ht⟩
  simp at hqn
  subst hqn
  simp at ht

theorem negSoa_r2 : NegativeSoaTtl zone configured q2 r2 := by
  intro source hs ht _ _ _
  simp [configured] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at ht
  exact ⟨_, _, _, _, _, _, _, rfl, soaSent, by simp, ⟨⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩, rfl⟩,
    by decide⟩

/-! ## Provisioning -/

/-- All the zone's RRs in one message: each RR has a valid wire form. -/
@[simp] def zoneMessage : Message := ⟨hdr 0 true 0 true false 0, [], configured, [], []⟩

theorem dec_zone : decode (b zoneMessage) = .ok zoneMessage := of_okIs (by decide +kernel)
theorem lit_zone : zoneMessage.literalSpelling (b zoneMessage) = true := by decide +kernel
theorem sr_zone : SenderRules zoneMessage := by sender_rules
theorem enc_zone : Encodes zoneMessage (b zoneMessage) := ⟨⟨_, dec_zone, rfl⟩, lit_zone, sr_zone⟩

theorem wireValid : ∀ r ∈ configured, r.WireValid := by
  intro r hr
  refine ⟨⟨flatRData r.rdata, [], 0, (flatRData r.rdata).length, ?_⟩,
    zoneMessage, b zoneMessage, enc_zone, by simpa using hr⟩
  simp [configured] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-! ## The other rules, one by one -/

theorem udpTr_q1 : UdpTruncation q1 r1 (some (b r1)) r1 (b r1) := by
  have : udpResponseLimit q1 = 1232 := by decide
  unfold UdpTruncation; rw [this]; exact tr_q1

theorem udpTr_q4 : UdpTruncation q4 r4 (some (b r4)) r4 (b r4) := by
  have : udpResponseLimit q4 = 1232 := by decide
  unfold UdpTruncation; rw [this]; exact tr_q4

theorem udpTr_q2 : UdpTruncation q2 r2 (some (b r2)) r2 (b r2) := by
  have : udpResponseLimit q2 = 512 := by decide
  unfold UdpTruncation; rw [this]; exact tr_q2

theorem udpTr_q5 : UdpTruncation q5 full5 (some (b full5)) r5 (b r5) := by
  have : udpResponseLimit q5 = 512 := by decide
  unfold UdpTruncation; rw [this]; exact tr_q5

theorem udpTr_q8 : UdpTruncation q8 r8 (some (b r8)) r8 (b r8) := by
  have : udpResponseLimit q8 = 512 := by decide
  unfold UdpTruncation; rw [this]; exact tr_q8

theorem negTr_q2 : NegativeTruncation 512 q2 r2 (some (b r2)) r2 (b r2) :=
  ⟨⟨soaSent, by simp, rfl, Or.inl ⟨Or.inl rfl, Or.inl (by decide)⟩⟩, tr_q2⟩

theorem notImp_q8 : NotImpResponse q8 r8 :=
  ⟨rt_q8_r8, fun ⟨o, h, _⟩ => by simp at h, fun _ => by decide⟩

/-! ## The responder's run -/

theorem responderFull_of {q full : Message}
    (hcd : CdCopied q full) (hrec : RecursionResponseRules false false q full)
    (haa : AaOnlyForServedZones [(zone, 1)] full) (hcomp : AnswerRRSetsComplete configured q full)
    (haxfr : AxfrAnswerOk q full) (hadd : AdditionalAddresses configured full)
    (hnotimp : responder.supportedOpcode q.header.opcode = false → ¬ StandardQuestionOverflow q →
      NotImpResponse q full)
    (hza : ZoneAnswerComplete zone 1 configured q full)
    (hwc : ZoneWildcardRules zone 1 configured q full)
    (hns : NegativeSoaTtl zone configured q full)
    (hnc : ∀ x ∈ full.answer, x.type.val ≠ RRType.cname) :
    ResponderFullOk responder q full :=
  ⟨hcd, ⟨false, hrec⟩, haa, ⟨hcomp, haxfr⟩, hadd, hnotimp,
    fun _ _ _ _ _ z hz => by
      simp [responder] at hz; subst hz
      exact servedZoneRules_of ⟨hza, hwc, hns⟩ (dsAtCutRules_of_no_cuts rfl),
    cnameLoopSignalled_of_no_cname hnc⟩

theorem served_s1 : ServedOk responder s1 := by
  refine ⟨fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, ?_⟩
  intro rs rd rb h
  simp only [s1, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  refine ⟨⟨rfl, fun _ h => by cases h⟩,
    (fun _ => by simp +decide [UdpReplyAddressing, responder]), (fun _ h => by cases h),
    fun err h => (by simp only [responder, s1, decT_q1] at h; cases h), ?_⟩
  intro q h
  simp only [responder, s1, decT_q1, Except.ok.injEq] at h
  subst h
  have hl : responderLimit responder s1.on q1 = 1232 := by decide
  rw [hl]
  exact ⟨r1, some (b r1), r1, tr_q1, adResponseRule_of_ad_false _ rfl,
    responderFull_of rfl recursion_r1 aaOnly_r1 complete_r1 (axfrAnswerOk_of_not (by decide)) additional_r1
      (fun h => by simp [responder] at h) zoneAnswer_r1 wildcard_r1 negSoa_r1
      (by decide)⟩

theorem served_s2 : ServedOk responder s2 := by
  refine ⟨fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, ?_⟩
  intro rs rd rb h
  simp only [s2, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  refine ⟨⟨rfl, fun _ h => by cases h⟩,
    (fun _ => by simp +decide [UdpReplyAddressing, responder]), (fun _ h => by cases h),
    fun err h => (by simp only [responder, s2, decT_q2] at h; cases h), ?_⟩
  intro q h
  simp only [responder, s2, decT_q2, Except.ok.injEq] at h
  subst h
  have hl : responderLimit responder s2.on q2 = 512 := by decide
  rw [hl]
  exact ⟨r2, some (b r2), r2, tr_q2, adResponseRule_of_ad_false _ rfl,
    responderFull_of rfl recursion_r2 aaOnly_r2 complete_r2 (axfrAnswerOk_of_not (by decide)) additional_r2
      (fun h => by simp [responder] at h) zoneAnswer_r2 wildcard_r2 negSoa_r2
      (by decide)⟩

theorem served_s4 : ServedOk responder s4 := by
  refine ⟨fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, ?_⟩
  intro rs rd rb h
  simp only [s4, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  refine ⟨⟨rfl, fun _ h => by cases h⟩,
    (fun _ => by simp +decide [UdpReplyAddressing, responder]), (fun _ h => by cases h),
    fun err h => (by simp only [responder, s4, decT_q4] at h; cases h), ?_⟩
  intro q h
  simp only [responder, s4, decT_q4, Except.ok.injEq] at h
  subst h
  have hl : responderLimit responder s4.on q4 = 1232 := by decide
  rw [hl]
  exact ⟨r4, some (b r4), r4, tr_q4, adResponseRule_of_ad_false _ rfl,
    responderFull_of rfl recursion_r4 aaOnly_r4 complete_r4 (axfrAnswerOk_of_not (by decide)) additional_r4
      (fun h => by simp [responder] at h) zoneAnswer_r4 wildcard_r4 negSoa_r4
      (by decide)⟩

theorem served_s5 : ServedOk responder s5 := by
  refine ⟨fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, ?_⟩
  intro rs rd rb h
  simp only [s5, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  refine ⟨⟨rfl, fun _ h => by cases h⟩,
    (fun _ => by simp +decide [UdpReplyAddressing, responder]), (fun _ h => by cases h),
    fun err h => (by simp only [responder, s5, decT_q5] at h; cases h), ?_⟩
  intro q h
  simp only [responder, s5, decT_q5, Except.ok.injEq] at h
  subst h
  have hl : responderLimit responder s5.on q5 = 512 := by decide
  rw [hl]
  exact ⟨full5, some (b full5), r5, tr_q5, adResponseRule_of_ad_false _ rfl,
    responderFull_of rfl recursion_full5 aaOnly_full5 complete_full5 (axfrAnswerOk_of_not (by decide))
      additional_full5
      (fun h => by simp [responder] at h) zoneAnswer_full5 wildcard_full5 negSoa_full5
      (by decide)⟩

theorem served_s6 : ServedOk responder s6 := by
  refine ⟨fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, ?_⟩
  intro rs rd rb h
  simp only [s6, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  refine ⟨⟨rfl, fun _ _ => rfl⟩,
    (fun h => by cases h), (fun _ _ => ⟨rfl, rfl⟩),
    fun err h => (by simp only [responder, s6, decT_q6] at h; cases h), ?_⟩
  intro q h
  simp only [responder, s6, decT_q6, Except.ok.injEq] at h
  subst h
  have hl : responderLimit responder s6.on q6 = tcpMessageLimit := by decide
  rw [hl]
  exact ⟨r6, some (b r6), r6, tr_q6, adResponseRule_of_ad_false _ rfl,
    responderFull_of rfl recursion_r6 aaOnly_r6 complete_r6 (axfrAnswerOk_of_not (by decide)) additional_r6
      (fun h => by simp [responder] at h) zoneAnswer_r6 wildcard_r6 negSoa_r6
      (by decide)⟩

theorem served_s7 : ServedOk responder s7 := by
  refine ⟨fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, ?_⟩
  intro rs rd rb h
  simp only [s7, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  refine ⟨⟨rfl, fun _ _ => rfl⟩,
    (fun h => by cases h), (fun _ _ => ⟨rfl, rfl⟩),
    fun err h => (by simp only [responder, s7, decT_q7] at h; cases h), ?_⟩
  intro q h
  simp only [responder, s7, decT_q7, Except.ok.injEq] at h
  subst h
  have hl : responderLimit responder s7.on q7 = tcpMessageLimit := by decide
  rw [hl]
  exact ⟨r7, some (b r7), r7, tr_q7, adResponseRule_of_ad_false _ rfl,
    responderFull_of rfl recursion_r7 aaOnly_r7 complete_r7 (axfrAnswerOk_of_not (by decide)) additional_r7
      (fun h => by simp [responder] at h) zoneAnswer_r7 wildcard_r7 negSoa_r7
      (by decide)⟩

theorem served_s8 : ServedOk responder s8 := by
  refine ⟨fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, ?_⟩
  intro rs rd rb h
  simp only [s8, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  refine ⟨⟨rfl, fun _ h => by cases h⟩,
    (fun _ => by simp +decide [UdpReplyAddressing, responder]), (fun _ h => by cases h),
    fun err h => (by simp only [responder, s8, decT_q8] at h; cases h), ?_⟩
  intro q h
  simp only [responder, s8, decT_q8, Except.ok.injEq] at h
  subst h
  have hl : responderLimit responder s8.on q8 = 512 := by decide
  rw [hl]
  exact ⟨r8, some (b r8), r8, tr_q8, adResponseRule_of_ad_false _ rfl,
    responderFull_of rfl recursion_r8 aaOnly_r8 complete_r8 (axfrAnswerOk_of_not (by decide)) additional_r8
      (fun _ _ => notImp_q8) zoneAnswer_r8 wildcard_r8 negSoa_r8
      (by decide)⟩

theorem served_s3 : ServedOk responder s3 := by
  refine ⟨fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, ?_⟩
  intro rs rd rb h
  simp only [s3, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨e, he⟩ := decT_q3
  refine ⟨⟨rfl, fun _ h => by cases h⟩,
    fun _ => (by simp +decide [UdpReplyAddressing, responder]), fun _ h => (by cases h),
    fun _ _ => ⟨r3, enc_r3, ⟨fun _ => formErr_q3, fun h => absurd h (by decide +kernel)⟩,
      by simp +decide [ResponseRRSetRules, SameRRSet, SameRR],
      adResponseRule_of_ad_false _ rfl,
      by show (b r3).length ≤ _; rw [show responder.opq = true from rfl, show s3.query = b q3 from rfl, recOpt_q3]; decide +kernel,
      fun _ => by show (b r3).length ≤ _; decide +kernel⟩, ?_⟩
  intro q h
  simp only [responder, s3] at h
  rw [he] at h
  cases h

theorem pipelined : PipelinedQueriesHandled stream [b q6, b q7] := by
  have h := deframe_frames [b q6, b q7] (by decide +kernel)
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
  unfold PipelinedQueriesHandled stream
  rw [h]

theorem responderRun_ok : ResponderRunOk responder responderRun := by
  refine ⟨?_, ?_, by decide, ?_⟩
  · intro s hs
    simp only [responderRun, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact served_s1
    · exact served_s2
    · exact served_s3
    · exact served_s4
    · exact served_s5
    · exact served_s6
    · exact served_s7
    · exact served_s8
  · intro c x h
    simp only [responderRun, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have : responderRun.onConnection 1 = [b q6, b q7] := by decide +kernel
    rw [this]
    exact pipelined
  · intro s hs c hc
    simp only [responderRun, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hc <;> decide

theorem interval_backoff : BackoffOk 7500 250000 interval := by
  refine ⟨by decide, fun k => ⟨?_, Nat.min_le_right _ _⟩, 2, 1, by decide, by decide, fun k => ?_⟩
  · have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    simp only [interval]
    omega
  · simp only [interval]
    rw [Nat.pow_succ]
    omega

theorem unpredictable : UnpredictableQueryIdentity (History := List Message) (fun _ => False)
    (fun _ _ port => if port.val = 53 ∨ 1024 ≤ port.val then 1 else 0) := by
  intro _
  refine ⟨1, by decide, fun id port => ⟨fun ⟨h, _⟩ => ?_, fun h => ?_⟩⟩
  · simp only [QueryPortRange] at h
    simp [h]
  · simp only [QueryPortRange, not_false_eq_true, and_true] at h
    simp [h]

theorem tcpStep : TcpResponseStep [q6, q7] r7 (some q7) [q6] ∧ TcpResponseStep [q6] r6 (some q6) [] :=
  ⟨Or.inl ⟨q7, rfl, ⟨by simp, by unfold ResponseMatches; decide⟩, by decide⟩,
    Or.inl ⟨q6, rfl, ⟨by simp, by unfold ResponseMatches; decide⟩, by decide⟩⟩

theorem negAdmit_l2 : NegativeCacheAdmit 1010 q2 r2 n1 := by
  have h := negUpdate_l2.2.1 n1 (List.mem_singleton_self _)
  rcases h with h | ⟨_, h⟩
  · cases h
  · exact h

theorem negServes : NegativeCacheServes 1100 [n1] n1 q11 r11 := by
  refine ⟨List.mem_singleton_self _, by decide, by simp, ?_, by simp [n1],
    ⟨soaCached, by simp, ⟨⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩, rfl⟩, by decide⟩,
    fun h => by simp [Message.dnssecOk] at h, fun _ _ y hy => by simp at hy; subst hy; decide⟩
  intro qn hqn
  simp at hqn
  subst hqn
  exact ⟨rfl, show Name.AtOrBelow subN nxN by decide⟩

theorem cacheServes : CacheServes 1100 [e1] true wwwCached :=
  ⟨e1, List.mem_singleton_self _, ⟨⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩, rfl⟩, by decide, by decide,
    fun _ => rfl⟩

theorem cacheComplete : CacheAnswerComplete 1100 [e1] q10 r10 := by
  intro _ qn hqn e he _ _ _ _ _
  simp at hqn he
  subst hqn he
  exact ⟨wwwCached, by simp, ⟨⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩, rfl⟩⟩

theorem lowest : LowestTtlFrom configured wwwA := by
  refine ⟨wwwA, by simp [configured], sameRRSet_refl _, rfl, ?_⟩
  intro y hy h
  simp [configured] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact Nat.le_refl _ | exact absurd h.2.2.1 (by decide) | exact absurd h.1 (by decide)

/-! ## Every rule at once -/

/-- Every mandatory rule of `DnsProtoSpec`, `DnsResolver` and `DnsRun`,
applied to this world: the zone as provisioned, every exchange the server
had, every lookup of the resolver, its caches, its timers and the middlebox.
The recommendations (`...Recommended`) are not obligations and are left
out; so are the roles nobody in this world plays: a responder without EDNS
(`NonEdnsResponse`, `NonEdnsResponderRunOk`), an intelligent forwarder that
rewrites messages (`OptNotForwarded`, `ForwarderTransactions`), a referral
(`ReferralTruncation`; the zone has no delegation). `DnsRoles` plays each of
them in the same names. -/
structure WorldRules : Prop where
  -- The zone (RFC 1034 4.1, RFC 1035 3.3, RFC 2181 5.2, 6, 7.3, 10, 11).
  zoneStructure : ZoneStructure zone 1 configured
  cnameExclusive : CnameExclusive configured
  targetsNotAliases : TargetsNotAliases configured
  nsMxTargetsHaveAddresses : NsMxTargetsHaveAddresses configured
  srvTargetsValid : SrvTargetsValid configured
  targetRules : TargetRules configured []
  externalTargetsValid : ExternalTargetsValid held configured []
  zoneTtlsUniform : ZoneTtlsUniform configured
  zoneCutDataIgnored : ZoneCutDataIgnored zone configured configured
  soaMnameRule : SoaMnameRule zone nsN configured
  rdataOnLoad : ∀ r ∈ configured, RDataOnLoad r
  a6PadsOnLoad : ∀ r ∈ configured, A6PadsOnLoad r
  wireValid : ∀ r ∈ configured, r.WireValid
  availableOnTwoServers : ZoneAvailableOnTwoServers
    (fun (s : Endpoint) o c => s ∈ [server, server2] ∧ Name.Equiv o exN ∧ c = 1) exN 1
  conflictingZoneLoad : ConflictingZoneLoad false true false
  binaryLabelLoadPolicy : BinaryLabelLoadPolicy false false
  authenticByPolicy : AuthenticByPolicy (fun _ => False) (· ∈ configured) False False (fun _ => False)
  -- The responder's run (RFC 6891 6.1.1, 6.1.3, 7; RFC 7766 6.2.1.1).
  responderRunOk : ResponderRunOk responder responderRun
  -- Each answer the server built (RFC 1034 4.3.2, 4.3.3; RFC 2181 5, 6.1, 9;
  -- RFC 2308 3; RFC 3596 3; RFC 4035 3.2.2).
  answers : ∀ x ∈ [(q1, r1), (q2, r2), (q4, r4), (q5, full5), (q6, r6), (q7, r7), (q8, r8)],
    ZoneAnswerComplete zone 1 configured x.1 x.2 ∧ ZoneWildcardRules zone 1 configured x.1 x.2 ∧
    NegativeSoaTtl zone configured x.1 x.2 ∧ AaOnlyForServedZones [(zone, 1)] x.2 ∧
    AnswerRRSetsComplete configured x.1 x.2 ∧ AdditionalAddresses configured x.2 ∧
    ServerResponseRules (fun _ => False) x.1 x.2 ∧ RecursionResponseRules false false x.1 x.2 ∧
    StandardQuestionError x.1 x.2 ∧ CdCopied x.1 x.2 ∧ AxfrTransportOk x.1 .udp (some x.2)
  truncatedSent : AaOnlyForServedZones [(zone, 1)] r5 ∧ ServerResponseRules (fun _ => False) q5 r5
  responseTtls : ∀ r ∈ [wwwA, bigTxt], ZoneResponseTtl zone configured r r
  udpTruncation : UdpTruncation q1 r1 (some (b r1)) r1 (b r1) ∧
    UdpTruncation q2 r2 (some (b r2)) r2 (b r2) ∧ UdpTruncation q4 r4 (some (b r4)) r4 (b r4) ∧
    UdpTruncation q5 full5 (some (b full5)) r5 (b r5) ∧ UdpTruncation q8 r8 (some (b r8)) r8 (b r8)
  negativeTruncation : NegativeTruncation 512 q2 r2 (some (b r2)) r2 (b r2)
  tcpTruncation : TcpTruncation q6 r6 (some (b r6)) r6 (tcpFrame (b r6)) ∧
    TcpTruncation q7 r7 (some (b r7)) r7 (tcpFrame (b r7))
  udpResponseFits : UdpResponseFits q1 (b r1) ∧ UdpResponseFits q5 (b r5)
  formErr : MustReplyFormErr true (b q3) ∧ FormErrReply true (b q3) r3
  notImp : NotImpResponse q8 r8
  requestorPayloadState : RequestorPayloadState [(1, q1)] [(1, 1232)]
  optProcessing : OptProcessing (fun _ => false)
    (fun o : Opt => (o.payloadSize, o.extendedRcode, o.version, o.dnssecOk))
  receiverDecodes : ∀ s ∈ responderRun.served, ReceiverDecodes true s.query (decodeWith true s.query)
  -- Transport (RFC 1035 4.2; RFC 2181 4; RFC 5452 9; RFC 7766).
  pipelined : PipelinedQueriesHandled stream [b q6, b q7]
  tcpEncodes : TcpEncodes q6 (tcpFrame (b q6)) ∧ TcpEncodes q7 (tcpFrame (b q7))
  supportsBothTransports : SupportsBothTransports ⟨true, true⟩
  tcpCloseAllowed : TcpCloseAllowed .other
  responseTransportOk : ResponseTransportOk .udp .udp false ∧
    ResponseTransportOk (.tcp 1) (.tcp 1) (SessionUnavailable false false)
  endpointsValid : ∀ e ∈ [server, server2, client 40000, client 40001, client 40002, client 40003,
    client 40100, other], e.Valid ∧ Endpoint.SameFamily e server
  queryAddressing : QueryAddressing [server, server2] server ∧
    QueryAddressing [server, server2] server2
  udpRequestFits : UdpRequestFits none (b q1) ∧ UdpRequestFits none (b q5)
  queryPortRange : ∀ p ∈ [40000, 40001, 40002, 40003, 40100], QueryPortRange p
  portExclusions : PortExclusionsUnavailable [] (fun _ => False)
  outstandingPortsDiffer :
    OutstandingPortsDiffer [client 40000, client 40001, client 40002, client 40003]
  unpredictable : UnpredictableQueryIdentity (History := List Message) (fun _ => False)
    (fun _ _ port => if port.val = 53 ∨ 1024 ≤ port.val then 1 else 0)
  -- The resolver's lookups (RFC 1123 6.1.3.3, RFC 2181 9, RFC 2308 8, RFC 5452 9.1).
  lookups : ∀ l ∈ [l1, l2, l3, l4, l5], LookupOk requestor l
  resolverResponseValid :
    ResolverResponseValid false (client 40000) server server (client 40000) q1 r1 true ∧
    ResolverResponseValid false (client 40100) server server (client 40100) q7 r7 true
  responseMatches : ResponseMatches q1 r1 ∧ ResponseMatches q5 r5 ∧ ResponseMatches q6 r6 ∧
    ResponseMatches q7 r7
  mayIssue : MayIssueOnConnection [] q6 ∧ MayIssueOnConnection [q6] q7
  matchOnConnection : MatchOnConnection [q6, q7] r7 q7
  tcpResponseStep : TcpResponseStep [q6, q7] r7 (some q7) [q6] ∧ TcpResponseStep [q6] r6 (some q6) []
  tcReplyHandling : TcReplyHandling r5 512 false (some tcpMessageLimit)
  adCdDisregarded : AdCdDisregarded false (fun m : Message => m.answer)
  rrsetTtl : RRSetTtl false r1 wwwA (some 300)
  lowestTtlFrom : LowestTtlFrom configured wwwA
  ttlReading : RR.TtlReadingAllowed wwwA 300
  reacquire : ReacquireRejectedRRSet false r1 [wwwA] [wwwQ]
  selectGlue : SelectGlue [(true, [nsA])] [nsA]
  -- Caches (RFC 1035 3.2.1, 7.4; RFC 2181 5.4, 8; RFC 2308 5-7; RFC 8020 2).
  cacheCurrent : CacheCurrent 1000 [e1]
  cacheUpdate : CacheUpdate false 1000 [] r1 [e1]
  cacheServes : CacheServes 1100 [e1] true wwwCached
  cacheAnswerComplete : CacheAnswerComplete 1100 [e1] q10 r10
  rdataTransparent : RDataTransparent wwwA wwwCached
  negativeCacheAdmit : NegativeCacheAdmit 1010 q2 r2 n1
  negativeCacheUpdate : NegativeCacheUpdate true 1010 [] q2 r2 [n1]
  negativeCacheServes : NegativeCacheServes 1100 [n1] n1 q11 r11
  serverFailureCache : ServerFailureCache []
  deadServerIndication : DeadServerIndication 120 false
  deadServerCache : DeadServerCache (fun _ => False) [dead]
  deadApplies : dead.Applies 1100 wwwQ server2.addr
  -- Retransmission and limits (RFC 1035 4.2.1, 7.1-7.3; RFC 1123 6.1.3.3; RFC 1034 5.2.3).
  temporaryFailure : TemporaryFailureNotAbsence none .temporaryFailure
  rttSample : RttSampleOk [1000] none 1005 (some 5)
  retryExhaustion : RetryExhaustionOk limits 4 3 false false true
  minInterval : MinIntervalOk .millisecond 5000
  noHistoryRtt : NoHistoryRttOk .millisecond 5000
  timeout : TimeoutOk 5000 5000 (interval 0)
  backoff : BackoffOk 7500 250000 interval
  upperBound : UpperBoundOk .millisecond 0 250000
  defaultInterval : DefaultIntervalOk .millisecond (interval 0)
  -- The middlebox (RFC 6891 5, 6.2.6).
  pureForwarder : PureForwarder id
  middleboxUdpLimit : MiddleboxUdpLimit Valid 4096
  forwarderNoBinaryLabels : ForwarderNoBinaryLabels Valid


/-- The whole world meets every rule at once. -/
theorem satisfiable : WorldRules where
  zoneStructure := zoneStructure
  cnameExclusive := cnameExclusive
  targetsNotAliases := targetsNotAliases
  nsMxTargetsHaveAddresses := nsMxTargetsHaveAddresses
  srvTargetsValid := srvTargetsValid
  targetRules := targetRules
  externalTargetsValid := externalTargetsValid
  zoneTtlsUniform := zoneTtlsUniform
  zoneCutDataIgnored := zoneCutDataIgnored
  soaMnameRule := soaMnameRule
  rdataOnLoad := rdataOnLoad
  a6PadsOnLoad := a6PadsOnLoad
  wireValid := wireValid
  availableOnTwoServers := ⟨server, server2, by decide, ⟨by simp, rfl, rfl⟩, ⟨by simp, rfl, rfl⟩⟩
  conflictingZoneLoad := fun h => by cases h
  binaryLabelLoadPolicy := fun _ => rfl
  authenticByPolicy := fun _ h => h.elim
  responderRunOk := responderRun_ok
  answers := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨zoneAnswer_r1, wildcard_r1, negSoa_r1, aaOnly_r1, complete_r1, additional_r1,
        ⟨rt_q1_r1, adResponseRule_of_ad_false _ rfl⟩, recursion_r1, by unfold StandardQuestionError; decide, by unfold CdCopied; decide, axfr_r1 _⟩
    · exact ⟨zoneAnswer_r2, wildcard_r2, negSoa_r2, aaOnly_r2, complete_r2, additional_r2,
        ⟨rt_q2_r2, adResponseRule_of_ad_false _ rfl⟩, recursion_r2, by unfold StandardQuestionError; decide, by unfold CdCopied; decide, axfr_r2 _⟩
    · exact ⟨zoneAnswer_r4, wildcard_r4, negSoa_r4, aaOnly_r4, complete_r4, additional_r4,
        ⟨rt_q4_r4, adResponseRule_of_ad_false _ rfl⟩, recursion_r4, by unfold StandardQuestionError; decide, by unfold CdCopied; decide, axfr_r4 _⟩
    · exact ⟨zoneAnswer_full5, wildcard_full5, negSoa_full5, aaOnly_full5, complete_full5,
        additional_full5, ⟨rt_q5_full5, adResponseRule_of_ad_false _ rfl⟩, recursion_full5,
        by unfold StandardQuestionError; decide, by unfold CdCopied; decide, axfr_full5 _⟩
    · exact ⟨zoneAnswer_r6, wildcard_r6, negSoa_r6, aaOnly_r6, complete_r6, additional_r6,
        ⟨rt_q6_r6, adResponseRule_of_ad_false _ rfl⟩, recursion_r6, by unfold StandardQuestionError; decide, by unfold CdCopied; decide, axfr_r6 _⟩
    · exact ⟨zoneAnswer_r7, wildcard_r7, negSoa_r7, aaOnly_r7, complete_r7, additional_r7,
        ⟨rt_q7_r7, adResponseRule_of_ad_false _ rfl⟩, recursion_r7, by unfold StandardQuestionError; decide, by unfold CdCopied; decide, axfr_r7 _⟩
    · exact ⟨zoneAnswer_r8, wildcard_r8, negSoa_r8, aaOnly_r8, complete_r8, additional_r8,
        ⟨rt_q8_r8, adResponseRule_of_ad_false _ rfl⟩, recursion_r8, by unfold StandardQuestionError; decide, by unfold CdCopied; decide, axfr_r8 _⟩
  truncatedSent := ⟨aaOnly_of (by decide) (by decide), rt_q5_r5, adResponseRule_of_ad_false _ rfl⟩
  responseTtls := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨by simp [configured], by decide, sameRR_refl _, rfl, by decide⟩
    · exact ⟨by simp [configured], by decide, sameRR_refl _, rfl, by decide⟩
  udpTruncation := ⟨udpTr_q1, udpTr_q2, udpTr_q4, udpTr_q5, udpTr_q8⟩
  negativeTruncation := negTr_q2
  tcpTruncation := ⟨⟨b r6, tr_q6, rfl⟩, ⟨b r7, tr_q7, rfl⟩⟩
  udpResponseFits := ⟨by unfold UdpResponseFits; decide +kernel, by unfold UdpResponseFits; decide +kernel⟩
  formErr := ⟨mustReply_q3, formErr_q3⟩
  notImp := notImp_q8
  requestorPayloadState :=
    ⟨by simp, fun e he => by
      simp at he
      subst he
      exact ⟨q1, ⟨1232, 0, 0, false, 0, []⟩, by simp, by simp, rfl⟩⟩
  optProcessing := fun a b h1 h2 h3 h4 _ => by simp [h1, h2, h3, h4]
  receiverDecodes := fun _ _ => rfl
  pipelined := pipelined
  tcpEncodes := ⟨⟨b q6, enc_q6, by decide +kernel, rfl⟩, ⟨b q7, enc_q7, by decide +kernel, rfl⟩⟩
  supportsBothTransports := ⟨rfl, rfl⟩
  tcpCloseAllowed := by unfold TcpCloseAllowed; decide
  responseTransportOk := ⟨⟨rfl, fun _ h => by cases h⟩, ⟨rfl, fun _ _ => rfl⟩⟩
  endpointsValid := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨⟨Or.inl rfl, by decide⟩, rfl⟩
  queryAddressing := ⟨by decide, by decide⟩
  udpRequestFits := ⟨Or.inl (by decide +kernel), Or.inl (by decide +kernel)⟩
  queryPortRange := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact Or.inr (by decide)
  portExclusions := fun _ h => absurd h List.not_mem_nil
  outstandingPortsDiffer := by unfold OutstandingPortsDiffer; decide
  unpredictable := unpredictable
  lookups := by
    intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl
    · exact lookup_l1
    · exact lookup_l2
    · exact lookup_l3
    · exact lookup_l4
    · exact lookup_l5
  resolverResponseValid :=
    ⟨fun _ => Or.inr (by unfold ResolverResponseMatches; decide),
      fun _ => Or.inr (by unfold ResolverResponseMatches; decide)⟩
  responseMatches := by unfold ResponseMatches; decide
  mayIssue := by unfold MayIssueOnConnection; decide
  matchOnConnection := ⟨by simp, by unfold ResponseMatches; decide⟩
  tcpResponseStep := tcpStep
  tcReplyHandling :=
    ⟨by decide, fun n h => by cases h; decide, fun _ => ⟨rfl, fun _ => ⟨_, rfl, by decide⟩⟩⟩
  adCdDisregarded := fun _ _ => rfl
  rrsetTtl := rrsetTtl_of (by decide)
  lowestTtlFrom := lowest
  ttlReading := by unfold RR.TtlReadingAllowed; decide
  reacquire := fun a ha _ hd => by simp at ha; subst ha; exact absurd hd (by decide)
  selectGlue := ⟨true, by simp, fun _ => rfl⟩
  cacheCurrent := by unfold CacheCurrent; decide
  cacheUpdate := cacheUpdate_l1
  cacheServes := cacheServes
  cacheAnswerComplete := cacheComplete
  rdataTransparent := rfl
  negativeCacheAdmit := negAdmit_l2
  negativeCacheUpdate := negUpdate_l2
  negativeCacheServes := negServes
  serverFailureCache := fun _ h => absurd h List.not_mem_nil
  deadServerIndication := Or.inr (by decide)
  deadServerCache := by
    intro e he
    simp at he
    subst he
    exact ⟨by decide, fun h => by cases h⟩
  deadApplies := ⟨by decide, by decide, rfl, fun t h => by cases h; exact ⟨rfl, rfl, rfl⟩⟩
  temporaryFailure := fun _ => ⟨by decide, by decide⟩
  rttSample := fun s hs => by cases hs; exact Or.inr ⟨1000, rfl, rfl⟩
  retryExhaustion := by decide
  minInterval := by decide
  noHistoryRtt := by decide
  timeout := by decide
  backoff := interval_backoff
  upperBound := by decide
  defaultInterval := by decide
  pureForwarder := fun _ => rfl
  middleboxUdpLimit := ⟨by decide, fun _ hv _ => hv⟩
  forwarderNoBinaryLabels := fun _ => placesBinaryLabel_eq_false_of_valid

#print axioms satisfiable

end Dns.Satisfiable
